module

public import FourCycles.BelowProjection
public import FourCycles.BelowNeutral

@[expose] public section

/-!
# Comparing physical passages about a mark below both damping roots

The two flights may have different unsigned durations. Their
signed durations agree at a neutral return.
-/

open Set Filter
open scoped Topology
namespace FourCycles.DoubleParams.BelowData
noncomputable section
open Response Return
variable {p : DoubleParams} {hp : p.regular} {m : Plane} {r : ℝ} (d : p.BelowData hp m r)

def outside : Below.Projection p d.i.v.window where
  side := (lowerSide p.chart.back 1).unfolded
  root := rfl
  scale := rfl
  drag := d.i.drag
  force := d.i.force
  within x hx := by
    change 0 < 1+(-1)*x
    have h := hx.2
    change x ≤ d.i.v.h at h
    rw [d.i.height] at h
    linarith only [h,d.v.rows.low]
  below x hx := by change 1+(-1)*x < p.K; linarith only [hp.1,hx.1]
  regular := hp

def eprofile (hv : 0 < p.V) : Below.Profile p d.time := d.outside.profile hv.ne' rfl

theorem exterior_row (hv : 0 < p.V) {x : ℝ} (hx : x ∈ Ioo 0 (d.eprofile hv).obs.v.h) :
    (d.eprofile hv).y x ∈ Ioo d.v.rows.l 1 := by
  have hy := d.outside.g.inv.interior hx
  let u := d.outside.g.inv.x x
  have hu : 0 < u ∧ u < d.i.v.h := hy
  rw [d.i.height] at hu
  change d.v.rows.l < 1+(-1)*u ∧ 1+(-1)*u < 1
  constructor <;> linarith only [hu.1,hu.2]

theorem upward (s : Below.Range p) (hc : 0 ≤ Below.J p ∨ 3/2 < Below.δ p) : d.i.curve.Upward := by
  intro x y hx hxy hy a ha hs
  have tx : x ∈ Ioo 0 d.time := ⟨hx,hxy.trans hy⟩
  have ty : y ∈ Ioo 0 d.time := ⟨hx.trans hxy,hy⟩
  obtain ⟨ux,ex⟩ := d.marked_input s.hq _ tx
  obtain ⟨uy,ey⟩ := d.marked_input s.hq _ ty
  have h := d.marked_increasing tx ty hxy
  have hm : Icc (d.i.y x) (d.i.y y) ⊆ Ioo (Below.floor p) 1 :=
    fun _ hz => ⟨ux.1.trans_le hz.1,hz.2.trans_lt uy.2⟩
  rw [ex] at hs
  rw [ey]
  let f := fun t => p.slope t - a
  have hd (t : ℝ) (ht : t ∈ Icc (d.i.y x) (d.i.y y)) : HasDerivAt f (deriv p.slope t) t :=
    (Below.sd p hp s.hv.ne' (hm ht).2.ne ((hm ht).2.trans hp.1)).differentiableAt.hasDerivAt.sub_const a
  have hh : 0 < f (d.i.y y) := Excursion.upcross h (fun t ht => (hd t ht).differentiableAt)
    (fun t ht he => by
      rw [(hd t ht).deriv]
      exact s.exterior_cross hc (hm ht) ((p.gamma_lt hp).le.trans (ha.trans_eq (sub_eq_zero.mp he).symm)))
    (sub_nonneg.mpr hs.le)
  exact (sub_pos.mp hh).le

section Inside
variable {test : ℝ → Prop} {v : Traversal d.s.o.M (EnergyArc.loss d.s.o) d.v.E test} {X : ℝ → ℝ}
  (w : Window v X)

def inward (ha : v.a = (wing p).a) (hb : v.b = (wing p).b) (hK : w.c ≤ p.K-1) : Below.Projection p w where
  side := wing p
  root := rfl
  scale := rfl
  drag := ha
  force := hb
  within x hx := by rw [wing_y]; linarith only [hx.1]
  below x hx := by rw [wing_y]; linarith only [hx.2,hK]
  regular := hp

variable (ha : v.a = (wing p).a) (hb : v.b = (wing p).b) (hK : w.c ≤ p.K-1)
  (hv : 0 < p.V) (hn : deriv (rayReturn p.field m) r = 1)

def iprofile : Below.Profile p d.time :=
  (d.inward w ha hb hK).profile hv.ne' (d.duration hn)

theorem interior_row (hh : w.c ≤ d.v.rows.h-1) {x : ℝ} (hx : x ∈ Ioo 0 (d.iprofile w ha hb hK hv hn).obs.v.h) :
    (d.iprofile w ha hb hK hv hn).y x ∈ Ioo 1 p.K ∧ (d.iprofile w ha hb hK hv hn).y x < d.v.rows.h := by
  let q := d.inward w ha hb hK
  have h := q.g.inv.interior hx
  change (wing p).y (q.g.inv.x x) ∈ Ioo 1 p.K ∧ (wing p).y (q.g.inv.x x) < d.v.rows.h
  rw [wing_y]
  refine ⟨⟨?_,?_⟩,?_⟩ <;> linarith only [h.1,h.2,hK,hh]

theorem linked (hh : w.c ≤ d.v.rows.h-1) (hq : 1 < p.q) :
    Below.Linked (d.eprofile hv) (d.iprofile w ha hb hK hv hn) := by
  have he := d.outside.g.launch (show d.time = EnergyArc.loss d.s.i d.v.E from rfl)
  have hi := (d.inward w ha hb hK).g.launch (d.duration hn)
  rw [d.s.i.landing] at he
  rw [d.s.o.landing] at hi
  have hy {x : ℝ} (hx : x ∈ Ioo 0 (d.iprofile w ha hb hK hv hn).obs.v.h) := d.interior_row w ha hb hK hv hn hh hx
  refine ⟨⟨hp,hq,d.residue,hv⟩,?_,fun _ hx => (hy hx).1,⟨m.2,d.mark,?_⟩,
    fun _ hx => d.restoring ⟨(hy hx).1.1.le,(hy hx).2.le⟩,he.1.trans hi.1.symm,he.2.trans hi.2.symm,
    ?_,d.outside.g.rest rfl⟩
  · intro x hx
    have hu := d.exterior_row hv hx
    exact ⟨(d.floor hq).trans hu.1,hu.2⟩
  · intro x hx
    have hu := d.exterior_row hv hx
    exact ⟨fun h => d.graph.below _ ⟨d.bottom.symm.trans_le hu.1.le,h⟩,
      fun h => d.graph.above _ ⟨h,(hu.2.trans d.v.middle.2).le.trans_eq d.top⟩⟩
  · change d.outside.g.flight.duration = _
    rw [d.outside.g.duration]
    change d.time-d.i.v.t d.i.v.h = d.time
    rw [d.i.v.stop,sub_zero]

end Inside

private theorem ovariation {r b : ℝ} (p : Order.Varying r) (q : Order.Varying b) (hr : 0 < r)
    (h : r = b) (hu : p.Upward) (hz : ∀ t ∈ Ioo 0 r, p.z t < q.z t) :
    q.T r < p.T r := by
  subst b
  obtain ⟨t,ht⟩ := exists_between hr
  exact (p.first_variation q hu (right_mem_Ioc.mpr hr) (fun t ht => (hz t ht).le)).2 ⟨t,ht,hz t ht⟩

private theorem ivariation {r b : ℝ} (p : Order.Varying r) (q : Order.Signed b) (hr : 0 < r)
    (h : r = b) (hu : p.Upward) (hz : ∀ t ∈ Ioo 0 r, p.z t < q.z t) :
    q.T r < p.T r := by
  subst b
  exact q.of_order p hr hu (fun t ht => (hz t ht).le)

theorem ordered_neutral (hq : 1 < p.q) (hL : 0 < p.L) (hv : 0 < p.V)
    (hn : deriv (rayReturn p.field m) r = 1)
    (order : ∀ e i : Below.Profile p d.time, Below.Linked e i → ∀ t ∈ Ioo 0 d.time, e.obs.z t < i.obs.z t) :
    iteratedDeriv 2 (rayReturn p.field m) r < 0 := by
  have s : Below.Range p := ⟨hp,hq,d.residue,hv⟩
  have hu := d.upward s ((Below.necessary p hp hq hv d.graph d.mark).imp_left le_of_lt)
  have he {t : ℝ} (ht : t ∈ Ioo 0 d.time) : (d.eprofile hv).obs.z t = d.i.curve.z t :=
    d.outside.g.ratio_eq rfl (Ioo_subset_Ioc_self ht)
  rcases lt_or_ge d.v.rows.h p.K with hw | hw
  · let w := (d.o hw).v.window
    have hc : w.c ≤ d.v.rows.h-1 := (d.o hw).height.le
    have hK : w.c ≤ p.K-1 := hc.trans (sub_le_sub_right hw.le _)
    have ha : (d.o hw).v.a = (wing p).a := (d.o hw).drag
    have hb : (d.o hw).v.b = (wing p).b := (d.o hw).force
    let q := d.iprofile w ha hb hK hv hn
    have hh : ∀ t ∈ Ioo 0 d.time, d.i.curve.z t < (d.o hw).curve.z t := by
      intro t ht
      have hi : q.obs.z t = (d.o hw).curve.z t :=
        (d.inward w ha hb hK).g.ratio_eq (d.duration hn) (Ioo_subset_Ioc_self ht)
      rw [←he ht,←hi]
      exact order _ q (d.linked w ha hb hK hv hn hc hq) t ht
    have ht := ovariation d.i.curve (d.o hw).curve d.i.v.duration_pos (d.duration hn) hu hh
    obtain ⟨k,hk,he⟩ := (d.ordinary hw).curvature hn
    rw [he]
    exact mul_neg_of_pos_of_neg hk (sub_neg.mpr ht)
  have hr := d.graph.below_ratio hp hq hL hv.le d.mark
  have hs : ∀ y ∈ Ioc p.K d.v.rows.h, p.slope y < 1/4 :=
    fun y hy => (below_high hp hq hL s.hu hr hy.1).trans (p.gamma_lt hp)
  let v := d.middle hs hw hn
  have hc : v.window.c ≤ d.v.rows.h-1 := v.window_le.trans (sub_le_sub_right hw _)
  let q := d.iprofile v.window d.trial.drag d.trial.force v.window_le hv hn
  have hh : ∀ t ∈ Ioo 0 d.time, d.i.curve.z t < v.curve.z t := by
    intro t ht
    have hi : q.obs.z t = v.curve.z t :=
      (d.inward v.window d.trial.drag d.trial.force v.window_le).g.ratio_eq
        (d.duration hn) (Ioo_subset_Ioc_self ht)
    rw [←he ht,←hi]
    exact order _ q (d.linked v.window d.trial.drag d.trial.force v.window_le hv hn hc hq) t ht
  have ht := ivariation d.i.curve v.curve d.i.v.duration_pos (d.duration hn) hu hh
  obtain ⟨k,hk,he⟩ := d.middle_curvature v hn
  rw [he]
  exact mul_neg_of_pos_of_neg hk (sub_neg.mpr ht)

include d in
theorem nonnegative_neutral (hq : 1 < p.q) (hL : 0 < p.L) (hv : 0 < p.V) (hj : 0 ≤ Below.J p)
    (hn : deriv (rayReturn p.field m) r = 1) :
    iteratedDeriv 2 (rayReturn p.field m) r < 0 :=
  d.ordered_neutral hq hL hv hn (fun _ _ h _ ht => h.order hj ht)

end
end FourCycles.DoubleParams.BelowData
