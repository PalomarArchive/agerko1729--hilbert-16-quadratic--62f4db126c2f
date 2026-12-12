module

public import FourCycles.LowRayCurve
public import FourCycles.MiddleFlight
public import FourCycles.BelowResidue

@[expose] public section

/-!
# Physical pairs below the lower damping root

The second damping zero may be reached. We keep both legs
and use their signed clock on the piece of positive remaining time.
-/

open Set Filter
open scoped Topology ContDiff
namespace FourCycles.DoubleParams
noncomputable section
open Response Return
variable (p : DoubleParams) (hp : p.regular)

structure BelowData (hp : p.regular) (m : Plane) (r : ℝ) where
  w : RayVisit p.field m r
  v : p.LowPair w.L
  s : EnergyPair p.lowLine (rayReturn p.field m) r v.E v.H v.B w.L.T
  positive : 0 < deriv s.χ r
  graph : p.Graph m.2
  bottom : v.rows.l = graph.l
  top : v.rows.h = graph.h
  restricted : 1/2 < p.q → 2*p.q-1 < (2*p.q+1)*graph.l
  mark : m.2 < 1

theorem below_data {m : Plane} {r : ℝ} (hm : p.field.eval m = 0) (hy : 0 < m.2)
    (hK : m.2 < 1) (hr : 0 < r)
    (hf : p.field.FirstHit (markRay m) (launch m r) (launch m r)) :
    Nonempty (p.BelowData hp m r) := by
  obtain ⟨w⟩ := ray_visit hm hr hf (p.chart.ray_up hm hy hr)
  have hh := Perko.Chart.visit_high (p := p.chart) w hy
  have hmark := Perko.Chart.visit_mark (p := p.chart) w hm
  obtain ⟨f⟩ := Perko.Chart.frame.nonempty_span w.L p.chart.hor_T
  obtain ⟨g,hl,hu,_⟩ := p.graph_of_span hp w.L f hh hmark hm
  obtain ⟨_,hg⟩ := g.low_active hp.1 hK
  let e := p.chart.backChange
  let H := e.tour w.L
  have he (t : ℝ) : (H.z t).2 = (w.L.z (-t)).2 := by
    change (p.chart.backChange.map (w.L.z ((-1)*t))).2 = _
    rw [neg_one_mul,Perko.Chart.back_apply]
  have hpos (t : ℝ) : 0 < (H.z t).2 := by rw [he]; exact hh _
  obtain ⟨a⟩ := visits H hpos (e.tour_primitive w.L w.hno)
  have hz (t : ℝ) : (w.L.z t).2 ∈ Icc a.l a.h := by
    simpa only [he,neg_neg] using a.all (-t)
  have hlo : a.l = g.l := by
    rw [hl]
    have hx := a.uy _ (left_mem_Icc.mpr a.lh.le)
    rw [he] at hx
    have ht := f.lo (-(a.u a.l))
    simp only [Perko.Chart.height,hx] at ht
    exact le_antisymm (hz f.a).1 ht
  have hhi : a.h = g.h := by
    rw [hu]
    have hx := a.uy _ (right_mem_Icc.mpr a.lh.le)
    rw [he] at hx
    have ht := f.hi (-(a.u a.h))
    simp only [Perko.Chart.height,hx] at ht
    exact le_antisymm ht (hz f.b).2
  let v : p.LowPair w.L := ⟨a,⟨(hz f.a).1.trans_lt (hl ▸ hg.start),
    (hu ▸ (hg.stop.trans_le hg.top)).trans_le (hz f.b).2⟩,p.chart.backRep.smooth,Side.pull_line _ p.chart.backRep _⟩
  obtain ⟨s,hs⟩ := w.oriented p.lowLine_pos v.inside v.energies_pos.1 v.energies_pos.2
    (p.chart.backChange.map.injective v.begin_visit) v.terminal
  have hfloor (hq : 1/2 < p.q) : 2*p.q-1 < (2*p.q+1)*g.l := by
    rw [hl]
    exact projection_floor hp hq w.L hh f.a
  exact ⟨⟨w,v,s,hs,g,hlo,hhi,hfloor,hK⟩⟩

namespace BelowData
variable {p hp} {m : Plane} {r : ℝ} (d : p.BelowData hp m r)

def ordinary (hw : d.v.rows.h < p.K) : p.LowRayData hp m r := ⟨d.w,d.v,d.s,d.positive,hw⟩

theorem restoring {y : ℝ} (hy : y ∈ Icc 1 d.v.rows.h) : p.chart.R y < 0 :=
  d.graph.above _ ⟨d.mark.trans_le hy.1,hy.2.trans_eq d.top⟩

include d in
theorem residue : p.U < 0 :=
  d.graph.U_neg hp.1 d.mark (d.v.middle.2.le.trans_eq d.top)

theorem below : d.v.below := by
  intro y hy
  have hn := d.v.rows.low.trans_le hy.1
  rw [Perko.Chart.back_damping,p.damping_eq hp hn.ne']
  exact neg_pos.mpr (div_neg_of_neg_of_pos
    (neg_neg_of_pos (mul_pos_of_neg_of_neg (sub_neg.mpr hy.2) (sub_neg.mpr (hy.2.trans hp.1)))) hn)

def i := (d.v.lowerData d.s.i d.below (d.v.times.2 neg_one_lt_zero).1.symm).unfolded
def time := EnergyArc.loss d.s.i d.v.E

theorem duration (hn : deriv (rayReturn p.field m) r = 1) :
    d.time = EnergyArc.loss d.s.o d.v.E :=
  (d.s.curvature (d.w.ret.smooth.of_le (by norm_num)) d.w.ret.fixed hn
    ((EnergyArc.smooth_loss d.s.i d.s.start d.s.finish).of_le le_top)
    ((EnergyArc.smooth_loss d.s.o d.s.start d.s.finish).of_le le_top)
    (EnergyArc.multiplier d.s.i d.s.start d.s.finish)
    (EnergyArc.multiplier d.s.o d.s.start d.s.finish)).1

def wing (p : DoubleParams) := (upperSide p.chart.back 1).unfolded
def trial := (d.v.upperTrial d.s.o (d.v.times.2 neg_one_lt_zero).2.symm).unfolded

theorem wing_y (p : DoubleParams) (x : ℝ) : (wing p).y x = 1+x := by
  simp [wing,upperSide,Side.unfolded,Side.y]

theorem wing_a (hp : p.regular) {x : ℝ} (hx : 0 ≤ x) :
    (wing p).a x = -p.Fd (1+x) := by
  have he : 0 < (wing p).y x := by rw [wing_y]; linarith
  rw [p.drag_eq _ hp he,wing_y]
  simp [wing,upperSide,Side.unfolded]

theorem wing_root (hp : p.regular) : deriv (wing p).a (p.K-1) < 0 := by
  let y := fun x : ℝ => 1+x
  let l := p.K-1
  have hl : 0 < l := sub_pos.mpr hp.1
  have ht := (hasDerivAt_id' l).const_add 1
  let f := fun x => x*p.S (y x)/y x^3
  have he : (wing p).a =ᶠ[𝓝 l] fun x => (l-x)*f x := by
    filter_upwards [eventually_gt_nhds hl] with x hx
    rw [wing_a hp hx.le]
    dsimp [l,f,y,Fd,A]
    ring
  have h₁ : 0 < y l := add_pos zero_lt_one hl
  have hf : DifferentiableAt ℝ f l := ((differentiableAt_id.mul
    ((p.S_deriv h₁).differentiableAt.comp l ht.differentiableAt)).div
      (ht.differentiableAt.pow 3) (pow_ne_zero _ h₁.ne'))
  have hd := ((((hasDerivAt_id' l).const_sub l).mul hf.hasDerivAt).congr_of_eventuallyEq he).deriv
  change deriv _ l < 0
  rw [hd]
  have hpos : 0 < f l := div_pos (mul_pos hl (p.S_pos h₁)) (pow_pos h₁ _)
  linarith

theorem trial_fold (hs : ∀ y ∈ Ioc p.K d.v.rows.h, p.slope y < 1/4)
    (hw : p.K ≤ d.v.rows.h) : Trial.Fold d.trial.v (p.K-1) := by
  let s := wing p
  let w := d.trial
  have hh : p.K-1 ≤ w.v.h := by rw [w.height]; exact sub_le_sub_right hw _
  have he : w.v.a = s.a := w.drag
  have hf : w.v.b = s.b := w.force
  have hl := sub_pos.mpr hp.1
  have ha (x : ℝ) (hx : x ∈ Ioo (p.K-1) w.v.h) : w.v.a x < 0 := by
    rw [he,wing_a hp (hl.trans hx.1).le]
    exact neg_neg_of_pos ((p.Fd_sign hp (add_pos zero_lt_one (hl.trans hx.1))).1 (.inr (by linarith [hx.1])))
  refine ⟨hl,hh,?_,?_,?_,ha,?_,?_,w.stop,w.simple⟩
  · rw [he,wing_a hp hl.le,show 1+(p.K-1) = p.K by ring]
    simp [Fd,A]
  · rw [he]; exact wing_root hp
  · intro x hx
    rw [he,wing_a hp hx.1.le]
    exact neg_pos.mpr ((p.Fd_sign hp (add_pos zero_lt_one hx.1)).2
      (lt_add_of_pos_right _ hx.1) (by linarith [hx.2]))
  · intro x hx
    have hh : p.K < s.y x := by rw [wing_y]; linarith only [hx.1]
    have hy := hp.1.trans hh
    have hg := hs _ ⟨hh,by rw [wing_y]; linarith [hx.2,w.height]⟩
    have hneg := ha x hx
    rw [he] at hneg
    rw [he,hf,p.slope_discriminant s hp (zero_lt_one.trans hy) hy.ne' hh.ne']
    exact mul_neg_of_neg_of_pos (Odd.pow_neg (by decide) hneg) (sub_pos.mpr hg)
  · intro x hx
    have ht : s.y x ∈ Icc 1 d.v.rows.h := by
      rw [wing_y]
      constructor <;> linarith [hx.1,hx.2,w.height]
    rw [hf]
    apply s.b_neg _ (zero_lt_one.trans_le ht.1)
    simpa only [s,wing,Side.unfolded,upperSide,one_mul] using d.restoring ht

def middle (hs : ∀ y ∈ Ioc p.K d.v.rows.h, p.slope y < 1/4) (hw : p.K ≤ d.v.rows.h)
    (hn : deriv (rayReturn p.field m) r = 1) : Trial.Segment d.trial.v (p.K-1) :=
  Classical.choice ((d.trial_fold hs hw).segment (d.i.v.duration_pos.trans_eq (d.duration hn)))

variable (v : Trial.Segment d.trial.v (p.K-1))

theorem middle_row {t : ℝ} (ht : t ∈ Ioo 0 (EnergyArc.loss d.s.o d.v.E)) :
    1+v.X t ∈ Ioo 1 p.K := by
  have hh := v.X_interior ht
  exact ⟨lt_add_of_pos_right _ hh.1,by linarith [hh.2,v.bound.2]⟩

theorem middle_input {t : ℝ} (ht : t ∈ Ioo 0 (EnergyArc.loss d.s.o d.v.E)) :
    v.curve.input t = p.slope (1+v.X t) := by
  let s := wing p
  let x := v.X t
  have hr : s.y x ∈ Ioo 1 p.K := by rw [wing_y]; exact d.middle_row v ht
  have hx := v.X_interior ht
  have he := v.slope_eq hx
  have hn := (v.damping _ hx).ne'
  have h₁ : d.trial.v.a = s.a := d.trial.drag
  have h₂ : d.trial.v.b = s.b := d.trial.force
  rw [h₁,h₂,p.slope_discriminant s hp (zero_lt_one.trans hr.1) hr.1.ne' hr.2.ne] at he
  rw [h₁] at hn
  have hh := mul_left_cancel₀ (pow_ne_zero 3 hn) he
  rw [wing_y] at hh
  exact sub_right_inj.mp hh.symm

theorem middle_match (hn : deriv (rayReturn p.field m) r = 1) :
    v.curve.z d.time = d.i.curve.z d.time := by
  have ho := v.data.1
  have hi := d.i.v.data.1
  erw [← d.duration hn,d.s.o.landing] at ho
  rw [d.s.i.landing] at hi
  exact ho.trans hi.symm

theorem middle_curvature (hn : deriv (rayReturn p.field m) r = 1) :
    ∃ k : ℝ, 0 < k ∧ iteratedDeriv 2 (rayReturn p.field m) r =
      k * (v.curve.T d.time - d.i.curve.T d.time) := by
  have ho := v.data.2.1
  have hi := d.i.v.data.2.1
  have he := (d.s.curvature (d.w.ret.smooth.of_le (by norm_num)) d.w.ret.fixed hn
    d.i.v.duration d.trial.v.duration d.i.v.multiplier d.trial.v.multiplier).2
  let k := Response.Q d.time (Real.sqrt (2*d.v.E)) (Real.sqrt (2*d.v.H))
  have h₁ := d.i.v.energy_bounds
  rw [d.s.i.landing] at h₁
  have hk : 0 < k := Response.Q_pos (Real.sqrt_pos.mpr (mul_pos zero_lt_two h₁.1))
    (Real.sqrt_lt_sqrt (mul_pos zero_lt_two h₁.1).le (mul_lt_mul_of_pos_left h₁.2 zero_lt_two))
  erw [← d.duration hn,d.s.o.landing] at ho
  rw [d.s.i.landing] at hi
  change v.curve.T d.time = deriv (EnergyArc.loss d.s.o) d.v.E / k at ho
  change d.i.curve.T d.time = deriv (EnergyArc.loss d.s.i) d.v.E / k at hi
  refine ⟨deriv d.s.χ r*k,mul_pos d.positive hk,?_⟩
  rw [hi,ho,he]
  field_simp

end BelowData
end
end FourCycles.DoubleParams
