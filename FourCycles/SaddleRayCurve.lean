module

public import FourCycles.BackChart
public import FourCycles.RayCurve

@[expose] public section

/-!
# Neutral curvature in the saddle chart

A decreasing crossing of the sole positive damping root launches
the forward (lower) and backward (upper) flights.
-/

open Set Filter
open scoped Topology ContDiff

namespace FourCycles.Saddle
noncomputable section
open Return Response
variable (p : Params) (hp : p.saddleRange)

def rayLine := (chart p).backRep.pull ((upperSide (chart p).back p.A).line hp.1.ne')

theorem rayLine_pos : 0 < (rayLine p hp).k := by
  change 0 < _ / ((chart p).backChange.scale * (chart p).backRep.A.det)
  rw [Perko.Chart.back_scale, Perko.Chart.back_det]
  exact div_pos (mul_pos (sq_pos_of_ne_zero (inv_ne_zero ((upperSide (chart p).back p.A).weight_ne _)))
    hp.1) (by norm_num)

abbrev RayPair (L : Loop p.field) :=
  Response.ChartPair (c := (chart p).back) (chart p).backChange (rayLine p hp) p.A L

theorem ray_pair (L : Loop p.field) (hno : ∀ t ∈ Ioo 0 L.T, L.z t ≠ L.z 0)
    (hh : ∀ t, 0 < (L.z t).2) : Nonempty (RayPair p hp L) := by
  let e := (chart p).backChange
  let H := e.tour L
  have he (t : ℝ) : (H.z t).2 = (L.z (-t)).2 := by
    change ((chart p).backChange.map (L.z ((-1)*t))).2 = _
    rw [neg_one_mul,Perko.Chart.back_apply]
  have hpos (t : ℝ) : 0 < (H.z t).2 := by rw [he]; exact hh _
  obtain ⟨a⟩ := visits H hpos (e.tour_primitive L hno)
  obtain ⟨b⟩ := upper_twoArcs L hp.1 hp.2.2.2 hh
  have hz (t : ℝ) : (L.z t).2 ∈ Icc a.l a.h := by
    simpa only [he,neg_neg] using a.all (-t)
  exact ⟨⟨a,⟨(hz b.a).1.trans_lt b.straddle.1,b.straddle.2.trans_le (hz b.b).2⟩,
    (chart p).backRep.smooth,Side.pull_line _ (chart p).backRep _⟩⟩

/-- Energy passages compatible with a return at any transverse section. -/
theorem contact_pair {P : ℝ → ℝ} {r : ℝ} (hc : p.contactAt P r) :
    ∃ L : Loop p.field, ∃ v : RayPair p hp L, ReturnAt p.field (range L.z) P r ∧
      Nonempty (EnergyPair (rayLine p hp) P r v.E v.H v.B L.T) := by
  obtain ⟨m,Γ,hy,hm,_,hs,hP,ht⟩ := hc
  obtain ⟨T,hT,z,hz,hper,hΓ,hno,_⟩ := hP.multiplier
  let L : Loop p.field := ⟨z,hz,⟨T/2,0,hno _ ⟨by linarith,by linarith⟩⟩,T,hT,hper⟩
  have hL : range L.z = Γ := hΓ
  rw [← hL] at hs hP
  obtain ⟨x⟩ := nonempty_twoArcs_of_range hp.1 hp.2.2.2 L hy hs
  obtain ⟨v⟩ := ray_pair p hp L hno x.pos
  exact ⟨L,v,hP,v.pair hP hno⟩

theorem ray_above {L : Loop p.field} (v : RayPair p hp L) : v.above := by
  intro y hy
  have he := hp.1.trans hy.1
  rw [Perko.Chart.back_damping,chart_damping p he hp.2.2.2]
  exact neg_neg_of_pos (div_pos (mul_pos (sub_pos.mpr hy.1) (by linarith)) he)

theorem ray_below {L : Loop p.field} (v : RayPair p hp L) : v.below := by
  intro y hy
  have he := v.rows.low.trans_le hy.1
  rw [Perko.Chart.back_damping,chart_damping p he hp.2.2.2]
  exact neg_pos.mpr (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hy.2) (by linarith)) he)

def rayI {L : Loop p.field} (v : RayPair p hp L) {P : ℝ → ℝ} {r : ℝ}
    (s : EnergyPair (rayLine p hp) P r v.E v.H v.B L.T) :=
  v.lowerData s.i (ray_below p hp v) (v.times.2 neg_one_lt_zero).1.symm

def rayO {L : Loop p.field} (v : RayPair p hp L) {P : ℝ → ℝ} {r : ℝ}
    (s : EnergyPair (rayLine p hp) P r v.E v.H v.B L.T) :=
  v.upperData s.o (ray_above p hp v) (v.times.2 neg_one_lt_zero).2.symm

structure RayData (m : Plane) (r : ℝ) where
  w : RayVisit p.field m r
  v : RayPair p hp w.L
  s : EnergyPair (rayLine p hp) (rayReturn p.field m) r v.E v.H v.B w.L.T
  positive : 0 < deriv s.χ r

theorem ray_data {m : Plane} {r : ℝ} (hm : p.field.eval m = 0) (hy : 0 < m.2) (hr : 0 < r)
    (hf : p.field.FirstHit (markRay m) (launch m r) (launch m r)) :
    Nonempty (RayData p hp m r) := by
  obtain ⟨w⟩ := ray_visit hm hr hf ((chart p).ray_up hm hy hr)
  have hh := Perko.Chart.visit_high (p := chart p) w hy
  obtain ⟨v⟩ := ray_pair p hp w.L w.hno hh
  obtain ⟨s,hs⟩ := w.oriented (rayLine_pos p hp) v.inside v.energies_pos.1 v.energies_pos.2
    ((chart p).backChange.map.injective v.begin_visit) v.terminal
  exact ⟨⟨w,v,s,hs⟩⟩

namespace RayData
variable {p hp} {m : Plane} {r : ℝ} (d : RayData p hp m r)
def i := rayI p hp d.v d.s
def o := rayO p hp d.v d.s
def time := EnergyArc.loss d.s.i d.v.E

theorem duration (hn : deriv (rayReturn p.field m) r = 1) :
    d.time = EnergyArc.loss d.s.o d.v.E :=
  (d.s.curvature (d.w.ret.smooth.of_le (by norm_num)) d.w.ret.fixed hn
    ((EnergyArc.smooth_loss d.s.i d.s.start d.s.finish).of_le le_top)
    ((EnergyArc.smooth_loss d.s.o d.s.start d.s.finish).of_le le_top)
    (EnergyArc.multiplier d.s.i d.s.start d.s.finish)
    (EnergyArc.multiplier d.s.o d.s.start d.s.finish)).1

/-- Both observations use the common remaining duration. -/
theorem curvature (hn : deriv (rayReturn p.field m) r = 1) :
    ∃ k : ℝ, 0 < k ∧ iteratedDeriv 2 (rayReturn p.field m) r =
      k * (d.o.curve.T d.time - d.i.curve.T d.time) := by
  let i := d.i.arc
  let o := d.o.arc
  obtain ⟨ht,he⟩ := d.s.curvature_response (d.w.ret.smooth.of_le (by norm_num)) d.w.ret.fixed hn i o
  refine ⟨deriv d.s.χ r * Response.Q (i.τ d.v.E) i.p i.n,
    mul_pos d.positive (Response.Q_pos i.n_pos i.p_gt),?_⟩
  rw [← ht] at he
  exact he

theorem curvature_pos (hn : deriv (rayReturn p.field m) r = 1)
    (ht : d.i.curve.T d.time < d.o.curve.T d.time) :
    0 < iteratedDeriv 2 (rayReturn p.field m) r := by
  obtain ⟨k,hk,he⟩ := d.curvature hn
  rw [he]
  exact mul_pos hk (sub_pos.mpr ht)

end RayData
end
end FourCycles.Saddle
