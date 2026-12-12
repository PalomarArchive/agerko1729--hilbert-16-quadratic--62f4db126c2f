module

public import FourCycles.RayCurve
public import FourCycles.BackChart

@[expose] public section

/-! # Ray returns with the smaller damping root active -/

open Set Filter
open scoped Topology ContDiff
namespace FourCycles.DoubleParams
noncomputable section
open Response Return
variable (p : DoubleParams) (hp : p.regular)

def lowLine := p.chart.backRep.pull ((upperSide p.chart.back 1).line one_ne_zero)

theorem lowLine_pos : 0 < p.lowLine.k := by
  change 0 < _ / (p.chart.backChange.scale * p.chart.backRep.A.det)
  rw [Perko.Chart.back_scale, Perko.Chart.back_det]
  exact div_pos (mul_pos (sq_pos_of_ne_zero (inv_ne_zero ((upperSide p.chart.back 1).weight_ne _)))
    zero_lt_one) (by norm_num)

abbrev LowPair (L : Loop p.field) :=
  Response.ChartPair (c := p.chart.back) p.chart.backChange p.lowLine 1 L

structure LowRayData (hp : p.regular) (m : Plane) (r : ℝ) where
  w : RayVisit p.field m r
  v : p.LowPair w.L
  s : EnergyPair p.lowLine (rayReturn p.field m) r v.E v.H v.B w.L.T
  positive : 0 < deriv s.χ r
  cap : v.rows.h < p.K

theorem low_ray_data {m : Plane} {r : ℝ} (hm : p.field.eval m = 0) (hy : 0 < m.2)
    (hK : m.2 < p.K) (hv : p.V ≤ 0) (hr : 0 < r)
    (hf : p.field.FirstHit (markRay m) (launch m r) (launch m r)) :
    Nonempty (p.LowRayData hp m r) := by
  obtain ⟨w⟩ := ray_visit hm hr hf (p.chart.ray_up hm hy hr)
  have hh := Perko.Chart.visit_high (p := p.chart) w hy
  have hmark := Perko.Chart.visit_mark (p := p.chart) w hm
  obtain ⟨f⟩ := Perko.Chart.frame.nonempty_span w.L p.chart.hor_T
  obtain ⟨g,hl,hu,_⟩ := p.graph_of_span hp w.L f hh hmark hm
  obtain ⟨hg,hc⟩ := g.low_only hp hK hv
  let e := p.chart.backChange
  let H := e.tour w.L
  have he (t : ℝ) : (H.z t).2 = (w.L.z (-t)).2 := by
    change (p.chart.backChange.map (w.L.z ((-1)*t))).2 = _
    rw [neg_one_mul,Perko.Chart.back_apply]
  have hpos (t : ℝ) : 0 < (H.z t).2 := by rw [he]; exact hh _
  obtain ⟨a⟩ := visits H hpos (e.tour_primitive w.L w.hno)
  have hz (t : ℝ) : (w.L.z t).2 ∈ Icc a.l a.h := by
    simpa only [he,neg_neg] using a.all (-t)
  have hcap : a.h < p.K := by
    have hx := a.uy _ (right_mem_Icc.mpr a.lh.le)
    rw [he] at hx
    have ht := f.hi (-(a.u a.h))
    simp only [Perko.Chart.height,hx] at ht
    exact ht.trans_lt (hu ▸ hc)
  let v : p.LowPair w.L := ⟨a,⟨(hz f.a).1.trans_lt (hl ▸ hg.start),
    (hu ▸ hg.stop).trans_le (hz f.b).2⟩,p.chart.backRep.smooth,Side.pull_line _ p.chart.backRep _⟩
  obtain ⟨s,hs⟩ := w.oriented p.lowLine_pos v.inside v.energies_pos.1 v.energies_pos.2
    (p.chart.backChange.map.injective v.begin_visit) v.terminal
  exact ⟨⟨w,v,s,hs,hcap⟩⟩

namespace LowRayData
variable {p hp} {m : Plane} {r : ℝ} (d : p.LowRayData hp m r)

theorem above : d.v.above := by
  intro y hy
  have hn := zero_lt_one.trans hy.1
  rw [Perko.Chart.back_damping,p.damping_eq hp hn.ne']
  exact neg_neg_of_pos (div_pos
    (neg_pos.mpr (mul_neg_of_pos_of_neg (sub_pos.mpr hy.1) (sub_neg.mpr (hy.2.trans_lt d.cap)))) hn)

theorem below : d.v.below := by
  intro y hy
  have hn := d.v.rows.low.trans_le hy.1
  rw [Perko.Chart.back_damping,p.damping_eq hp hn.ne']
  exact neg_pos.mpr (div_neg_of_neg_of_pos
    (neg_neg_of_pos (mul_pos_of_neg_of_neg (sub_neg.mpr hy.2) (sub_neg.mpr (hy.2.trans hp.1)))) hn)

def i := (d.v.lowerData d.s.i d.below (d.v.times.2 neg_one_lt_zero).1.symm).unfolded
def o := (d.v.upperData d.s.o d.above (d.v.times.2 neg_one_lt_zero).2.symm).unfolded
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

end LowRayData
end
end FourCycles.DoubleParams
