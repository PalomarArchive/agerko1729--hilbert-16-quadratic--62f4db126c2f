module

public import FourCycles.RayCorrection
public import FourCycles.TouchTrial

@[expose] public section

/-!
# Signed lower flight from a regular upper ray

The segment ends at zero remaining duration, and retains the
terminal response of the whole physical passage.
-/

open Set Filter
open scoped Topology ContDiff
namespace FourCycles.DoubleParams
noncomputable section
open Return Response

variable (p : DoubleParams) (hp : p.regular)
private theorem lower_y (x : ℝ) : (lowerSide p.chart p.K).y x = p.K-x := by
  simp [lowerSide,Side.y,sub_eq_add_neg]

include hp in
private theorem lower_d (x : ℝ) (hx : x < p.K) :
    (lowerSide p.chart p.K).a x = -p.Fd (p.K-x) := by
  have hh : 0 < (lowerSide p.chart p.K).y x := by rw [lower_y]; exact sub_pos.mpr hx
  rw [p.drag_eq _ hp hh,lower_y]
  simp [lowerSide]

include hp in
private theorem lower_root : deriv (lowerSide p.chart p.K).a (p.K-1) < 0 := by
  let y := fun x : ℝ => p.K-x
  let l := p.K-1
  have hy : y l = 1 := by unfold y l; ring
  have ht := (hasDerivAt_id' l).const_sub p.K
  let f := fun x => x * p.S (y x) / y x ^ 3
  have he : (lowerSide p.chart p.K).a =ᶠ[𝓝 l] fun x => (l-x)*f x := by
    filter_upwards [eventually_lt_nhds (sub_lt_self p.K zero_lt_one)] with x hx
    rw [p.lower_d hp _ hx]
    dsimp [l,f,y,Fd,A]
    ring
  have h₁ : 0 < y l := by rw [hy]; exact zero_lt_one
  have hf : DifferentiableAt ℝ f l := ((differentiableAt_id.mul
    ((p.S_deriv h₁).differentiableAt.comp l ht.differentiableAt)).div
      (ht.differentiableAt.pow 3) (pow_ne_zero _ h₁.ne'))
  have hd := ((((hasDerivAt_id' l).const_sub l).mul hf.hasDerivAt).congr_of_eventuallyEq he).deriv
  change deriv _ l < 0
  rw [hd]
  have hpos : 0 < f l := div_pos (mul_pos (sub_pos.mpr hp.1) (p.S_pos h₁)) (pow_pos h₁ _)
  linarith

namespace RayData
variable {p hp} {m : Plane} {r : ℝ} (d : p.RayData hp m r)

def trial := d.v.lowerTrial d.s.o (d.v.times.1 zero_lt_one).2.symm

theorem trial_fold (hm : p.field.eval m = 0) (hK : p.K < m.2)
    (hs : ∀ y ∈ Ico d.v.rows.l 1, p.slope y < 1/4) (hw : d.v.rows.l ≤ 1) :
    Trial.Fold d.trial.v (p.K-1) := by
  let s := lowerSide p.chart p.K
  let w := d.trial
  have hh : p.K-1 ≤ w.v.h := by rw [w.height]; linarith
  have hel : w.v.h < p.K := by rw [w.height]; exact sub_lt_self _ d.v.rows.low
  have ha (x : ℝ) (hx : x ∈ Ioo (p.K-1) w.v.h) : w.v.a x < 0 := by
    have h₁ := hx.2.trans hel
    rw [w.drag,p.lower_d hp x h₁]
    exact neg_neg_of_pos ((p.Fd_sign hp (sub_pos.mpr h₁)).1 (.inl (by linarith [hx.1])))
  refine ⟨sub_pos.mpr hp.1,hh,?_,?_,?_,ha,?_,?_,w.stop,w.simple⟩
  · rw [w.drag,p.lower_d hp _ (sub_lt_self _ zero_lt_one),sub_sub_cancel]
    simp [Fd,A]
  · rw [w.drag]; exact p.lower_root hp
  · intro x hx
    have h₁ := hx.2.trans_le hh |>.trans hel
    rw [w.drag,p.lower_d hp _ h₁]
    exact neg_pos.mpr ((p.Fd_sign hp (sub_pos.mpr h₁)).2 (by linarith [hx.2]) (sub_lt_self _ hx.1))
  · intro x hx
    have he : s.y x ∈ Ico d.v.rows.l 1 := by
      rw [lower_y]
      constructor <;> linarith [hx.1,hx.2,w.height]
    have hy := d.v.rows.low.trans_le he.1
    have hg := hs _ he
    have hneg := ha x hx
    rw [w.drag] at hneg
    rw [w.drag,w.force,p.slope_discriminant s hp hy he.2.ne (he.2.trans hp.1).ne]
    exact mul_neg_of_neg_of_pos (Odd.pow_neg (by decide) hneg) (sub_pos.mpr hg)
  · intro x hx
    have he : s.y x ∈ Ico d.v.rows.l m.2 := by
      rw [lower_y]
      constructor <;> linarith [hx.1,hx.2,w.height]
    rw [w.force]
    apply s.b_neg _ (d.v.rows.low.trans_le he.1)
    simpa only [s,lowerSide,neg_one_mul,neg_neg_iff_pos] using d.restoring hm hK _ he

def middle (hm : p.field.eval m = 0) (hK : p.K < m.2)
    (hs : ∀ y ∈ Ico d.v.rows.l 1, p.slope y < 1/4) (hw : d.v.rows.l ≤ 1) (hn : deriv (rayReturn p.field m) r = 1) :
    Trial.Segment d.trial.v (p.K-1) :=
  Classical.choice ((d.trial_fold hm hK hs hw).segment (d.i.v.duration_pos.trans_eq (d.duration hn)))

variable (v : Trial.Segment d.trial.v (p.K-1))

theorem middle_row {t : ℝ} (ht : t ∈ Ioo 0 (EnergyArc.loss d.s.o d.v.E)) :
    p.K-v.X t ∈ Ioo 1 p.K := by
  have hh := v.X_interior ht
  exact ⟨by linarith [hh.2,v.bound.2],sub_lt_self _ hh.1⟩

theorem middle_input {t : ℝ} (ht : t ∈ Ioo 0 (EnergyArc.loss d.s.o d.v.E)) :
    v.curve.input t = p.slope (p.K-v.X t) := by
  let s := lowerSide p.chart p.K
  let x := v.X t
  have hr : s.y x ∈ Ioo 1 p.K := by rw [lower_y]; exact d.middle_row v ht
  have hx := v.X_interior ht
  have he := v.slope_eq hx
  have hn := (v.damping _ hx).ne'
  rw [d.trial.drag,d.trial.force,p.slope_discriminant s hp (zero_lt_one.trans hr.1) hr.1.ne' hr.2.ne] at he
  rw [d.trial.drag] at hn
  have hh := mul_left_cancel₀ (pow_ne_zero 3 hn) he
  rw [lower_y] at hh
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
  rfl

end RayData
end
end FourCycles.DoubleParams
