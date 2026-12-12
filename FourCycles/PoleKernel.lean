module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A bounded right inverse for the scalar equation at infinity

The coefficient `k` may have either sign. Rescaling the argument of an
exponential integral gives a bounded solution of `u' + k u = f` on
the entire line. This addresses both cases of the escape argument for the auxiliary Perko bound.
-/

namespace FourCycles.Perko.Pole

open Filter Set MeasureTheory
open scoped Topology BoundedContinuousFunction

noncomputable section

abbrev Line := ℝ →ᵇ ℝ

def weighted (k : ℝ) (f : Line) (s : ℝ) : ℝ := Real.exp s * f (s / k)

private theorem weighted_cont (k : ℝ) (f : Line) : Continuous (weighted k f) :=
  Real.continuous_exp.mul (f.continuous.comp (continuous_id.div_const k))

private theorem weighted_norm (k : ℝ) (f : Line) (s : ℝ) : ‖weighted k f s‖ ≤ Real.exp s * ‖f‖ := by
  rw [weighted, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (Real.exp_pos _).le

private theorem weighted_integrable (k : ℝ) (f : Line) (s : ℝ) :
    IntegrableOn (weighted k f) (Iic s) := by
  apply ((integrableOn_exp_Iic s).mul_const ‖f‖).mono'
  · exact (weighted_cont k f).aestronglyMeasurable
  · exact Eventually.of_forall (weighted_norm k f)

def primitive (k : ℝ) (f : Line) (s : ℝ) : ℝ := ∫ t in Iic s, weighted k f t

private theorem primitive_deriv (k : ℝ) (f : Line) (s : ℝ) :
    HasDerivAt (primitive k f) (weighted k f s) s := by
  have he : primitive k f = fun x => (∫ t in 0..x, weighted k f t) + primitive k f 0 := by
    funext x
    exact eq_add_of_sub_eq (intervalIntegral.integral_Iic_sub_Iic
      (weighted_integrable k f 0) (weighted_integrable k f x))
  rw [he]
  exact ((weighted_cont k f).integral_hasStrictDerivAt 0 s).hasDerivAt.add_const _

private theorem primitive_norm (k : ℝ) (f : Line) (s : ℝ) :
    ‖primitive k f s‖ ≤ Real.exp s * ‖f‖ := by
  have h := norm_integral_le_of_norm_le ((integrableOn_exp_Iic s).mul_const ‖f‖)
    (Eventually.of_forall (weighted_norm k f))
  rw [integral_mul_const, integral_exp_Iic] at h
  exact h

def solution (k : ℝ) (f : Line) (s : ℝ) :=
  primitive k f (k*s) / Real.exp (k*s) / k

theorem solution_deriv {k : ℝ} (hk : k ≠ 0) (f : Line) (s : ℝ) :
    HasDerivAt (solution k f) (f s - k * solution k f s) s := by
  have hd := (hasDerivAt_id s).const_mul k
  have he := (primitive_deriv k f (k*s)).comp s hd
  refine ((he.div hd.exp (Real.exp_ne_zero _)).div_const k).congr_deriv ?_
  dsimp [solution, weighted]
  rw [mul_div_cancel_left₀ _ hk]
  field_simp

theorem solution_bound (k : ℝ) (f : Line) (s : ℝ) :
    ‖solution k f s‖ ≤ ‖k‖⁻¹ * ‖f‖ := by
  rw [solution, norm_div, norm_div, Real.norm_of_nonneg (Real.exp_pos _).le, inv_mul_eq_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  rw [div_le_iff₀ (Real.exp_pos _), mul_comm ‖f‖]
  exact primitive_norm _ _ _

def solveL (k : ℝ) (hk : k ≠ 0) : Line →ₗ[ℝ] Line where
  toFun f := BoundedContinuousFunction.ofNormedAddCommGroup (solution k f)
    (continuous_iff_continuousAt.mpr fun s => (solution_deriv hk f s).continuousAt)
    _ (solution_bound k f)
  map_add' f g := by
    ext s
    change solution k (f + g) s = solution k f s + solution k g s
    have he : weighted k (f + g) = fun t => weighted k f t + weighted k g t := by
      funext t
      simp [weighted, mul_add]
    unfold solution primitive
    rw [he, integral_add (weighted_integrable k f _) (weighted_integrable k g _), add_div, add_div]
  map_smul' a f := by
    ext s
    change solution k (a • f) s = a * solution k f s
    have he : weighted k (a • f) = fun t => a * weighted k f t := by
      funext t
      simp [weighted, mul_left_comm]
    unfold solution primitive
    rw [he, integral_const_mul, mul_div_assoc, mul_div_assoc]

/-- Right inverse of `∂ + k` in the supremum norm. -/
def solve (k : ℝ) (hk : k ≠ 0) : Line →L[ℝ] Line :=
  (solveL k hk).mkContinuous ‖k‖⁻¹
    (fun f => BoundedContinuousFunction.norm_le_of_nonempty.mpr (solution_bound k f))

theorem solve_deriv (k : ℝ) (hk : k ≠ 0) (f : Line) (s : ℝ) :
    HasDerivAt (solve k hk f) (f s - k * solve k hk f s) s := solution_deriv hk f s

end
end FourCycles.Perko.Pole
