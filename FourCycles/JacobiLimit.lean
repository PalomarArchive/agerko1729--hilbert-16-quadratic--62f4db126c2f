module

public import FourCycles.JacobiEnvelope
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-!
# The curvature integral for a single Jacobi flight

Lemma 15.3, starting with the regular section variation
identity against the Jacobi column. The truncation parameter tends to zero
through positive real values. Pointwise limits and a uniform curvature bound
are hypotheses of the singular limit theorem.
-/

noncomputable section

namespace FourCycles.Jacobi

open Set MeasureTheory Filter
open scoped Topology

def rawWeight (Z : ℝ → ℝ) (x : ℝ) := x^2 * (1-x) * Z x

/-- A regular section has finite endpoint derivatives. The Green identity
comes from differentiating the trajectory with duration as parameter. -/
structure RegularFlight (J Z : ℝ → ℝ) (tE tEE : ℝ) : Prop where
  diff₀ : ∀ x ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ J x
  diff₁ : ∀ x ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (deriv J) x
  slope : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt (deriv (deriv J)) ((1 - 2*x) * Z x) x
  contZ : ContinuousOn Z (Icc 0 1)
  green : 2 * (1/2 + tEE / tE^2) = -2 * J 0 - deriv J 1 - ∫ x in (0 : ℝ)..1, rawWeight Z x

private def primitive (u : ℝ) (J : ℝ → ℝ) (x : ℝ) : ℝ :=
  (x^2-u) * deriv (deriv J) x - 2*x * deriv J x + 2 * J x

private theorem RegularFlight.primitive_deriv {J Z : ℝ → ℝ} {tE tEE x : ℝ}
    (h : RegularFlight J Z tE tEE) (hx : x ∈ Icc (0 : ℝ) 1) (u : ℝ)
    (hm : (x^2-u) * (1-2*x) = 2*x^2*(1-x) - min x (1-x)^2) :
    HasDerivAt (primitive u J) (2 * rawWeight Z x - weighted Z x) x := by
  have h₀ := (h.diff₀ x hx).hasDerivAt
  have h₁ := (h.diff₁ x hx).hasDerivAt
  have h₂ := h.slope x hx
  have a := hasDerivAt_id x
  convert! ((((a.pow 2).sub_const u).mul h₂).sub ((a.const_mul 2).mul h₁)).add
    (h₀.const_mul 2) using 1
  simp only [rawWeight, weighted, Pi.pow_apply, id_eq]
  linear_combination -(Z x) * hm

/-- Equation (15.4) on a regular section. A piecewise quadratic primitive
performs the two integrations that eliminate `J'(1)`. -/
theorem RegularFlight.flight {J Z : ℝ → ℝ} {tE tEE : ℝ} (h : RegularFlight J Z tE tEE) :
    Flight J Z tE tEE := by
  have h₀ : (0 : ℝ) ≤ 1/2 := by norm_num
  have h₁ : (1/2 : ℝ) ≤ 1 := by norm_num
  have hw : IntervalIntegrable (weighted Z) volume 0 1 := by
    have hmin : Continuous (fun x : ℝ => min x (1-x)^2) := by fun_prop
    exact (hmin.continuousOn.mul h.contZ).intervalIntegrable_of_Icc (h₀.trans h₁)
  refine ⟨fun r hr => (h.diff₀ r hr).continuousAt.continuousWithinAt,
    fun r hr => h.diff₀ r (Ioo_subset_Icc_self hr), fun r hr => h.diff₁ r (Ioo_subset_Icc_self hr),
    fun r hr => h.slope r (Ioo_subset_Icc_self hr),
    h.contZ.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num)), hw, ?_⟩
  have hrw : IntervalIntegrable (rawWeight Z) volume 0 1 := by
    have hc : Continuous (fun x : ℝ => x^2 * (1-x)) := by fun_prop
    exact (hc.continuousOn.mul h.contZ).intervalIntegrable_of_Icc (h₀.trans h₁)
  let v := fun x => 2 * rawWeight Z x - weighted Z x
  have hint : IntervalIntegrable v volume 0 1 := (hrw.const_mul 2).sub hw
  have il : IntervalIntegrable v volume 0 (1/2) := hint.mono_set (by
    rw [uIcc_of_le h₀, uIcc_of_le (h₀.trans h₁)]
    exact Icc_subset_Icc_right h₁)
  have ir : IntervalIntegrable v volume (1/2) 1 := hint.mono_set (by
    rw [uIcc_of_le h₁, uIcc_of_le (h₀.trans h₁)]
    exact Icc_subset_Icc_left h₀)
  have hleft : (∫ x in (0 : ℝ)..(1/2), v x) = primitive 0 J (1/2) - primitive 0 J 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ il
    rw [uIcc_of_le h₀]
    intro x hx
    refine h.primitive_deriv ⟨hx.1, hx.2.trans h₁⟩ 0 ?_
    rw [min_eq_left (by linarith [hx.2])]
    ring
  have hright : (∫ x in (1/2 : ℝ)..1, v x) = primitive 1 J 1 - primitive 1 J (1/2) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ ir
    rw [uIcc_of_le h₁]
    intro x hx
    refine h.primitive_deriv ⟨h₀.trans hx.1, hx.2⟩ 1 ?_
    rw [min_eq_right (by linarith [hx.1])]
    ring
  have hs := intervalIntegral.integral_add_adjacent_intervals il ir
  rw [hleft, hright] at hs
  dsimp only [v, primitive] at hs
  rw [intervalIntegral.integral_sub (hrw.const_mul 2) hw, intervalIntegral.integral_const_mul] at hs
  linarith only [hs, h.green]

/-- The common majorant has an inverse square root singularity at each endpoint. -/
def majorant (x : ℝ) : ℝ := min x (1 - x) ^ (-(1/2 : ℝ))

theorem integrable_majorant : IntervalIntegrable majorant volume 0 1 := by
  have hl := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1/2)
    (show (-1 : ℝ) < -(1/2) by norm_num)
  have hr := (hl.comp_sub_left 1).symm
  rw [show (1 : ℝ) - 1/2 = 1/2 by norm_num, sub_zero] at hr
  have hl' : IntervalIntegrable majorant volume 0 (1/2) := by
    refine (intervalIntegrable_congr ?_).mp hl
    rw [uIoc_of_le (by norm_num)]
    intro x hx
    rw [majorant, min_eq_left (by linarith [hx.2])]
  have hr' : IntervalIntegrable majorant volume (1/2) 1 := by
    refine (intervalIntegrable_congr ?_).mp hr
    rw [uIoc_of_le (by norm_num)]
    intro x hx
    rw [majorant, min_eq_right (by linarith [hx.1])]
  exact hl'.trans hr'


/-- Multiplication by the quadratic endpoint weight weakens the pole to
an integrable one, uniformly in the truncation parameter. -/
theorem majorant_bound {Z : ℝ → ℝ} {C ε x : ℝ}
    (hc : 0 ≤ C) (hε : 0 ≤ ε) (hx : x ∈ Ioo (0 : ℝ) 1)
    (h : |Z x| ≤ C * (ε + min x (1-x)) ^ (-(5/2 : ℝ))) :
    ‖weighted Z x‖ ≤ C * majorant x := by
  let m := min x (1-x)
  have hm : 0 < m := lt_min hx.1 (sub_pos.mpr hx.2)
  have hp : (ε + m) ^ (-(5/2 : ℝ)) ≤ m ^ (-(5/2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hm (by linarith) (by norm_num)
  have hv : m^2 * m ^ (-(5/2 : ℝ)) = m ^ (-(1/2 : ℝ)) := by
    rw [← Real.rpow_two, ← Real.rpow_add hm]
    norm_num
  change ‖m^2 * Z x‖ ≤ C * m ^ (-(1/2 : ℝ))
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), ← hv, mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left hp hc)) (sq_nonneg _)

/-- Truncated flights are supplied at every sufficiently small positive section height.
Only interior convergence of the curvature and the displayed boundary and
duration data are required. -/
structure Truncations (J Z : ℝ → ℝ) (tE tEE : ℝ) where
  rate : ℝ → ℝ → ℝ
  curvature : ℝ → ℝ → ℝ
  first : ℝ → ℝ
  second : ℝ → ℝ
  regular : ∀ᶠ ε in 𝓝[>] (0 : ℝ), RegularFlight (rate ε) (curvature ε) (first ε) (second ε)
  firstLim : Tendsto first (𝓝[>] 0) (𝓝 tE)
  secondLim : Tendsto second (𝓝[>] 0) (𝓝 tEE)
  leftLim : Tendsto (fun ε => rate ε 0) (𝓝[>] 0) (𝓝 (J 0))
  rightLim : Tendsto (fun ε => rate ε 1) (𝓝[>] 0) (𝓝 (J 1))
  centerLim : Tendsto (fun ε => deriv (deriv (rate ε)) (1/2)) (𝓝[>] 0) (𝓝 (deriv (deriv J) (1/2)))
  curvatureLim : ∀ x ∈ Ioo (0 : ℝ) 1, Tendsto (fun ε => curvature ε x) (𝓝[>] 0) (𝓝 (Z x))
  C : ℝ
  C_nonneg : 0 ≤ C
  bound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ Ioo (0 : ℝ) 1,
    |curvature ε x| ≤ C * (ε + min x (1-x)) ^ (-(5/2 : ℝ))

namespace Truncations

variable {J Z : ℝ → ℝ} {tE tEE : ℝ} (a : Truncations J Z tE tEE)

private theorem weighted_bound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ Ioo (0 : ℝ) 1,
    ‖weighted (a.curvature ε) x‖ ≤ a.C * majorant x := by
  filter_upwards [self_mem_nhdsWithin, a.bound] with ε hε hb
  exact fun x hx => majorant_bound a.C_nonneg (le_of_lt hε) hx (hb x hx)

private theorem weighted_limit {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun ε => weighted (a.curvature ε) x) (𝓝[>] 0) (𝓝 (weighted Z x)) :=
  (a.curvatureLim x hx).const_mul _

/-- The weighted curvature on the original flight is ordinarily integrable. -/
theorem integrable (a : Truncations J Z tE tEE) (hZ : ContinuousOn Z (Ioo 0 1)) :
    IntervalIntegrable (weighted Z) volume 0 1 := by
  have hc : ContinuousOn (weighted Z) (Ioo 0 1) := by
    have hv : Continuous (fun x : ℝ => min x (1-x)^2) := by fun_prop
    exact hv.continuousOn.mul hZ
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)]
  have hm := (intervalIntegrable_iff_integrableOn_Ioo_of_le
    (show (0 : ℝ) ≤ 1 by norm_num)).mp (integrable_majorant.const_mul a.C)
  refine hm.mono' (hc.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact le_of_tendsto (a.weighted_limit hx).norm (a.weighted_bound.mono fun ε h => h x hx)

/-- Dominated convergence for the original singular orbit, before matching. -/
theorem integral_limit :
    Tendsto (fun ε => ∫ x in (0 : ℝ)..1, weighted (a.curvature ε) x)
      (𝓝[>] 0) (𝓝 (∫ x in (0 : ℝ)..1, weighted Z x)) := by
  have h₀ : (0 : ℝ) ≤ 1 := by norm_num
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun x => a.C * majorant x) ?_ ?_ (integrable_majorant.const_mul _) ?_
  · filter_upwards [a.regular] with ε h
    rw [uIoc_of_le h₀]
    exact h.flight.integrable.1.aestronglyMeasurable
  · filter_upwards [a.weighted_bound] with ε hb
    rw [uIoc_of_le h₀]
    filter_upwards [Measure.ae_ne volume (1 : ℝ)] with x hne hx
    exact hb x ⟨hx.1, hx.2.lt_of_ne hne⟩
  · rw [uIoc_of_le h₀]
    filter_upwards [Measure.ae_ne volume (1 : ℝ)] with x hne hx
    exact a.weighted_limit ⟨hx.1, hx.2.lt_of_ne hne⟩

/-- Recover (15.4) on the original flight with section poles. -/
theorem flight (a : Truncations J Z tE tEE) (ht : tE ≠ 0)
    (hc : ContinuousOn J (Icc 0 1)) (hz : ContinuousOn Z (Ioo 0 1))
    (h₀ : ∀ r ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ J r)
    (h₁ : ∀ r ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (deriv J) r)
    (h₂ : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt (deriv (deriv J)) ((1 - 2*r) * Z r) r) :
    Flight J Z tE tEE := by
  refine ⟨hc, h₀, h₁, h₂, hz.continuousAt (Ioo_mem_nhds (by norm_num) (by norm_num)),
    a.integrable hz, ?_⟩
  have hl := (((a.secondLim.div (a.firstLim.pow 2) (pow_ne_zero _ ht)).const_add (1/2)).const_mul 4)
  have hr := (((a.leftLim.add a.rightLim).const_mul (-2)).sub a.centerLim).sub a.integral_limit
  exact tendsto_nhds_unique (hl.congr' (a.regular.mono fun ε h => h.flight.variation)) hr

end Truncations

end FourCycles.Jacobi
