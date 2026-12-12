module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The Jacobi sign criterion (§15)

Here `d3` is the third derivative of exterior minus interior return energy.
The sign calculation uses the Taylor-subtracted ordinary Lebesgue integral.
-/

noncomputable section

namespace FourCycles
namespace Jacobi

open Set MeasureTheory

/-- The Taylor quadratic of the difference in Jacobi rates at the turn. -/
def quadratic (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  f (1/2) + deriv f (1/2) * (r - 1/2) + deriv (deriv f) (1/2) * (r - 1/2)^2 / 2

def central (f : ℝ → ℝ) : ℝ :=
  3/2 * deriv (deriv f) (1/2) + 4 * f (1/2)

/-- The value at the turn is immaterial to the integral. Lean's total division sets it to zero. -/
def remainder (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  (quadratic f r - f r) / (r - 1/2)^4

/-- A uniform fourth-order remainder estimate implies ordinary integrability. -/
theorem integrable_remainder {f : ℝ → ℝ} {K : ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hK : 0 ≤ K)
    (hbound : ∀ r ∈ Icc (0 : ℝ) 1, |quadratic f r - f r| ≤ K * (r - 1/2)^4) :
    IntervalIntegrable (remainder f) volume 0 1 := by
  have hp : Continuous (quadratic f) := by unfold quadratic; fun_prop
  have hd : Continuous (fun r : ℝ => (r - 1/2)^4) := by fun_prop
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  apply (intervalIntegrable_const (c := K)).mono_fun'
  · rw [uIoc_of_le h01]
    have hm := (hp.continuousOn.sub (hf.mono Ioc_subset_Icc_self)).aemeasurable
      (μ := volume) measurableSet_Ioc
    exact (hm.div hd.measurable.aemeasurable).aestronglyMeasurable
  · rw [uIoc_of_le h01]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    by_cases heq : r = 1/2
    · simpa [remainder, heq] using hK
    · have hne : r - 1/2 ≠ 0 := sub_ne_zero.mpr heq
      have hpos : 0 < (r - 1/2)^4 := by positivity
      rw [remainder, Real.norm_eq_abs, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
      exact hbound r ⟨hr.1.le, hr.2⟩

/-- The nonnegative Taylor gap is strict on a whole subinterval after the turn. -/
theorem integral_remainder_pos {f : ℝ → ℝ}
    (hint : IntervalIntegrable (remainder f) volume 0 1)
    (hle : ∀ r ∈ Icc (0 : ℝ) 1, f r ≤ quadratic f r)
    (hstrict : ∃ b ∈ Ioc (1/2 : ℝ) 1, ∀ r ∈ Ioo (1/2 : ℝ) b, f r < quadratic f r) :
    0 < ∫ r in (0 : ℝ)..1, remainder f r := by
  have hn : 0 ≤ᵐ[volume.restrict (uIoc (0 : ℝ) 1)] remainder f := by
    rw [uIoc_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact div_nonneg (sub_nonneg.mpr (hle r ⟨hr.1.le, hr.2⟩)) (by positivity)
  rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hn hint]
  obtain ⟨b, hb, hs⟩ := hstrict
  have hi : Ioo (1/2 : ℝ) b ⊆ Function.support (remainder f) ∩ Ioc 0 1 := by
    intro r hr
    have h : 0 < remainder f r :=
      div_pos (sub_pos.mpr (hs r hr)) (pow_pos (sub_pos.mpr hr.1) _)
    exact ⟨h.ne', lt_trans (by norm_num) hr.1, hr.2.le.trans hb.2⟩
  exact ⟨by norm_num, ((Measure.measure_Ioo_pos _).mpr hb.1).trans_le (measure_mono hi)⟩

/-- The nonpositive case of the central coefficient in Lemma 15.8. -/
theorem central_nonneg {f : ℝ → ℝ}
    (hd : f (1/2) ≤ 0) (hl : 0 ≤ quadratic f 0) (hr : 0 ≤ quadratic f 1) :
    0 ≤ central f := by
  have hid : central f = 6 * (quadratic f 0 + quadratic f 1) - 8 * f (1/2) := by
    unfold central quadratic
    ring
  rw [hid]
  linarith

/-- Inputs from the two turn columns to Lemma 15.17.
Here `M` is the exterior sum, `N` the exterior difference, and `k` the
relative change of the sum. The slope equations are (15.2) at the turn. -/
structure TurnBounds (f : ℝ → ℝ) where
  M : ℝ
  N : ℝ
  k : ℝ
  δ : ℝ
  ε : ℝ
  κ : ℝ
  exteriorSecond : ℝ
  kappaSq : κ ^ 2 = 1 / 128
  kappaPos : 0 < κ
  nPos : 0 < N
  nBound : N < 5 / 12
  mBound : N + 2 * κ < M
  deltaBound : κ ^ 2 ≤ δ
  epsilonPos : 0 < ε
  excessBound : deriv f (1/2) < 3 * (1/6 - κ)^2
  turnValue : 4 * f (1/2) = k * M
  exteriorSlope : M * exteriorSecond / 2 = -4 * δ + N^2
  interiorSlope :
    (1 + k) * M * (exteriorSecond + deriv (deriv f) (1/2)) / 2 =
      4 * ε + (N - deriv f (1/2))^2

/-- Lemma 15.17, including the exact margin from completing the square. -/
theorem central_margin {f : ℝ → ℝ} (h : TurnBounds f) (hd : 0 < f (1/2)) :
    5 / 432 < (1 + h.k) * h.M / 3 * central f := by
  have hm : 0 < h.M := by linarith only [h.mBound, h.nPos, h.kappaPos]
  have hk : 0 < h.k := pos_of_mul_pos_left (by rw [← h.turnValue]; positivity) hm.le
  have hκ : 1 / 12 < h.κ := by nlinarith only [h.kappaPos, h.kappaSq]
  have hκ' : h.κ < 1 / 6 := by nlinarith only [h.kappaSq]
  have d₁ : deriv f (1/2) < 1 / 48 := by
    nlinarith only [h.excessBound, hκ, hκ']
  have hnd : 2 * h.N * deriv f (1/2) ≤ 5 / 288 := by
    nlinarith only [mul_le_mul_of_nonneg_left d₁.le h.nPos.le, h.nBound]
  have hNκ : 0 ≤ h.N + 2 * h.κ := by linarith only [h.nPos, h.kappaPos]
  have hb : h.N^2 - h.M^2 / 3 - 4 * h.δ ≤ h.M / 18 := by
    have hx : h.N - 4 * h.κ ≤ 1 / 12 := by linarith only [h.nBound, hκ]
    nlinarith only [h.deltaBound, h.mBound,
      mul_le_mul_of_nonneg_right hx hNκ, pow_le_pow_left₀ hNκ h.mBound.le 2]
  have ident : (1 + h.k) * h.M / 3 * central f =
      4 * (h.δ + h.ε) - 2 * h.N * deriv f (1/2) + (deriv f (1/2))^2 -
        h.k * (h.N^2 - h.M^2 / 3 - 4 * h.δ) + h.k^2 * h.M^2 / 3 := by
    unfold central
    rw [h.turnValue]
    linear_combination h.interiorSlope - (1 + h.k) * h.exteriorSlope
  rw [ident]
  nlinarith only [mul_le_mul_of_nonneg_left hb hk.le, hnd, h.deltaBound, h.kappaSq,
    h.epsilonPos, sq_nonneg (h.k * h.M - 1 / 12), sq_nonneg (deriv f (1/2))]

theorem central_pos {f : ℝ → ℝ} (h : TurnBounds f) (hd : 0 < f (1/2)) :
    0 < central f := by
  have hm : 0 < h.M := by linarith only [h.mBound, h.nPos, h.kappaPos]
  have hk : 0 < h.k := pos_of_mul_pos_left (by rw [← h.turnValue]; positivity) hm.le
  exact pos_of_mul_pos_right ((show (0 : ℝ) < 5 / 432 by norm_num).trans
    (central_margin h hd)) (by positivity)


/-! ## Integrating the curvature order in Lemma 15.3 -/

open Filter
open scoped Topology

/-- The weight `m(r)^2 / (1 - 2r)` on the half with endpoint `u` (0 or 1).
Writing it in partial fractions gives the same three derivatives on both halves. -/
def weight (u r : ℝ) : ℝ := 1 / (4 * (1 - 2*r)) + (1 - 2*r) / 4 + u - 1/2

def weight₁ (r : ℝ) : ℝ := 1 / (2 * (1 - 2*r)^2) - 1/2

def weight₂ (r : ℝ) : ℝ := 2 / (1 - 2*r)^3

/-- The derivative of this boundary term integrates the curvature three times by parts. -/
def boundary (u : ℝ) (g : ℝ → ℝ) (r : ℝ) : ℝ :=
  weight u r * deriv (deriv g) r - weight₁ r * deriv g r + weight₂ r * g r

def gap (f : ℝ → ℝ) (r : ℝ) : ℝ := f r - quadratic f r

def weighted (Z : ℝ → ℝ) (r : ℝ) : ℝ := min r (1 - r) ^ 2 * Z r

private theorem weight_derivs (u r : ℝ) (hn : 1 - 2*r ≠ 0) :
    HasDerivAt (weight u) (weight₁ r) r ∧ HasDerivAt weight₁ (weight₂ r) r ∧
      HasDerivAt weight₂ (12 / (1 - 2*r)^4) r := by
  have hr : HasDerivAt (fun r : ℝ => 1 - 2*r) (-2) r := by
    convert! ((hasDerivAt_id r).const_mul 2).const_sub 1 using 1
    norm_num
  have h0 := (hasDerivAt_const r (1 : ℝ)).div (hr.const_mul 4) (by simpa using hn)
  have h1 := (hasDerivAt_const r (1 : ℝ)).div ((hr.pow 2).const_mul 2) (by simpa using hn)
  have h2 := (hasDerivAt_const r (2 : ℝ)).div (hr.pow 3) (by simpa using hn)
  refine ⟨?_, ?_, ?_⟩
  · convert! (((h0.add (hr.div_const 4)).add_const u).sub_const (1/2)) using 1
    unfold weight₁
    field_simp
    ring
  · convert! (h1.sub_const (1/2)) using 1
    unfold weight₂
    simp only [Pi.pow_apply]
    field_simp
    ring
  · convert! h2 using 1
    simp only [Pi.pow_apply]
    field_simp
    ring

private theorem boundary_deriv {u r : ℝ} {f Z : ℝ → ℝ} (hn : 1 - 2*r ≠ 0)
    (hw : weight u r * (1 - 2*r) = min r (1 - r)^2)
    (h₀ : DifferentiableAt ℝ (gap f) r) (h₁ : DifferentiableAt ℝ (deriv (gap f)) r)
    (h₂ : HasDerivAt (deriv (deriv (gap f))) ((1 - 2*r) * Z r) r) :
    HasDerivAt (boundary u (gap f)) (weighted Z r - 3/4 * remainder f r) r := by
  obtain ⟨hw₀, hw₁, hw₂⟩ := weight_derivs u r hn
  have hgap : 12 / (1 - 2*r)^4 * gap f r = -(3/4 * remainder f r) := by
    unfold remainder gap
    rw [show r - 1/2 = -(1 - 2*r)/2 by ring]
    field_simp
    ring
  convert! ((hw₀.mul h₂).sub (hw₁.mul h₁.hasDerivAt)).add (hw₂.mul h₀.hasDerivAt) using 1
  unfold weighted
  rw [← hw, hgap]
  ring

/-- The hypotheses used in Lemma 15.3, after passing each orbit
separately to the singular section. Here `Z` is interior minus exterior. -/
structure IntegralData (f Z : ℝ → ℝ) : Prop where
  diff₀ : ∀ r ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (gap f) r
  diff₁ : ∀ r ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (deriv (gap f)) r
  slope : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt (deriv (deriv (gap f))) ((1 - 2*r) * Z r) r
  intZ : IntervalIntegrable (weighted Z) volume 0 1
  intGap : IntervalIntegrable (remainder f) volume 0 1
  left : Tendsto (boundary 0 (gap f)) (𝓝[>] 0) (𝓝 (-2 * quadratic f 0))
  right : Tendsto (boundary 1 (gap f)) (𝓝[<] 1) (𝓝 (2 * quadratic f 1))
  turnLeft : Tendsto (boundary 0 (gap f)) (𝓝[<] (1/2)) (𝓝 0)
  turnRight : Tendsto (boundary 1 (gap f)) (𝓝[>] (1/2)) (𝓝 0)

/-- Three integrations by parts on the two half intervals, using one-sided limits. -/
theorem integrate_curvature {f Z : ℝ → ℝ} (h : IntegralData f Z) :
    (∫ r in (0 : ℝ)..1, weighted Z r) =
      4 * f (1/2) + deriv (deriv f) (1/2) / 2 +
        3/4 * (∫ r in (0 : ℝ)..1, remainder f r) := by
  let v : ℝ → ℝ := fun r => weighted Z r - 3/4 * remainder f r
  have hint : IntervalIntegrable v volume 0 1 := h.intZ.sub (h.intGap.const_mul _)
  have h₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have h₁ : (1 / 2 : ℝ) < 1 := by norm_num
  have il : IntervalIntegrable v volume 0 (1/2) := hint.mono_set (by
    rw [uIcc_of_le h₀.le, uIcc_of_le (h₀.trans h₁).le]
    exact Icc_subset_Icc_right h₁.le)
  have ir : IntervalIntegrable v volume (1/2) 1 := hint.mono_set (by
    rw [uIcc_of_le h₁.le, uIcc_of_le (h₀.trans h₁).le]
    exact Icc_subset_Icc_left h₀.le)
  have hl : (∫ r in (0 : ℝ)..(1/2), v r) = 0 - (-2 * quadratic f 0) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto h₀ ?_ il h.left h.turnLeft
    intro r hr
    have hr' : r ∈ Ioo (0 : ℝ) 1 := ⟨hr.1, hr.2.trans h₁⟩
    have hn : 1 - 2 * r ≠ 0 := by linarith [hr.2]
    refine boundary_deriv hn ?_ (h.diff₀ r hr') (h.diff₁ r hr') (h.slope r hr')
    rw [weight, min_eq_left (by linarith [hr.2])]
    field_simp
    ring
  have hr : (∫ r in (1/2 : ℝ)..1, v r) = 2 * quadratic f 1 - 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto h₁ ?_ ir h.turnRight h.right
    intro r hr
    have hr' : r ∈ Ioo (0 : ℝ) 1 := ⟨h₀.trans hr.1, hr.2⟩
    have hn : 1 - 2 * r ≠ 0 := by linarith [hr.1]
    refine boundary_deriv hn ?_ (h.diff₀ r hr') (h.diff₁ r hr') (h.slope r hr')
    rw [weight, min_eq_right (by linarith [hr.1])]
    field_simp
    ring
  have hs := intervalIntegral.integral_add_adjacent_intervals il ir
  rw [hl, hr] at hs
  dsimp only [v] at hs
  rw [intervalIntegral.integral_sub h.intZ (h.intGap.const_mul _),
    intervalIntegral.integral_const_mul] at hs
  unfold quadratic at hs
  linarith only [hs]

/-- Equation (15.3) from the difference of (15.4) and the preceding boundary limits. -/
theorem taylor_integral {f Z : ℝ → ℝ} {d3 t tE tEE : ℝ} (h : IntegralData f Z)
    (hD : d3 = Real.exp (-t) * tEE)
    (hA : 4 * tEE / tE^2 = -deriv (deriv f) (1/2) - ∫ r in (0 : ℝ)..1, weighted Z r) :
    -(4 * Real.exp t * d3) / tE^2 =
      central f + 3/4 * (∫ r in (0 : ℝ)..1, remainder f r) := by
  have hid : Real.exp t * d3 = tEE := by
    rw [hD, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  rw [mul_assoc, hid, neg_div, hA, integrate_curvature h]
  unfold central
  ring


private theorem ratio_succ {F F' : ℝ → ℝ} {L c : ℝ} (n : ℕ)
    (hc : ContinuousAt F c) (h₀ : F c = 0)
    (hd : ∀ᶠ x in 𝓝[≠] c, HasDerivAt F (F' x) x)
    (hL : Tendsto (fun x => F' x / (x-c)^n) (𝓝[≠] c) (𝓝 L)) :
    Tendsto (fun x => F x / (x-c)^(n+1)) (𝓝[≠] c) (𝓝 (L / (n + 1 : ℝ))) := by
  have hd' : ∀ x : ℝ, HasDerivAt (fun y : ℝ => (y-c)^(n+1))
      ((n + 1 : ℝ) * (x-c)^n) x := by
    intro x
    convert! ((hasDerivAt_id x).sub_const c).pow (n+1) using 1
    simp
  have hp : ContinuousAt (fun x : ℝ => (x-c)^(n+1)) c := by fun_prop
  refine HasDerivAt.lhopital_zero_nhdsNE hd (.of_forall hd') ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_ne_zero (by positivity) (pow_ne_zero _ (sub_ne_zero.mpr hx))
  · rw [← h₀]
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  · simpa using hp.tendsto.mono_left (nhdsWithin_le_nhds (s := {c}ᶜ))
  · simpa only [div_div, mul_comm] using hL.div_const (n + 1 : ℝ)

/-- The derivative data in (15.2) and the Taylor conditions at the turn. -/
structure CurvatureData (f Z : ℝ → ℝ) : Prop where
  cont : ContinuousOn f (Icc 0 1)
  diff₀ : ∀ r ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (gap f) r
  diff₁ : ∀ r ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (deriv (gap f)) r
  slope : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt (deriv (deriv (gap f))) ((1 - 2*r) * Z r) r
  zCont : ContinuousAt Z (1/2)
  tangent : deriv (gap f) (1/2) = 0
  second : deriv (deriv (gap f)) (1/2) = 0

private noncomputable def linearTerm (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv f (1/2) + deriv (deriv f) (1/2) * (r - 1/2)

private theorem quadratic_deriv (f : ℝ → ℝ) (r : ℝ) :
    HasDerivAt (quadratic f) (linearTerm f r) r := by
  have h := (hasDerivAt_id r).sub_const (1/2)
  convert! ((h.const_mul (deriv f (1/2))).const_add (f (1/2))).add
    (((h.pow 2).const_mul (deriv (deriv f) (1/2))).div_const 2) using 1
  unfold linearTerm
  simp
  ring

private theorem linearTerm_deriv (f : ℝ → ℝ) (r : ℝ) :
    HasDerivAt (linearTerm f) (deriv (deriv f) (1/2)) r := by
  convert! (((hasDerivAt_id r).sub_const (1/2)).const_mul
    (deriv (deriv f) (1/2))).const_add (deriv f (1/2)) using 1
  simp

/-- Removing the Taylor polynomial leaves the curvature equation unchanged. -/
theorem curvatureData_of_slope {f Z : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hz : ContinuousAt Z (1/2))
    (h₀ : ∀ r ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ f r)
    (h₁ : ∀ r ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (deriv f) r)
    (h₂ : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt (deriv (deriv f)) ((1 - 2*r) * Z r) r) :
    CurvatureData f Z := by
  have g₀ : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt (gap f) (deriv f r - linearTerm f r) r :=
    fun r hr => (h₀ r hr).hasDerivAt.sub (quadratic_deriv f r)
  have g₁ : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt (deriv (gap f))
      (deriv (deriv f) r - deriv (deriv f) (1/2)) r := by
    intro r hr
    refine ((h₁ r hr).hasDerivAt.sub (linearTerm_deriv f r)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
    exact (g₀ x hx).deriv
  refine ⟨hf, fun r hr => (g₀ r hr).differentiableAt, fun r hr => (g₁ r hr).differentiableAt,
    ?_, hz, ?_, ?_⟩
  · intro r hr
    refine ((h₂ r hr).sub_const (deriv (deriv f) (1/2))).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
    exact (g₁ x hx).deriv
  · simpa [linearTerm] using (g₀ (1/2) (by norm_num)).deriv
  · simpa using (g₁ (1/2) (by norm_num)).deriv

/-- Three applications of l'Hôpital's rule, starting from the curvature equation.
The divided differences have finite two-sided limits even when `Z(1/2) = 0`. -/
theorem turn_limits {f Z : ℝ → ℝ} (h : CurvatureData f Z) :
    Tendsto (fun r => deriv (deriv (gap f)) r / (r - 1/2)^2) (𝓝[≠] (1/2)) (𝓝 (-Z (1/2))) ∧
    Tendsto (fun r => deriv (gap f) r / (r - 1/2)^3) (𝓝[≠] (1/2)) (𝓝 (-Z (1/2)/3)) ∧
    Tendsto (fun r => gap f r / (r - 1/2)^4) (𝓝[≠] (1/2)) (𝓝 (-Z (1/2)/12)) := by
  have hc : (1/2 : ℝ) ∈ Ioo 0 1 := by norm_num
  have hm : ∀ᶠ r in 𝓝[≠] (1/2 : ℝ), r ∈ Ioo 0 1 :=
    nhdsWithin_le_nhds (Ioo_mem_nhds hc.1 hc.2)
  have hs : Tendsto (fun r : ℝ => ((1 - 2*r) * Z r) / (r - 1/2)^1)
      (𝓝[≠] (1/2)) (𝓝 (-2 * Z (1/2))) := by
    apply ((h.zCont.tendsto.mono_left nhdsWithin_le_nhds).const_mul (-2)).congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hn : r - 1/2 ≠ 0 := sub_ne_zero.mpr hr
    rw [pow_one, eq_div_iff hn]
    ring
  have h₂ := ratio_succ 1 (h.slope _ hc).continuousAt h.second
    (hm.mono fun r hr => h.slope r hr) hs
  have h₁ := ratio_succ 2 (h.diff₁ _ hc).continuousAt h.tangent
    (hm.mono fun r hr => (h.diff₁ r hr).hasDerivAt) h₂
  have h₀ := ratio_succ 3 (h.diff₀ _ hc).continuousAt (by simp [gap, quadratic])
    (hm.mono fun r hr => (h.diff₀ r hr).hasDerivAt) h₁
  refine ⟨?_, ?_, ?_⟩
  · convert! h₂ using 2; ring
  · convert! h₁ using 2; ring
  · convert! h₀ using 2; ring

theorem remainder_limit {f Z : ℝ → ℝ} (h : CurvatureData f Z) :
    Tendsto (remainder f) (𝓝[≠] (1/2)) (𝓝 (Z (1/2) / 12)) := by
  have he : remainder f = fun r => -(gap f r / (r - 1/2)^4) := by
    funext r
    rw [remainder, gap, ← neg_div, neg_sub]
  rw [he]
  simpa only [neg_div, neg_neg] using (turn_limits h).2.2.neg

theorem CurvatureData.intGap {f Z : ℝ → ℝ} (h : CurvatureData f Z) :
    IntervalIntegrable (remainder f) volume 0 1 := by
  let F := Function.update (remainder f) (1/2) (Z (1/2) / 12)
  have hF : ContinuousOn F (Icc 0 1) := by
    refine continuousOn_update_iff.mpr ⟨?_, ?_⟩
    · have hp : Continuous (quadratic f) := by unfold quadratic; fun_prop
      have hd : Continuous (fun r : ℝ => (r - 1/2)^4) := by fun_prop
      exact (hp.continuousOn.sub (h.cont.mono diff_subset)).div hd.continuousOn
        (fun r hr => pow_ne_zero _ (sub_ne_zero.mpr hr.2))
    · intro _
      exact (remainder_limit h).mono_left (nhdsWithin_mono _ fun r hr => hr.2)
  apply (hF.intervalIntegrable_of_Icc (by norm_num)).congr_ae
  filter_upwards [Measure.ae_ne _ (1/2 : ℝ)] with r hr
  exact Function.update_of_ne hr _ _


/-- The two boundary terms vanish at the turn, including both orientations. -/
theorem CurvatureData.boundary_turn {f Z : ℝ → ℝ} (h : CurvatureData f Z) (u : ℝ) :
    Tendsto (boundary u (gap f)) (𝓝[≠] (1/2)) (𝓝 0) := by
  let x := fun r : ℝ => r - 1/2
  let A := fun r : ℝ => -x r/8 - (x r)^3/2 + (u - 1/2)*(x r)^2
  let B := fun r : ℝ => x r/8 - (x r)^3/2
  let C := fun r : ℝ => -x r/4
  have hA : Tendsto A (𝓝[≠] (1/2)) (𝓝 0) := by
    have h' : ContinuousAt A (1/2) := by unfold A x; fun_prop
    have heq : A (1/2) = 0 := by norm_num [A, x]
    rw [← heq]
    exact h'.tendsto.mono_left nhdsWithin_le_nhds
  have hB : Tendsto B (𝓝[≠] (1/2)) (𝓝 0) := by
    have h' : ContinuousAt B (1/2) := by unfold B x; fun_prop
    have heq : B (1/2) = 0 := by norm_num [B, x]
    rw [← heq]
    exact h'.tendsto.mono_left nhdsWithin_le_nhds
  have hC : Tendsto C (𝓝[≠] (1/2)) (𝓝 0) := by
    have h' : ContinuousAt C (1/2) := by unfold C x; fun_prop
    have heq : C (1/2) = 0 := by norm_num [C, x]
    rw [← heq]
    exact h'.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨h₂, h₁, h₀⟩ := turn_limits h
  have hh := ((hA.mul h₂).sub (hB.mul h₁)).add (hC.mul h₀)
  simp only [zero_mul, sub_zero, add_zero] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hn : r - 1/2 ≠ 0 := sub_ne_zero.mpr hr
  unfold A B C x boundary weight weight₁ weight₂
  rw [show 1 - 2*r = -2*(r - 1/2) by ring]
  generalize (r - 1/2) = y at hn ⊢
  field_simp
  ring

/-- Derivative decay at either endpoint. These limits suffice even for
unbounded first and second derivatives. -/
structure EndpointDecay (f : ℝ → ℝ) (u : ℝ) (l : Filter ℝ) : Prop where
  value : Tendsto f l (𝓝 0)
  first : Tendsto (fun r => (r-u) * deriv (gap f) r) l (𝓝 0)
  second : Tendsto (fun r => (r-u)^2 * deriv (deriv (gap f)) r) l (𝓝 0)

theorem EndpointDecay.boundary_endpoint {f : ℝ → ℝ} {u : ℝ} {l : Filter ℝ}
    (h : EndpointDecay f u l) (hu : u = 0 ∨ u = 1) (hl : l ≤ 𝓝 u) :
    Tendsto (boundary u (gap f)) l (𝓝 (-(2 / (1 - 2*u)^3 * quadratic f u))) := by
  have hn : 1 - 2*u ≠ 0 := by rcases hu with rfl | rfl <;> norm_num
  have hv : Continuous (fun r : ℝ => 1 - 2*r) := by fun_prop
  have hp : Continuous (quadratic f) := by unfold quadratic; fun_prop
  let L := fun r : ℝ => 2 * (1 - u - r) / (1 - 2*r)^2
  have hL : ContinuousAt L u := by
    unfold L
    exact (by fun_prop : ContinuousAt (fun r : ℝ => 2 * (1 - u - r)) u).div
      (hv.continuousAt.pow 2) (pow_ne_zero _ hn)
  have hw : ContinuousAt weight₂ u :=
    continuousAt_const.div (hv.continuousAt.pow 3) (pow_ne_zero _ hn)
  have hg := h.value.sub ((hp.tendsto u).mono_left hl)
  have hh := ((h.second.div ((hv.tendsto u).mono_left hl) hn).sub
    (h.first.mul (hL.tendsto.mono_left hl))).add ((hw.tendsto.mono_left hl).mul hg)
  simp only [zero_div, zero_mul, sub_zero, zero_sub, mul_neg, zero_add] at hh
  apply hh.congr'
  filter_upwards [((hv.tendsto u).mono_left hl).eventually_ne hn] with r hr
  unfold L boundary weight weight₁
  change _ + weight₂ r * gap f r = _
  simp only [Pi.div_apply]
  generalize hy : 1 - 2*r = y at hr ⊢
  field_simp
  rw [← hy]
  rcases hu with rfl | rfl <;> ring

theorem integralData_of_decay {f Z : ℝ → ℝ} (h : CurvatureData f Z)
    (hz : IntervalIntegrable (weighted Z) volume 0 1)
    (hl : EndpointDecay f 0 (𝓝[>] 0)) (hr : EndpointDecay f 1 (𝓝[<] 1)) :
    IntegralData f Z where
  diff₀ := h.diff₀
  diff₁ := h.diff₁
  slope := h.slope
  intZ := hz
  intGap := h.intGap
  left := by
    have hh := hl.boundary_endpoint (Or.inl rfl) nhdsWithin_le_nhds
    norm_num at hh ⊢
    exact hh
  right := by
    have hh := hr.boundary_endpoint (Or.inr rfl) nhdsWithin_le_nhds
    norm_num at hh ⊢
    exact hh
  turnLeft := (h.boundary_turn 0).mono_left (nhdsLT_le_nhdsNE _)
  turnRight := (h.boundary_turn 1).mono_left (nhdsGT_le_nhdsNE _)

/-- Curvature order at the turn alone proves strict separation nearby. -/
theorem CurvatureData.strict {f Z : ℝ → ℝ} (h : CurvatureData f Z) (hpos : 0 < Z (1/2)) :
    ∃ b ∈ Ioc (1/2 : ℝ) 1, ∀ r ∈ Ioo (1/2 : ℝ) b, f r < quadratic f r := by
  have hs := ((remainder_limit h).mono_left (nhdsGT_le_nhdsNE _)).eventually
    (eventually_gt_nhds (div_pos hpos (show (0 : ℝ) < 12 by norm_num)))
  obtain ⟨b, hb, hsb⟩ := (nhdsGT_basis (1/2 : ℝ)).eventually_iff.mp hs
  refine ⟨min b 1, ⟨lt_min hb (by norm_num), min_le_right _ _⟩, ?_⟩
  intro r hr
  have hv := hsb ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
  have hn : 0 < (r - 1/2)^4 := pow_pos (sub_pos.mpr hr.1) _
  exact sub_pos.mp ((div_pos_iff_of_pos_right hn).mp hv)

end Jacobi

open Set MeasureTheory Jacobi

/-- The analytic inputs to the final sign step in Theorem 15.18, including (15.3).
The identification of these data with the Jacobi columns of two flights is an input. -/
def JacobiCriterion (d3 : ℝ) : Prop :=
  ∃ (f : ℝ → ℝ) (t tE : ℝ),
    0 < tE ∧
    -(4 * Real.exp t * d3) / tE^2 =
      central f + 3/4 * (∫ r in (0 : ℝ)..1, remainder f r) ∧
    IntervalIntegrable (remainder f) volume 0 1 ∧
    0 ≤ central f ∧
    (∀ r ∈ Icc (0 : ℝ) 1, f r ≤ quadratic f r) ∧
    (∃ b ∈ Ioc (1/2 : ℝ) 1, ∀ r ∈ Ioo (1/2 : ℝ) b, f r < quadratic f r)

/-- The strict sign of the third derivative in Theorem 15.18 given the Jacobi data. -/
theorem jacobi_sign {d3 : ℝ} (h : JacobiCriterion d3) : d3 < 0 := by
  obtain ⟨f, t, tE, hE, heq, hi, hc, hle, hs⟩ := h
  have hp : 0 < -(4 * Real.exp t * d3) / tE^2 := by
    rw [heq]
    exact add_pos_of_nonneg_of_pos hc
      (mul_pos (by norm_num) (integral_remainder_pos hi hle hs))
  by_contra! hn
  have hnon : -(4 * Real.exp t * d3) / tE^2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)
  exact hp.not_ge hnon

end FourCycles
