module

public import FourCycles.CubicIntegrals

@[expose] public section

/-!
# The velocity substitution in §4.2

On the normalized signed velocity interval we use
`v = x / (d (1-z x))`. The part `x > 0` corresponds to the positive
tail in (4.13), and `x < 0` to the negative tail. The orientation of
both integrals in (4.17) is from the negative endpoint to the positive
one. The signed parameter b and signed moment N change together.
-/

noncomputable section

namespace FourCycles.Cubic.Closure

open Set MeasureTheory

/-- Reciprocal coordinates for the section polynomial. -/
structure Coordinates (z : ℝ) where
  w : Weights
  z_pos : 0 < z
  z_lt_one : z < 1
  a₀ : ℝ
  d : ℝ
  b : ℝ
  a₀_pos : 0 < a₀
  d_pos : 0 < d
  normalized : d ^ 2 * (1 - z ^ 2) ^ 2 = 4 * z
  mirror : b ^ 2 = w.b ^ 2

namespace Coordinates

variable {z : ℝ} (c : Coordinates z)

def p := 1 / (c.d * (1 - z))
def n := 1 / (c.d * (1 + z))
def v (x : ℝ) := x / (c.d * (1 - z * x))
def jac (x : ℝ) := 1 / (c.d * (1 - z * x) ^ 2)
def poly (x : ℝ) := c.w.s x - c.b * x * c.w.δ x
def f (u : ℝ) := c.a₀ * ((1 + z * c.d * u) ^ 3 - c.b * c.d * u * (1 + z * c.d * u) ^ 2 +
  (c.w.a - 1) * (c.d * u) ^ 2 * (1 + z * c.d * u) + c.b * (1 + c.w.r) * (c.d * u) ^ 3)
def L (u : ℝ) := (u - c.p) * (u + c.n)
def N := c.b / c.w.b * c.w.N

def Positive : Prop := ∀ u ∈ Icc (-c.n) c.p, 0 < c.f u
def Closed : Prop := (∫ u in (-c.n)..c.p, u / c.f u) = 0

theorem p_pos : 0 < c.p := one_div_pos.mpr (mul_pos c.d_pos (sub_pos.mpr c.z_lt_one))
theorem n_pos : 0 < c.n := one_div_pos.mpr (mul_pos c.d_pos (add_pos zero_lt_one c.z_pos))

theorem b_ne : c.b ≠ 0 := by
  have h := c.mirror
  intro he
  rw [he, zero_pow (by decide)] at h
  exact (pow_pos c.w.b_pos 2).ne h

theorem normalized_energy : c.p ^ 2 - c.n ^ 2 = 1 ∧ c.n ^ 2 / 2 = (1 - z) ^ 2 / (8 * z) := by
  have h := c.normalized
  have hd := c.d_pos
  have hz := c.z_pos
  have ho := sub_pos.mpr c.z_lt_one
  unfold p n
  constructor <;> field_simp <;> linarith only [h]

private theorem div_pos (c : Coordinates z) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : 0 < 1 - z * x := by
  linarith only [mul_le_mul_of_nonneg_left hx.2 c.z_pos.le, c.z_lt_one]

theorem v_deriv {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : HasDerivAt c.v (c.jac x) x := by
  have hh := c.div_pos hx
  have h' : 0 < 1 - x * z := by rwa [mul_comm]
  have hd := c.d_pos
  have h := hasDerivAt_id' x
  apply (h.fun_div (((h.const_mul z).const_sub 1).const_mul c.d)
    (mul_pos hd hh).ne').congr_deriv
  unfold jac
  field_simp
  ring

theorem v_ends : c.v (-1) = -c.n ∧ c.v 1 = c.p := by
  unfold v n p
  simp [neg_div]

theorem v_mem {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : c.v x ∈ Icc (-c.n) c.p := by
  have h : MonotoneOn c.v (Icc (-1 : ℝ) 1) := by
    intro s hs t ht hlt
    apply (div_le_div_iff₀ (mul_pos c.d_pos (c.div_pos hs))
      (mul_pos c.d_pos (c.div_pos ht))).mpr
    linarith only [mul_le_mul_of_nonneg_right hlt c.d_pos.le]
  rw [← c.v_ends.1, ← c.v_ends.2]
  exact ⟨h (by norm_num) hx hx.1, h hx (by norm_num) hx.2⟩

theorem f_eval {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    c.f (c.v x) = c.a₀ * c.poly x / (1 - z * x) ^ 3 := by
  have hh := c.div_pos hx
  have h' : 0 < 1 - x * z := by rwa [mul_comm]
  have hd := c.d_pos
  unfold f v poly Weights.s Weights.δ Weights.h
  field_simp
  ring

theorem L_eval {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    c.L (c.v x) = -c.p * c.n * Weights.h x / (1 - z * x) ^ 2 := by
  have hh := c.div_pos hx
  have h' : 0 < 1 - x * z := by rwa [mul_comm]
  have hd := c.d_pos
  have hz := c.z_pos
  have ho := sub_pos.mpr c.z_lt_one
  unfold L v p n Weights.h
  field_simp
  ring

theorem pair (x : ℝ) :
    c.poly x * c.poly (-x) = c.w.q x ∧
    c.poly (-x) - c.poly x = 2 * c.b * x * c.w.δ x ∧
    c.poly (-x) ^ 2 + c.poly x ^ 2 = 2 * c.w.u x ∧
    c.poly (-x) ^ 2 - c.poly x ^ 2 = 4 * c.b * x * c.w.s x * c.w.δ x := by
  unfold poly Weights.u Weights.q Weights.s Weights.δ Weights.h
  rw [← c.mirror]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem poly_pos (hf : c.Positive) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : 0 < c.poly x := by
  have h := hf _ (c.v_mem hx)
  rw [c.f_eval hx, div_pos_iff_of_pos_right (pow_pos (c.div_pos hx) _),
    mul_pos_iff_of_pos_left c.a₀_pos] at h
  exact h

theorem admissible (hf : c.Positive) : c.w.Admissible := by
  intro x hx
  rw [← (c.pair x).1]
  exact mul_pos (c.poly_pos hf ⟨by linarith only [hx.1], hx.2⟩)
    (c.poly_pos hf ⟨by linarith only [hx.2], by linarith only [hx.1]⟩)

theorem positive (h : c.w.Admissible) : c.Positive := by
  have hs (x : ℝ) (hx : x ∈ Icc 0 1) : 0 < c.w.s x := by
    unfold Weights.s Weights.h
    rcases hx.1.eq_or_lt with rfl | hx₀
    · norm_num
    · have := mul_pos c.w.a_pos (pow_pos hx₀ 2)
      nlinarith only [this, hx₀, hx.2]
  have hp (x : ℝ) (hx : x ∈ Icc 0 1) : 0 < c.poly x ∧ 0 < c.poly (-x) := by
    have hsum : c.poly x + c.poly (-x) = 2 * c.w.s x := by
      unfold poly Weights.s Weights.δ Weights.h
      ring
    have he := h x hx
    rw [← (c.pair x).1, mul_pos_iff] at he
    exact he.resolve_right (fun hn => by linarith only [hn.1, hn.2, hsum, hs x hx])
  have hv : ContinuousOn c.v (Icc (-1 : ℝ) 1) :=
    fun _ hx => (c.v_deriv hx).continuousAt.continuousWithinAt
  intro u hu
  rw [← c.v_ends.1, ← c.v_ends.2] at hu
  obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc (by norm_num) hv hu
  have hp' : 0 < c.poly x := by
    rcases le_total 0 x with h₁ | h₁
    · exact (hp x ⟨h₁, hx.2⟩).1
    · simpa using (hp (-x) ⟨neg_nonneg.mpr h₁, by linarith only [hx.1]⟩).2
  rw [c.f_eval hx]
  exact _root_.div_pos (mul_pos c.a₀_pos hp') (pow_pos (c.div_pos hx) 3)

theorem continuous_f : Continuous c.f := by unfold f; fun_prop
theorem continuous_L : Continuous c.L := by unfold L; fun_prop

private theorem unit_plus {x : ℝ} (hx : x ∈ Icc 0 1) : x ∈ Icc (-1 : ℝ) 1 :=
  ⟨by linarith only [hx.1], hx.2⟩

private theorem unit_minus {x : ℝ} (hx : x ∈ Icc 0 1) : -x ∈ Icc (-1 : ℝ) 1 :=
  ⟨by linarith only [hx.2], by linarith only [hx.1]⟩

/-- Continuous functions can be integrated in the two coordinates
simultaneously. The Jacobian is positive on both parts. -/
theorem pair_integral {F g : ℝ → ℝ} (hF : ContinuousOn F (Icc (-c.n) c.p))
    (he : ∀ x ∈ Icc 0 1, F (c.v x) * c.jac x + F (c.v (-x)) * c.jac (-x) = g x) :
    (∫ u in (-c.n)..c.p, F u) = ∫ x in (0 : ℝ)..1, g x := by
  let G := fun x => F (c.v x) * c.jac x
  have hv : ContinuousOn c.v (Icc (-1 : ℝ) 1) :=
    fun _ hx => (c.v_deriv hx).continuousAt.continuousWithinAt
  have hj : ContinuousOn c.jac (Icc (-1 : ℝ) 1) :=
    continuousOn_const.div
      (continuousOn_const.mul ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).pow 2))
      (fun _ hx => (mul_pos c.d_pos (pow_pos (c.div_pos hx) 2)).ne')
  have hG : ContinuousOn G (Icc (-1 : ℝ) 1) :=
    (hF.comp hv (fun _ hx => c.v_mem hx)).mul hj
  have h₁ : IntervalIntegrable G volume (-1) 0 :=
    (hG.mono (Icc_subset_Icc_right zero_le_one)).intervalIntegrable_of_Icc (by norm_num)
  have h₂ : IntervalIntegrable G volume 0 1 :=
    (hG.mono (fun _ hx => unit_plus hx)).intervalIntegrable_of_Icc zero_le_one
  have h₃ : IntervalIntegrable (fun x => G (-x)) volume 0 1 :=
    (hG.comp continuous_neg.continuousOn (fun _ hx => unit_minus hx)).intervalIntegrable_of_Icc zero_le_one
  have hsub : (∫ x in (-1 : ℝ)..1, G x) = ∫ u in c.v (-1)..c.v 1, F u := by
    apply intervalIntegral.integral_comp_mul_deriv'
    · rw [uIcc_of_le (show (-1 : ℝ) ≤ 1 by norm_num)]
      exact fun _ hx => c.v_deriv hx
    · rw [uIcc_of_le (show (-1 : ℝ) ≤ 1 by norm_num)]
      exact hj
    · rw [uIcc_of_le (show (-1 : ℝ) ≤ 1 by norm_num)]
      exact hF.mono (image_subset_iff.mpr (fun _ hx => c.v_mem hx))
  have hneg : (∫ x in (0 : ℝ)..1, G (-x)) = ∫ x in (-1 : ℝ)..0, G x := by
    rw [intervalIntegral.integral_comp_neg, neg_zero]
  rw [← c.v_ends.1, ← c.v_ends.2, ← hsub, ← intervalIntegral.integral_add_adjacent_intervals h₁ h₂,
    ← hneg, add_comm, ← intervalIntegral.integral_add h₂ h₃]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  exact he

private theorem return_eval (hf : c.Positive) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    (c.v x) / c.f (c.v x) * c.jac x =
      x / (c.a₀ * c.d ^ 2 * c.poly x) := by
  have hh := c.div_pos hx
  have h' : 0 < 1 - x * z := by rwa [mul_comm]
  have hp := c.poly_pos hf hx
  have hd := c.d_pos
  have ha := c.a₀_pos
  have hz := c.z_pos
  rw [c.f_eval hx]
  unfold v jac
  field_simp

theorem return_integral (hf : c.Positive) :
    (∫ u in (-c.n)..c.p, u / c.f u) =
      2 * c.b / (c.a₀ * c.d ^ 2) * (∫ x in (0 : ℝ)..1, c.w.f x) := by
  rw [← intervalIntegral.integral_const_mul]
  apply c.pair_integral
  · exact continuousOn_id.div c.continuous_f.continuousOn (fun u hu => (hf u hu).ne')
  · intro x hx
    rw [c.return_eval hf (unit_plus hx), c.return_eval hf (unit_minus hx)]
    have h₁ := c.poly_pos hf (unit_plus hx)
    have h₂ := c.poly_pos hf (unit_minus hx)
    have hd := c.d_pos
    have ha := c.a₀_pos
    have hz := c.z_pos
    unfold Weights.f
    rw [← (c.pair x).1]
    field_simp
    unfold poly Weights.s Weights.δ Weights.h
    ring

private theorem square_eval (hf : c.Positive) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    c.L (c.v x) ^ 2 / c.f (c.v x) ^ 2 * c.jac x =
      (c.p * c.n) ^ 2 * Weights.h x ^ 2 / (c.a₀ ^ 2 * c.d * c.poly x ^ 2) := by
  have hh := c.div_pos hx
  have h' : 0 < 1 - x * z := by rwa [mul_comm]
  have hp := c.poly_pos hf hx
  have hd := c.d_pos
  have ha := c.a₀_pos
  have hz := c.z_pos
  rw [c.f_eval hx, c.L_eval hx]
  unfold jac
  field_simp

theorem square_integral (hf : c.Positive) :
    (∫ u in (-c.n)..c.p, c.L u ^ 2 / c.f u ^ 2) =
      2 * (c.p * c.n) ^ 2 / (c.a₀ ^ 2 * c.d) * (∫ x in (0 : ℝ)..1, c.w.i₂ x) := by
  rw [← intervalIntegral.integral_const_mul]
  apply c.pair_integral
  · exact (c.continuous_L.continuousOn.pow 2).div (c.continuous_f.continuousOn.pow 2)
      (fun u hu => pow_ne_zero 2 (hf u hu).ne')
  · intro x hx
    rw [c.square_eval hf (unit_plus hx), c.square_eval hf (unit_minus hx)]
    have h₁ := c.poly_pos hf (unit_plus hx)
    have h₂ := c.poly_pos hf (unit_minus hx)
    have hd := c.d_pos
    have ha := c.a₀_pos
    have hz := c.z_pos
    unfold Weights.i₂
    rw [← (c.pair x).1]
    field_simp
    unfold poly Weights.u Weights.s Weights.δ Weights.h
    rw [← c.mirror]
    ring

private theorem kinetic_eval (hf : c.Positive) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    (c.v x) ^ 2 * c.L (c.v x) / c.f (c.v x) ^ 2 * c.jac x =
      -c.p * c.n * x ^ 2 * Weights.h x / (c.a₀ ^ 2 * c.d ^ 3 * c.poly x ^ 2) := by
  have hh := c.div_pos hx
  have h' : 0 < 1 - x * z := by rwa [mul_comm]
  have hp := c.poly_pos hf hx
  have hd := c.d_pos
  have ha := c.a₀_pos
  have hz := c.z_pos
  rw [c.f_eval hx, c.L_eval hx]
  unfold v jac
  field_simp

theorem kinetic_integral (hf : c.Positive) :
    (∫ u in (-c.n)..c.p, u ^ 2 * c.L u / c.f u ^ 2) =
      -2 * c.p * c.n / (c.a₀ ^ 2 * c.d ^ 3) * (∫ x in (0 : ℝ)..1, c.w.i₁ x) := by
  rw [← intervalIntegral.integral_const_mul]
  apply c.pair_integral
  · exact ((continuousOn_id.pow 2).mul c.continuous_L.continuousOn).div
      (c.continuous_f.continuousOn.pow 2) (fun u hu => pow_ne_zero 2 (hf u hu).ne')
  · intro x hx
    rw [c.kinetic_eval hf (unit_plus hx), c.kinetic_eval hf (unit_minus hx)]
    have h₁ := c.poly_pos hf (unit_plus hx)
    have h₂ := c.poly_pos hf (unit_minus hx)
    have hd := c.d_pos
    have ha := c.a₀_pos
    have hz := c.z_pos
    unfold Weights.i₁
    rw [← (c.pair x).1]
    field_simp
    unfold poly Weights.u Weights.s Weights.δ Weights.h
    rw [← c.mirror]
    ring

private theorem mixed_eval (hf : c.Positive) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    (c.v x) * ((c.v x) + 1 / (z * c.d)) * c.L (c.v x) / c.f (c.v x) ^ 2 * c.jac x =
      -c.p * c.n * x * Weights.h x / (c.a₀ ^ 2 * z * c.d ^ 3 * c.poly x ^ 2) := by
  have hh := c.div_pos hx
  have h' : 0 < 1 - x * z := by rwa [mul_comm]
  have hp := c.poly_pos hf hx
  have hd := c.d_pos
  have ha := c.a₀_pos
  have hz := c.z_pos
  rw [c.f_eval hx, c.L_eval hx]
  unfold v jac
  field_simp
  ring

theorem mixed_integral (hf : c.Positive) :
    (∫ u in (-c.n)..c.p, u * (u + 1 / (z * c.d)) * c.L u / c.f u ^ 2) =
      -2 * c.p * c.n * c.b / (c.a₀ ^ 2 * z * c.d ^ 3) * (∫ x in (0 : ℝ)..1, c.w.n x) := by
  rw [← intervalIntegral.integral_const_mul]
  apply c.pair_integral
  · exact ((continuousOn_id.mul (continuousOn_id.add continuousOn_const)).mul
      c.continuous_L.continuousOn).div (c.continuous_f.continuousOn.pow 2)
      (fun u hu => pow_ne_zero 2 (hf u hu).ne')
  · intro x hx
    rw [c.mixed_eval hf (unit_plus hx), c.mixed_eval hf (unit_minus hx)]
    have h₁ := c.poly_pos hf (unit_plus hx)
    have h₂ := c.poly_pos hf (unit_minus hx)
    have hd := c.d_pos
    have ha := c.a₀_pos
    have hz := c.z_pos
    unfold Weights.n
    rw [← (c.pair x).1]
    field_simp
    unfold poly Weights.s Weights.δ Weights.h
    ring

theorem closed_iff (hf : c.Positive) : c.Closed ↔ c.w.Closed := by
  unfold Closed Weights.Closed
  rw [c.return_integral hf, mul_eq_zero, or_iff_right]
  exact div_ne_zero (mul_ne_zero two_ne_zero c.b_ne)
    (mul_ne_zero c.a₀_pos.ne' (pow_ne_zero _ c.d_pos.ne'))

theorem N_ne (hf : c.Positive) (hc : c.Closed) : c.N ≠ 0 := by
  have h := (c.w.integral_inequalities (c.admissible hf) ((c.closed_iff hf).mp hc)).1
  exact mul_ne_zero (div_ne_zero c.b_ne c.w.b_pos.ne') h.ne'

theorem N_eq : c.N = c.b * (∫ x in (0 : ℝ)..1, c.w.n x) := by
  unfold N Weights.N
  field_simp [c.w.b_pos.ne']

theorem mixed_eq (hf : c.Positive) :
    (∫ u in (-c.n)..c.p, u * (u + 1 / (z * c.d)) * c.L u / c.f u ^ 2) =
      -2 * c.p * c.n / (c.a₀ ^ 2 * z * c.d ^ 3) * c.N := by
  rw [c.mixed_integral hf, c.N_eq]
  ring

/-- The denominator is nonzero at closure. These are the two
ratios (4.17), in ordinary and reflected signs simultaneously. -/
theorem moment_ratios (hf : c.Positive) (hc : c.Closed) :
    let A := ∫ u in (-c.n)..c.p, c.L u ^ 2 / c.f u ^ 2
    let B := ∫ u in (-c.n)..c.p, u * (u + 1 / (z * c.d)) * c.L u / c.f u ^ 2
    let C := ∫ u in (-c.n)..c.p, u ^ 2 * c.L u / c.f u ^ 2
    B ≠ 0 ∧ A / (-B) = c.p * c.n * z * c.d ^ 2 * c.w.I₂ / c.N ∧
      C / B = z * c.w.I₁ / c.N := by
  dsimp only
  rw [c.mixed_eq hf, c.square_integral hf, c.kinetic_integral hf]
  have ha := c.a₀_pos
  have hp := c.p_pos
  have hn := c.n_pos
  have hd := c.d_pos
  have hz := c.z_pos
  have hN := c.N_ne hf hc
  refine ⟨?_, ?_, ?_⟩
  · exact mul_ne_zero (div_ne_zero (by positivity) (by positivity)) hN
  · unfold Weights.I₂
    field_simp
  · unfold Weights.I₁
    field_simp

end Coordinates
end FourCycles.Cubic.Closure
