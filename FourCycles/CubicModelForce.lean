module

public import FourCycles.CubicModel

@[expose] public section

/-!
# The force recovered from a comparison polynomial

The auxiliary height inverse and all propagated coefficients have
closed expressions. Their kinetic polynomial transforms by a cubic
factor under the fractional linear change of velocity.
-/

noncomputable section

namespace FourCycles.Cubic.ModelFlight.Polynomial

open Set Filter
open scoped Topology

variable (q : Polynomial)

def shape (x : ℝ) := q.s ^ 2 + 2 / 3 * q.d * x
def R (x : ℝ) := if q.d = 0 then x / (3 * q.s) else (Real.sqrt (q.shape x) - q.s) / q.d
def W (x : ℝ) := q.a (q.R x) / q.b (q.R x)
def P : Velocity.Coefficients where
  a₀ := fun x => q.a (q.R x) ^ 2
  a₁ := fun x => q.a (q.R x) * q.b (q.R x)
  a₂ := fun x => q.k (q.R x)
  a₃ := q.d

def defect := (2 * q.s ^ 3 - q.s * q.c + q.d * q.A) / 9
def velocity (r u : ℝ) := q.a r * u / q.den r u

variable {x r u : ℝ}

theorem shape_pos (hx : 0 < x) : 0 < q.shape x := by
  have hd := q.d_nonneg
  unfold shape
  rcases q.regular with h | h <;> positivity

theorem R_cont : Continuous q.R := by
  unfold R shape
  split_ifs <;> fun_prop

theorem b_R (x : ℝ) : q.b (q.R x) = 3 * Real.sqrt (q.shape x) := by
  unfold b R
  split_ifs with hd
  · simp [shape, hd, Real.sqrt_sq q.s_nonneg]
  · field_simp
    ring

theorem RX (hr : 0 ≤ r) : q.R (q.X r) = r := by
  have hs := q.s_nonneg
  have hd := q.d_nonneg
  have he : q.shape (q.X r) = (q.s + q.d * r) ^ 2 := by unfold shape X; ring
  rw [R, he, Real.sqrt_sq (by positivity)]
  split_ifs with h
  · have hp := q.regular.resolve_right (by rw [h]; exact lt_irrefl _)
    rw [X, h]
    field_simp
    ring
  · field_simp
    ring

@[simp] theorem R_zero : q.R 0 = 0 := by simpa using q.RX (r := 0) le_rfl

theorem R_range (hr : 0 ≤ r) (hx : x ∈ Icc 0 (q.X r)) :
    q.R x ∈ Icc 0 r ∧ q.X (q.R x) = x := by
  obtain ⟨y, hy, he⟩ := intermediate_value_Icc hr q.X_cont.continuousOn
    (show x ∈ Icc (q.X 0) (q.X r) by simpa using hx)
  rw [← he, q.RX hy.1]
  exact ⟨hy, rfl⟩

theorem R_inside (hr : 0 ≤ r) (hx : x ∈ Ioo 0 (q.X r)) : q.R x ∈ Ioo 0 r := by
  obtain ⟨hy, he⟩ := q.R_range hr (Ioo_subset_Icc_self hx)
  exact ⟨hy.1.lt_of_ne (by intro h; rw [← h, X_zero] at he; exact hx.1.ne he),
    hy.2.lt_of_ne (by intro h; rw [h] at he; exact hx.2.ne' he)⟩

theorem R_deriv (hx : 0 < q.shape x) : HasDerivAt q.R (1 / q.b (q.R x)) x := by
  rw [q.b_R]
  have he : HasDerivAt q.shape (2 / 3 * q.d) x := by
    exact (((hasDerivAt_id' x).const_mul (2 / 3 * q.d)).const_add (q.s ^ 2)).congr_deriv (by ring)
  unfold R
  split_ifs with hd
  · simp only [shape, hd, mul_zero, zero_mul, add_zero, Real.sqrt_sq q.s_nonneg]
    exact (hasDerivAt_id' x).div_const _
  · apply (((he.sqrt hx.ne').sub_const q.s).div_const q.d).congr_deriv
    have hh := Real.sqrt_pos.mpr hx
    field_simp

theorem b_pos_of_shape (hx : 0 < q.shape x) : 0 < q.b (q.R x) := by
  rw [q.b_R]
  positivity

theorem force_pos (hx : 0 < q.shape x) (ha : 0 < q.a (q.R x)) : 0 < q.W x :=
  div_pos ha (q.b_pos_of_shape hx)

theorem propagates (hx : 0 < q.shape x) : Velocity.Propagates q.P q.W x := by
  have hb := (q.b_pos_of_shape hx).ne'
  have hu := q.R_deriv hx
  have ha := (q.a_deriv (q.R x)).comp x hu
  have hk := (q.k_deriv (q.R x)).comp x hu
  have hB := (q.b_deriv (q.R x)).comp x hu
  constructor
  · dsimp only [W, P]; field_simp
  · apply (ha.pow 2).congr_deriv
    dsimp [P, W]
    ring
  · apply (ha.mul hB).congr_deriv
    dsimp [P, W]
    field_simp
  · apply hk.congr_deriv
    dsimp [P]
    field_simp

theorem W_deriv (hx : 0 < q.shape x) :
    HasDerivAt q.W (2 / 9 - q.defect / Real.sqrt (q.shape x) ^ 3) x := by
  have hb := (q.b_pos_of_shape hx).ne'
  have hu := q.R_deriv hx
  have ha := (q.a_deriv (q.R x)).comp x hu
  have hB := (q.b_deriv (q.R x)).comp x hu
  have he : Real.sqrt (q.shape x) = q.b (q.R x) / 3 := by rw [q.b_R]; ring
  apply (ha.div hB hb).congr_deriv
  simp only [Function.comp_apply, he]
  field_simp
  unfold defect k b a
  ring

theorem P_zero (u : ℝ) : q.P.value 0 u = q.f u := by
  simp only [Velocity.Coefficients.value, P, R_zero, a_zero, k, b, f]
  ring

theorem projective (hx : q.R x = r) (hu : q.den r u ≠ 0) :
    q.P.value x (q.velocity r u) = q.A * q.a r ^ 2 * q.f u / q.den r u ^ 3 := by
  simp only [Velocity.Coefficients.value, P, hx, velocity]
  field_simp
  unfold a k b f den
  ring

theorem velocity_deriv {v : ℝ → ℝ} (hx : 0 < q.shape x)
    (ha : 0 < q.a (q.R x)) (hv : v x ≠ 0) (hd : 0 < q.den (q.R x) (v x))
    (he : HasDerivAt v (-q.f (v x) / (v x * q.a (q.R x) * q.b (q.R x))) x) :
    HasDerivAt (fun y => q.velocity (q.R y) (v y)) (-1 - q.W x / q.velocity (q.R x) (v x)) x := by
  have hb := q.b_pos_of_shape hx
  have hR := q.R_deriv hx
  have hh := ((q.a_deriv (q.R x)).comp x hR).mul he
  have hn := (hasDerivAt_const x q.A).sub ((hR.const_mul q.d).mul he)
  apply (hh.div hn hd.ne').congr_deriv
  change
    ((q.k (q.R x) * (1 / q.b (q.R x)) * v x + q.a (q.R x) * _) * q.den (q.R x) (v x) -
      q.a (q.R x) * v x * _) / q.den (q.R x) (v x) ^ 2 = _
  simp only [W, velocity]
  field_simp
  unfold den f k b a
  ring

def factor := |q.defect| ^ (-(2 / 3 : ℝ))
def l := q.factor * (2 / 3 * q.d)
def j := q.factor * q.s ^ 2

theorem l_nonneg : 0 ≤ q.l := by
  have hd := q.d_nonneg
  unfold l factor
  positivity

theorem l_pos (h : q.defect ≠ 0) (hd : 0 < q.d) : 0 < q.l := by
  unfold l factor
  positivity

theorem shape_eq (x : ℝ) : q.l * x + q.j = q.factor * q.shape x := by
  unfold l j shape
  ring

theorem scale_pos (h : q.defect ≠ 0) (hx : 0 < q.shape x) : 0 < q.l * x + q.j := by
  rw [q.shape_eq, factor]
  positivity

theorem scale_rpow (h : q.defect ≠ 0) (hx : 0 < q.shape x) :
    (q.l * x + q.j) ^ (-(3 / 2 : ℝ)) = |q.defect| / Real.sqrt (q.shape x) ^ 3 := by
  have hh : Real.sqrt (q.shape x) ^ 3 = (q.shape x) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hx.le]
    norm_num
  rw [hh, q.shape_eq, factor, Real.mul_rpow (by positivity) hx.le,
    ← Real.rpow_mul (abs_nonneg _), Real.rpow_neg hx.le]
  norm_num [div_eq_mul_inv]

theorem ordinary_slope (h : 0 < q.defect) (hx : 0 < q.shape x) :
    HasDerivAt q.W (Velocity.modelSlope (-1) q.l q.j x) x := by
  apply (q.W_deriv hx).congr_deriv
  rw [Velocity.modelSlope, q.scale_rpow h.ne' hx, abs_of_pos h]
  ring

theorem reflected_slope (h : q.defect < 0) (hx : 0 < q.shape x) :
    HasDerivAt q.W (Velocity.modelSlope 1 q.l q.j x) x := by
  apply (q.W_deriv hx).congr_deriv
  rw [Velocity.modelSlope, q.scale_rpow h.ne hx, abs_of_neg h]
  ring

theorem curvature (h : 0 < q.defect) (hx : 0 < q.shape x) :
    iteratedDeriv 2 (Ordinary.power q.W) x = 0 := by
  have hc : Continuous q.shape := by unfold shape; fun_prop
  apply Velocity.model_curvature (q.scale_pos h.ne' hx)
  filter_upwards [hc.continuousAt.eventually_const_lt hx] with y hy
  exact (q.ordinary_slope h hy).deriv

theorem reflected_power (h : q.defect < 0) (hx : 0 < q.shape x) :
    Reflected.power (deriv q.W x) = q.l * x + q.j := by
  rw [(q.reflected_slope h hx).deriv]
  exact (Velocity.modelSlope_power (q.scale_pos h.ne hx)).2

theorem reflected_curvature (h : q.defect < 0) (hx : 0 < q.shape x) :
    iteratedDeriv 2 (Reflected.power ∘ deriv q.W) x = 0 := by
  have hc : Continuous q.shape := by unfold shape; fun_prop
  have he : Reflected.power ∘ deriv q.W =ᶠ[𝓝 x] fun y => q.l * y + q.j :=
    (hc.continuousAt.eventually_const_lt hx).mono (fun _ hy => q.reflected_power h hy)
  rw [he.iteratedDeriv_eq 2, iteratedDeriv_succ (n := 1), iteratedDeriv_one]
  have hd : deriv (fun y => q.l * y + q.j) = fun _ => q.l := by
    funext y
    simp
  rw [hd, deriv_const]

/-- For the pole branch the height singularity is exactly of order
one over the square root. -/
theorem pole (h : q.s = 0) :
    Tendsto (fun x => Real.sqrt x * q.W x) (𝓝[>] 0) (𝓝 (q.A / (3 * Real.sqrt (2 / 3 * q.d)))) := by
  have hd := q.regular.resolve_left (by rw [h]; exact lt_irrefl _)
  have hc := (q.a_cont.comp q.R_cont).continuousAt (x := 0)
  have hh := (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).div_const
    (3 * Real.sqrt (2 / 3 * q.d))
  simp only [Function.comp_apply, R_zero, a_zero] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [W, q.b_R, shape, h, zero_pow (by norm_num : 2 ≠ 0), zero_add,
    Real.sqrt_mul (by positivity : 0 ≤ 2 / 3 * q.d)]
  have hp := Real.sqrt_pos.mpr hx
  field_simp

end FourCycles.Cubic.ModelFlight.Polynomial
