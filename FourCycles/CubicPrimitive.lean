module

public import FourCycles.CubicModelForce

@[expose] public section

/-!
# Analyticity of the velocity quadratures

Dilation to the unit interval reduces the two primitives to averages
of an inverse in the Banach algebra of continuous functions. The
coefficients as well as the endpoint of integration may vary.
-/

noncomputable section

namespace FourCycles.Cubic.ModelFlight

open Set Filter
open scoped Topology ContDiff

namespace Primitive

private abbrev K := Icc (0 : ℝ) 1
private abbrev A := C(K, ℝ)

private def clip (x : ℝ) : K :=
  ⟨max 0 (min 1 x), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem continuous_clip : Continuous clip :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

private def mean : A →ₗ[ℝ] ℝ where
  toFun f := ∫ x in (0 : ℝ)..1, f (clip x)
  map_add' f g := intervalIntegral.integral_add
    ((f.continuous.comp continuous_clip).intervalIntegrable 0 1)
    ((g.continuous.comp continuous_clip).intervalIntegrable 0 1)
  map_smul' r f := intervalIntegral.integral_const_mul r (fun x => f (clip x))

private def avg : A →L[ℝ] ℝ := mean.mkContinuous 1 (by
  intro f
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (f := fun x => f (clip x)) (fun x _ => f.norm_coe_le_norm _)
  simpa [mean] using h)

private def unitOf (f : A) (hf : ∀ x, f x ≠ 0) : Aˣ where
  val := f
  inv := ⟨fun x => (f x)⁻¹, f.continuous.inv₀ hf⟩
  val_inv := by ext x; exact mul_inv_cancel₀ (hf x)
  inv_val := by ext x; exact inv_mul_cancel₀ (hf x)

private theorem inverse_apply {f : A} (hf : ∀ x, f x ≠ 0) (x : K) :
    Ring.inverse f x = (f x)⁻¹ := by
  have he := Ring.inverse_unit (unitOf f hf)
  exact congrArg (fun g : A => g x) he

private def X : A := ⟨Subtype.val, continuous_subtype_val⟩

abbrev Param := ℝ × ℝ × ℝ × ℝ

def poly (p : Param) (x : ℝ) := p.1 + p.2.1 * x + p.2.2.1 * x ^ 2 + p.2.2.2 * x ^ 3
def integral (n : ℕ) (p : Param × ℝ) := ∫ x in (0 : ℝ)..p.2, x ^ n / poly p.1 x

private def den (p : Param × ℝ) : A :=
  p.1.1 • (1 : A) + p.1.2.1 • (p.2 • X) + p.1.2.2.1 • (p.2 • X) ^ 2 + p.1.2.2.2 • (p.2 • X) ^ 3

private theorem den_eval (p : Param × ℝ) (x : K) : den p x = poly p.1 (p.2 * x) := by
  simp [den, poly, X]

private def result (n : ℕ) (p : Param × ℝ) :=
  p.2 * avg ((p.2 • X) ^ n * Ring.inverse (den p))

variable {p : Param × ℝ}

private theorem result_eq (n : ℕ) (h : ∀ x ∈ Icc (0 : ℝ) 1, 0 < poly p.1 (p.2 * x)) :
    result n p = integral n p := by
  have hn : ∀ u, den p u ≠ 0 := fun u => by rw [den_eval]; exact (h _ u.property).ne'
  have he : avg ((p.2 • X) ^ n * Ring.inverse (den p)) =
      ∫ x in (0 : ℝ)..1, (p.2 * x) ^ n / poly p.1 (p.2 * x) := by
    change (∫ x in (0 : ℝ)..1, ((p.2 • X) ^ n * Ring.inverse (den p)) (clip x)) = _
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    have hh : (clip x : ℝ) = x := by simp [clip, min_eq_right hx.2, max_eq_right hx.1]
    simp [inverse_apply hn, den_eval, hh, X, div_eq_mul_inv]
  rw [result, he, integral]
  simpa only [smul_eq_mul, mul_zero, mul_one] using
    intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) (fun x => x ^ n / poly p.1 x) p.2

theorem analytic (n : ℕ) (hf : ∀ x ∈ uIcc 0 p.2, 0 < poly p.1 x) :
    ContDiffAt ℝ ω (integral n) p := by
  have hp : ∀ x ∈ Icc (0 : ℝ) 1, 0 < poly p.1 (p.2 * x) := by
    intro x hx
    apply hf
    rcases le_total 0 p.2 with h | h
    · rw [uIcc_of_le h]
      exact ⟨mul_nonneg h hx.1, mul_le_of_le_one_right h hx.2⟩
    · rw [uIcc_of_ge h]
      exact ⟨by simpa using mul_le_mul_of_nonpos_left hx.2 h, mul_nonpos_of_nonpos_of_nonneg h hx.1⟩
  have hn : ∀ u, den p u ≠ 0 := fun u => by rw [den_eval]; exact (hp _ u.property).ne'
  have hi : ContDiffAt ℝ ω Ring.inverse (den p) :=
    contDiffAt_ringInverse (𝕜 := ℝ) (R := A) (x := unitOf _ hn)
  have hd : ContDiffAt ℝ ω den p := by unfold den; fun_prop
  have hx : ContDiffAt ℝ ω (fun w : Param × ℝ => (w.2 • X) ^ n) p := by fun_prop
  have hr : ContDiffAt ℝ ω (result n) p :=
    contDiffAt_snd.mul (avg.contDiff.contDiffAt.comp p (hx.mul (hi.comp p hd)))
  have he : ∀ᶠ y in 𝓝 p, ∀ x ∈ Icc (0 : ℝ) 1, 0 < poly y.1 (y.2 * x) := by
    have hc : Continuous (fun w : (Param × ℝ) × ℝ => poly w.1.1 (w.1.2 * w.2)) := by
      unfold poly; fun_prop
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro x hx
    exact continuousAt_const.eventually_lt hc.continuousAt (hp x hx)
  exact hr.congr_of_eventuallyEq (he.mono (fun _ hy => (result_eq n hy).symm))

end Primitive

namespace Polynomial

def param (q : Polynomial) : Primitive.Param := (q.A ^ 2, 3 * q.A * q.s, q.c, q.d)
def paramA (q : Polynomial) : Primitive.Param := (q.A, q.c, 3 * q.s * q.d, q.d ^ 2)

variable {q : Polynomial} {u r : ℝ}

theorem ρ_analytic (hu : ∀ v ∈ uIcc 0 u, 0 < q.f v) : ContDiffAt ℝ ω q.ρ u := by
  have he : q.ρ = fun x => Primitive.integral 1 (q.param, x) := by
    funext x; simp only [Primitive.integral, pow_one]; rfl
  rw [he]
  exact (Primitive.analytic (p := (q.param, u)) 1 hu).comp u (contDiffAt_const.prodMk contDiffAt_id)

theorem phase_analytic (hu : ∀ v ∈ uIcc 0 r, 0 < q.a v) : ContDiffAt ℝ ω q.phase r := by
  have he : q.phase = fun x => Primitive.integral 0 (q.paramA, x) := by
    funext x; simp only [Primitive.integral, pow_zero]; rfl
  rw [he]
  exact (Primitive.analytic (p := (q.paramA, r)) 0 hu).comp r (contDiffAt_const.prodMk contDiffAt_id)

end Polynomial
end FourCycles.Cubic.ModelFlight
