module

public import FourCycles.EnergyJets

@[expose] public section

/-!
# Derivation of both response laws

The remaining time is the logarithm of the ratio of the outgoing and
incoming energy variations. Normalize the difference of the two
Schwarzian derivatives with respect to the same launch label.
-/

open Set Filter
open scoped Topology ContDiff

namespace FourCycles.Response
noncomputable section
open Flight

def remaining (f g : Family) : Family := fun q => Real.log (D f q / D g q)
def scale (f g : Family) : Family := fun q =>
  Real.exp (remaining f g q / 2) * (2 * (f q - g q)) / D f q
def one (f g : Family) : Family := fun q => (A f q - A g q) * scale f g q
def two (f g : Family) : Family := fun q => (S f q - S g q) * scale f g q ^ 2
def ratio (f g : Family) : Family := fun q => z (speed f q) (speed g q)

/-- At a section the two positive kinetic energies satisfy opposite
velocity terms and the same force term. -/
structure Branches (f g : Family) (a b : ℝ → ℝ) (q : Plane) : Prop where
  left : Law f (-a) b q
  right : Law g a b q
  df : 0 < D f q
  dg : 0 < D g q
  order : g q < f q

variable {f g : Family} {a b : ℝ → ℝ} {q : Plane}

namespace Branches

variable (h : Branches f g a b q)
include h

theorem near : ∀ᶠ w in 𝓝 q, Branches f g a b w := by
  filter_upwards [h.left.near, h.right.near, (smooth_D h.left.smooth).continuousAt.eventually_const_lt h.df,
    (smooth_D h.right.smooth).continuousAt.eventually_const_lt h.dg,
    h.right.smooth.continuousAt.eventually_lt h.left.smooth.continuousAt h.order]
    with w hL hR h₁ h₂ h₃
  exact ⟨hL, hR, h₁, h₂, h₃⟩

theorem speeds : 0 < speed g q ∧ speed g q < speed f q :=
  ⟨h.right.positive, Real.sqrt_lt_sqrt (mul_nonneg zero_le_two h.right.pos.le)
    (mul_lt_mul_of_pos_left h.order zero_lt_two)⟩

theorem delta : 2 * (f q - g q) = speed f q ^ 2 - speed g q ^ 2 := by
  rw [h.left.square, h.right.square, mul_sub]

theorem exponential : Real.exp (remaining f g q) = D f q / D g q :=
  Real.exp_log (div_pos h.df h.dg)

theorem clock : HasDerivAt (fun x => remaining f g (q.1,x))
    (-a q.2 * (1 / speed f q + 1 / speed g q)) q.2 := by
  have hf := h.df.ne'
  have hg := h.dg.ne'
  have hp := h.left.positive.ne'
  have hn := h.right.positive.ne'
  apply ((h.left.label.fun_div h.right.label hg).log (div_ne_zero hf hg)).congr_deriv
  simp only [Pi.neg_apply]
  field_simp
  ring

theorem normalization : HasDerivAt (fun x => scale f g (q.1,x))
    (-a q.2 * (1 / speed f q + 1 / speed g q) * scale f g q / (2*ratio f g q)) q.2 := by
  have hf := h.df.ne'
  have hp := h.left.positive.ne'
  have hn := h.right.positive.ne'
  have hm := (sub_pos.mpr h.speeds.2).ne'
  have hplus := (add_pos h.left.positive h.right.positive).ne'
  have hd := (h.left.kinetic.sub h.right.kinetic).const_mul 2
  have he := (h.clock.div_const 2).exp
  apply ((he.mul hd).fun_div h.left.label hf).congr_deriv
  simp only [Pi.neg_apply, Pi.mul_apply, Pi.sub_apply, scale, ratio, z]
  rw [h.delta]
  field_simp
  ring

end Branches

private theorem speed_ratio {p n : ℝ} (hn : 0 < n) (hp : 0 < p) :
    1 + z p n = 2*p/(p+n) ∧ 1 - z p n = 2*n/(p+n) := by
  have hs := (add_pos hp hn).ne'
  unfold z
  constructor <;> field_simp <;> ring

private theorem half_exp (t : ℝ) : Real.exp (t/2)^2 = Real.exp t := by
  rw [pow_two, ← Real.exp_add, add_halves]

private theorem coefficientB {p n u v t : ℝ} (hp : 0 < p) (hn : 0 < n)
    (_hu : 0 < u) (hv : 0 < v) (he : Real.exp t = u/v) :
    (u/p^3 + v/n^3) * (Real.exp (t/2) * (p^2-n^2) / u) =
      (1/p+1/n) * B t (z p n) := by
  have hs := (add_pos hp hn).ne'
  have hmult : u = Real.exp (t/2)^2 * v := by rw [half_exp, he, div_mul_cancel₀ _ hv.ne']
  rw [B, (speed_ratio hn hp).1, (speed_ratio hn hp).2,
    neg_div, Real.exp_neg, hmult, z]
  field_simp
  ring

private theorem coefficientC {p n u v t : ℝ} (hp : 0 < p) (hn : 0 < n)
    (hu : 0 < u) (hv : 0 < v) (he : Real.exp t = u/v) :
    3*(u^2/p^5 + v^2/n^5) * (Real.exp (t/2) * (p^2-n^2) / u)^2 =
      (1/p+1/n) * C t (z p n) := by
  have hs := (add_pos hp hn).ne'
  rw [C, (speed_ratio hn hp).1, (speed_ratio hn hp).2, div_pow, mul_pow, half_exp,
    Real.exp_neg, he, z]
  field_simp
  ring

namespace Branches
variable (h : Branches f g a b q)
include h

/-- First response equation, before the change of independent variable. -/
theorem first : HasDerivAt (fun x => one f g (q.1,x))
    ((one f g q / (2*ratio f g q) - B (remaining f g q) (ratio f g q)) *
      (-a q.2 * (1/speed f q + 1/speed g q))) q.2 := by
  have he := coefficientB h.left.positive h.right.positive h.df h.dg h.exponential
  rw [← h.delta] at he
  change (_ + _) * scale f g q = _ * B (remaining f g q) (ratio f g q) at he
  apply (((h.left.logarithmic h.df.ne').sub (h.right.logarithmic h.dg.ne')).mul
    h.normalization).congr_deriv
  simp only [Pi.neg_apply, Pi.sub_apply, one]
  linear_combination a q.2 * he

/-- Second response equation, before the change of independent variable. -/
theorem second : HasDerivAt (fun x => two f g (q.1,x))
    ((two f g q / ratio f g q + C (remaining f g q) (ratio f g q)) *
      (-a q.2 * (1/speed f q + 1/speed g q))) q.2 := by
  have he := coefficientC h.left.positive h.right.positive h.df h.dg h.exponential
  rw [← h.delta] at he
  change 3 * (_ + _) * scale f g q ^ 2 = _ * C (remaining f g q) (ratio f g q) at he
  apply (((h.left.schwarzian h.df.ne').sub (h.right.schwarzian h.dg.ne')).mul
    (h.normalization.pow 2)).congr_deriv
  simp only [Pi.neg_apply, Pi.pow_apply, Pi.sub_apply, Nat.cast_ofNat, Nat.reduceSub,
    pow_one, two]
  linear_combination -a q.2 * he

end Branches

/-- Evaluate the common-label expressions at the energy launch. The
Schwarzians use only the terminal energy germ. -/
theorem at_launch {M τ : ℝ → ℝ} {u x : ℝ}
    (hf : ContDiffAt ℝ ω f (u,x)) (hg : ContDiffAt ℝ ω g (u,x))
    (hf' : (fun v => f (v,x)) =ᶠ[𝓝 u] id) (hg' : (fun v => g (v,x)) =ᶠ[𝓝 u] M)
    (hτ : ContDiffAt ℝ 2 τ u) (he : deriv M =ᶠ[𝓝 u] fun v => Real.exp (-τ v))
    (hn : 0 < M u) (hp : M u < u) :
    let p := Real.sqrt (2*u)
    let n := Real.sqrt (2*M u)
    remaining f g (u,x) = τ u ∧ ratio f g (u,x) = z p n ∧
    one f g (u,x) = T (Q (τ u) p n) (deriv τ u) ∧
    two f g (u,x) = G (Q (τ u) p n) (deriv τ u) (iteratedDeriv 2 τ u) := by
  let p := Real.sqrt (2*u)
  let n := Real.sqrt (2*M u)
  have h₀ : f (u,x) = u := hf'.eq_of_nhds
  have h₁ : g (u,x) = M u := hg'.eq_of_nhds
  obtain ⟨d₀, d₁, d₂⟩ := jets hf hf'
  obtain ⟨e₀, e₁, e₂⟩ := jets hg hg'
  norm_num [iteratedDeriv_id] at d₀ d₁ d₂
  obtain ⟨hm₂, hm₃⟩ := energy_derivatives hτ he
  have hM : deriv M u = Real.exp (-τ u) := he.eq_of_nhds
  have hd : deriv M u ≠ 0 := by rw [hM]; exact Real.exp_ne_zero _
  have ht : remaining f g (u,x) = τ u := by
    rw [remaining, d₀, e₀, hM, Real.exp_neg, one_div, inv_inv, Real.log_exp]
  have hΔ : p^2 - n^2 = 2*(u-M u) := by
    unfold p n
    rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
    ring
  have hu : u - M u ≠ 0 := (sub_pos.mpr hp).ne'
  have hs : scale f g (u,x) = (Q (τ u) p n)⁻¹ := by
    rw [scale, ht, h₀, h₁, d₀, Q, hΔ, neg_div, Real.exp_neg]
    field_simp
  have hA : A f (u,x) - A g (u,x) = deriv τ u := by
    rw [A, A, d₀, d₁, e₀, e₁, hm₂]
    field_simp
    ring
  have hS : S f (u,x) - S g (u,x) = iteratedDeriv 2 τ u + deriv τ u ^ 2 / 2 := by
    simp only [S, A, d₀, d₁, d₂, e₀, e₁, e₂, hm₂, hm₃]
    field_simp
    ring
  refine ⟨ht, by rw [ratio, speed, speed, h₀, h₁], ?_, ?_⟩
  · rw [one, hA, hs]; rfl
  · rw [two, hS, hs, inv_pow]; rfl

end
end FourCycles.Response
