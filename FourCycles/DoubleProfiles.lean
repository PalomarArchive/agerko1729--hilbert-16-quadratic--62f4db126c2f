module

public import FourCycles.DoubleParams
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

/-!
# Two positive damping zeros (§§6 and 7.3)

R is evaluated on the physical nullcline. F is the primitive with
F'=−φy^(−1−q). Both signs of the height coordinate give the
same force slope in height. These formulas make no sign assumption
on either L or q.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace FourCycles.DoubleParams

variable (p : DoubleParams)

def regular : Prop :=
  1 < p.K ∧ p.q ≠ 0 ∧ p.q ≠ 1 ∧ p.q ≠ -1 ∧ 1 + 2 * p.q ≠ 0

def k : ℝ := 1 - p.q
def γ : ℝ := p.q * (1 + p.q) / (1 + 2 * p.q) ^ 2
def R : ℝ → ℝ := p.chart.R
def U : ℝ := p.R 1 / (p.K - 1)
def V : ℝ := -p.R p.K / (p.K - 1)
def A (y : ℝ) : ℝ := (y - 1) * (y - p.K)
def N (y : ℝ) : ℝ := p.R y / p.A y
def S (y : ℝ) : ℝ := y ^ p.k
def F (y : ℝ) : ℝ := p.S y * (1 / p.k + (1 + p.K) / (p.q * y) - p.K / ((1 + p.q) * y ^ 2))
def D (y : ℝ) : ℝ := p.S y * p.N y
def b (r y : ℝ) : ℝ := (p.q * y + p.k * r) / (y - r) ^ 2
def B (y : ℝ) : ℝ := p.L + p.U * p.b 1 y + p.V * p.b p.K y
def slope (y : ℝ) : ℝ := p.γ - y ^ 2 / p.A y * p.B y
def Fd (y : ℝ) : ℝ := p.A y * p.S y / y ^ 3

theorem damping_eq (hp : p.regular) {y : ℝ} (hy : y ≠ 0) :
    p.chart.damping y = -p.A y / y := by
  have h := hp.2.2.2.2
  dsimp [Perko.Chart.damping, chart, A]
  field_simp
  ring

theorem R_eq {y : ℝ} (hy : y ≠ 0) :
    p.R y = p.C * y ^ 2 + p.e * y + p.j + p.chart.g - (1 + p.K) * p.chart.g / y +
      p.q * p.chart.g ^ 2 / y ^ 2 := by
  unfold R Perko.Chart.R
  simp only [Perko.Chart.field, Poly.eval]
  change p.q * _ + (-1) * _ * _ + p.C * _ + (1 + p.K) * _ + p.e * _ + p.j = _
  field_simp
  ring

theorem gamma_lt (hp : p.regular) : p.γ < 1 / 4 := by
  rw [γ, div_lt_iff₀ (sq_pos_of_ne_zero hp.2.2.2.2)]
  nlinarith

theorem N_eq (hp : p.regular) {y : ℝ} (hy : y ≠ 0) (h₁ : y ≠ 1) (h₂ : y ≠ p.K) :
    p.N y = p.C - (1 + p.q) * (1 + p.K) / ((1 + 2 * p.q) ^ 2 * y) +
      p.q * p.K / ((1 + 2 * p.q) ^ 2 * y ^ 2) - p.U / (y - 1) - p.V / (y - p.K) := by
  have hr := hp.1
  have hkr : p.K - 1 ≠ 0 := (sub_pos.mpr hr).ne'
  have ht := hp.2.2.2.2
  rw [N, A, U, V, p.R_eq hy, p.R_eq one_ne_zero, p.R_eq (by linarith : p.K ≠ 0)]
  dsimp only [chart]
  field_simp
  ring

theorem D_eq (hp : p.regular) {y : ℝ} (hy : y ≠ 0) (h₁ : y ≠ 1) (h₂ : y ≠ p.K) :
    p.D y = -p.γ * p.F y + p.S y * (p.L / p.k - p.U / (y - 1) - p.V / (y - p.K)) := by
  have hr := hp.1
  have hq := hp.2.1
  have hk : p.k ≠ 0 := sub_ne_zero.mpr hp.2.2.1.symm
  have hu : 1 + p.q ≠ 0 := by intro e; apply hp.2.2.2.1; linarith
  have hv := hp.2.2.2.2
  rw [D, p.N_eq hp hy h₁ h₂, F, γ, L]
  field_simp
  unfold k
  ring

theorem S_deriv {y : ℝ} (hy : 0 < y) : HasDerivAt p.S (p.k * p.S y / y) y := by
  convert! Real.hasDerivAt_rpow_const (p := p.k) (Or.inl hy.ne') using 1
  rw [Real.rpow_sub hy, Real.rpow_one, S]
  ring

theorem F_deriv (hp : p.regular) {y : ℝ} (hy : 0 < y) : HasDerivAt p.F (p.Fd y) y := by
  have hq := hp.2.1
  have hk : p.k ≠ 0 := sub_ne_zero.mpr hp.2.2.1.symm
  have hu : 1 + p.q ≠ 0 := by intro e; apply hp.2.2.2.1; linarith
  have h := hasDerivAt_id' y
  have h₁ := (hasDerivAt_const y (1 + p.K)).div (h.const_mul p.q) (by positivity)
  have h₂ := (hasDerivAt_const y p.K).div ((h.pow 2).const_mul (1 + p.q)) (by dsimp; positivity)
  convert! (p.S_deriv hy).mul ((h₁.const_add (1 / p.k)).sub h₂) using 1
  dsimp [Fd, A]
  field_simp
  unfold k
  ring

theorem D_deriv (hp : p.regular) {y : ℝ} (hy : 0 < y) (h₁ : y ≠ 1) (h₂ : y ≠ p.K) :
    HasDerivAt p.D (-(p.slope y * p.Fd y)) y := by
  have he : p.D =ᶠ[𝓝 y] (fun x =>
      -p.γ * p.F x + p.S x * (p.L / p.k - p.U / (x - 1) - p.V / (x - p.K))) := by
    filter_upwards [eventually_ne_nhds hy.ne', eventually_ne_nhds h₁, eventually_ne_nhds h₂]
      with x hx h1 h2
    exact p.D_eq hp hx h1 h2
  have hk : p.k ≠ 0 := sub_ne_zero.mpr hp.2.2.1.symm
  have h := hasDerivAt_id' y
  have hu := (hasDerivAt_const y p.U).div (h.sub_const 1) (sub_ne_zero.mpr h₁)
  have hv := (hasDerivAt_const y p.V).div (h.sub_const p.K) (sub_ne_zero.mpr h₂)
  have hd := ((p.F_deriv hp hy).const_mul (-p.γ)).add
    ((p.S_deriv hy).mul ((hu.const_sub (p.L / p.k)).sub hv))
  convert! hd.congr_of_eventuallyEq he using 1
  dsimp [slope, Fd, A, B, b]
  field_simp
  unfold k
  ring

end FourCycles.DoubleParams
