module

public import FourCycles.Field
public import FourCycles.Multiplier
public import FourCycles.Response
public import FourCycles.Transfer
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-!
# Moving-section derivatives of a kinetic-energy family

The variable x can be any regular coordinate on the outgoing branch.
The energy equation is affine in the positive speed, with coefficients
independent of the launch label. Its first three variations yield the
two response equations of Lemma 3.5.
-/

open Set Filter
open scoped Topology ContDiff

namespace FourCycles.Response

noncomputable section
open Flight

/-- Partial derivative in the launch label at fixed section. -/
def D (f : Family) : Family := fun z => variation f z.1 z.2

def DX (f : Family) : Family := fun z => rate f z.1 z.2

variable {f : Family} {q : Plane}

theorem smooth_D (h : ContDiffAt ℝ ω f q) : ContDiffAt ℝ ω (D f) q :=
  (h.fderiv_right le_top).clm_apply contDiffAt_const

theorem smooth_DX (h : ContDiffAt ℝ ω f q) : ContDiffAt ℝ ω (DX f) q :=
  (h.fderiv_right le_top).clm_apply contDiffAt_const

theorem derivative_D (h : ContDiffAt ℝ ω f q) :
    HasDerivAt (fun u => f (u,q.2)) (D f q) q.1 :=
  energy_dir (h.differentiableAt (by simp))

theorem derivative_DX (h : ContDiffAt ℝ ω f q) :
    HasDerivAt (fun x => f (q.1,x)) (DX f q) q.2 :=
  time_dir (h.differentiableAt (by simp))

theorem commute (h : ContDiffAt ℝ ω f q) : DX (D f) q = D (DX f) q :=
  (derivative_DX (smooth_D h)).unique (mixed_rate (h.of_le le_top)
    ((smooth_DX h).of_le le_top) (Eventually.of_forall fun _ => rfl))

private theorem at_label {p : Plane → Prop} (h : ∀ᶠ z in 𝓝 q, p z) :
    ∀ᶠ u in 𝓝 q.1, p (u, q.2) :=
  (continuousAt_id.prodMk continuousAt_const).eventually h

/-- Positive speed magnitude. -/
def speed (f : Family) : Family := fun q => Real.sqrt (2 * f q)

theorem speed_D (h : ContDiffAt ℝ ω f q) (hp : 0 < f q) :
    HasDerivAt (fun u => speed f (u,q.2)) (D f q / speed f q) q.1 := by
  have hn : 2 * f q ≠ 0 := by positivity
  apply (((derivative_D h).const_mul 2).sqrt hn).congr_deriv
  unfold speed
  ring

/-- Kinetic family on one regular branch, near one label and section. -/
structure Law (f : Family) (a b : ℝ → ℝ) (q : Plane) : Prop where
  smooth : ContDiffAt ℝ ω f q
  pos : 0 < f q
  equation : ∀ᶠ z in 𝓝 q, DX f z = a z.2 * speed f z + b z.2

namespace Law

variable {a b : ℝ → ℝ} (h : Law f a b q)
include h

theorem near : ∀ᶠ z in 𝓝 q, Law f a b z := by
  filter_upwards [h.smooth.eventually (by simp), h.smooth.continuousAt.eventually_const_lt h.pos,
    h.equation.eventually_nhds] with z hz hp he
  exact ⟨hz, hp, he⟩

theorem positive : 0 < speed f q := Real.sqrt_pos.mpr (mul_pos zero_lt_two h.pos)

theorem square : speed f q ^ 2 = 2 * f q := Real.sq_sqrt (mul_nonneg zero_le_two h.pos.le)

theorem first : DX (D f) q = a q.2 * (D f q / speed f q) := by
  rw [commute h.smooth]
  have hd := ((speed_D h.smooth h.pos).const_mul (a q.2)).add_const (b q.2)
  exact (derivative_D (smooth_DX h.smooth)).unique (hd.congr_of_eventuallyEq (at_label h.equation))

theorem second : DX (D (D f)) q =
    a q.2 * (D (D f) q / speed f q - D f q ^ 2 / speed f q ^ 3) := by
  rw [commute (smooth_D h.smooth)]
  have hv := speed_D h.smooth h.pos
  have hn := h.positive.ne'
  have hD := smooth_D h.smooth
  have hd := ((derivative_D hD).fun_div hv hn).const_mul (a q.2)
  have he := (at_label h.near).mono fun u hu => hu.first
  rw [(derivative_D (smooth_DX hD)).unique (hd.congr_of_eventuallyEq he)]
  field_simp

theorem third : DX (D (D (D f))) q =
    a q.2 * (D (D (D f)) q / speed f q - 3 * D f q * D (D f) q / speed f q ^ 3 +
      3 * D f q ^ 3 / speed f q ^ 5) := by
  have hD := smooth_D h.smooth
  have hDD := smooth_D hD
  rw [commute hDD]
  have hv := speed_D h.smooth h.pos
  have hn := h.positive.ne'
  have h₁ := (derivative_D hDD).fun_div hv hn
  have h₂ := ((derivative_D hD).pow 2).fun_div (hv.pow 3) (pow_ne_zero _ hn)
  have hd := (h₁.sub h₂).const_mul (a q.2)
  have he := (at_label h.near).mono fun u hu => hu.second
  rw [(derivative_D (smooth_DX hDD)).unique (hd.congr_of_eventuallyEq he)]
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  ring

end Law

/-- Logarithmic derivative of the variation. -/
def A (f : Family) : Family := fun q => D (D f) q / D f q

/-- Schwarzian derivative with respect to the launch label. -/
def S (f : Family) : Family := fun q => D (D (D f)) q / D f q - 3/2 * A f q ^ 2

namespace Law

variable {a b : ℝ → ℝ} (h : Law f a b q)
include h

theorem kinetic : HasDerivAt (fun x => f (q.1,x)) (a q.2 * speed f q + b q.2) q.2 :=
  (derivative_DX h.smooth).congr_deriv h.equation.self_of_nhds

theorem label : HasDerivAt (fun x => D f (q.1,x)) (a q.2 * (D f q / speed f q)) q.2 :=
  (derivative_DX (smooth_D h.smooth)).congr_deriv h.first

theorem logarithmic (hn : D f q ≠ 0) :
    HasDerivAt (fun x => A f (q.1,x)) (-a q.2 * D f q / speed f q^3) q.2 := by
  have hd := (derivative_DX (smooth_D (smooth_D h.smooth))).congr_deriv h.second
  apply (hd.fun_div h.label hn).congr_deriv
  have hv := h.positive.ne'
  field_simp
  ring

theorem schwarzian (hn : D f q ≠ 0) :
    HasDerivAt (fun x => S f (q.1,x)) (3*a q.2 * D f q^2 / speed f q^5) q.2 := by
  have hd := (derivative_DX (smooth_D (smooth_D (smooth_D h.smooth)))).congr_deriv h.third
  apply ((hd.fun_div h.label hn).sub (((h.logarithmic hn).pow 2).const_mul (3/2))).congr_deriv
  have hv := h.positive.ne'
  simp only [A, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  ring
end Law

/-- At a fixed row these partial derivatives are the genuine derivatives
of the one-variable energy map, which need only agree locally. -/
theorem jets {M : ℝ → ℝ} (h : ContDiffAt ℝ ω f q)
    (he : (fun u => f (u,q.2)) =ᶠ[𝓝 q.1] M) :
    D f q = deriv M q.1 ∧ D (D f) q = iteratedDeriv 2 M q.1 ∧
      D (D (D f)) q = iteratedDeriv 3 M q.1 := by
  have step {g : Family} {m : ℝ → ℝ} (hg : ContDiffAt ℝ ω g q)
      (hm : (fun u => g (u,q.2)) =ᶠ[𝓝 q.1] m) :
      (fun u => D g (u,q.2)) =ᶠ[𝓝 q.1] deriv m := by
    filter_upwards [at_label (hg.eventually (by simp)), hm.eventually_nhds] with u hu he'
    change (fun x => g (x,q.2)) =ᶠ[𝓝 u] m at he'
    exact ((derivative_D hu).congr_of_eventuallyEq he'.symm).deriv.symm
  have h₁ := step h he
  have h₂ := step (smooth_D h) h₁
  have h₃ := step (smooth_D (smooth_D h)) h₂
  rw [iteratedDeriv_succ' (n := 2), iteratedDeriv_succ' (n := 1),
    iteratedDeriv_succ' (n := 1), iteratedDeriv_one, iteratedDeriv_one]
  exact ⟨h₁.eq_of_nhds, h₂.eq_of_nhds, h₃.eq_of_nhds⟩

end
end FourCycles.Response
