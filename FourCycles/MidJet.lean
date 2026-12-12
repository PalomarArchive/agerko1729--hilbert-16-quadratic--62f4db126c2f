module

public import FourCycles.MidNormal
public import FourCycles.CubicOrders

@[expose] public section

/-! # The transformed curvature test and its closure under positive sums -/

open Set Filter
open scoped Topology
noncomputable section
namespace FourCycles.Saddle.Middle

variable {f g : ℝ → ℝ} {x a b L : ℝ}

theorem second_eq (h : ∀ᶠ t in 𝓝 x, HasDerivAt f (g t) t)
    (hd : HasDerivAt g b x) : iteratedDeriv 2 f x=b := by
  have he : deriv f =ᶠ[𝓝 x] g := h.mono fun _ h => h.deriv
  rw [iteratedDeriv_succ (n := 1),iteratedDeriv_one,he.deriv_eq,hd.deriv]

def bend (L : ℝ) (f : ℝ → ℝ) (x : ℝ) := iteratedDeriv 2 f x+L*deriv f x

/-- The value, derivative, and curvature required of a left profile summand. -/
structure Strong (L : ℝ) (f : ℝ → ℝ) (x : ℝ) : Prop where
  smooth : ContDiffAt ℝ 2 f x
  pos : 0 < f x
  rise : 0 < deriv f x
  power : 5*(deriv f x)^2 < 3*f x*bend L f x

namespace Strong

theorem curve (h : Strong L f x) : 0 < bend L f x :=
  pos_of_mul_pos_right (lt_of_le_of_lt (by positivity) h.power) (by have := h.pos;positivity)

theorem congr (h : Strong L f x) (he : g =ᶠ[𝓝 x] f) : Strong L g x := by
  refine ⟨h.smooth.congr_of_eventuallyEq he,?_,?_,?_⟩
  · rw [he.eq_of_nhds];exact h.pos
  · rw [he.deriv_eq];exact h.rise
  rw [bend,he.iteratedDeriv_eq 2,he.deriv_eq,he.eq_of_nhds]
  exact h.power

theorem weighted (h : Strong L f x) (ha : 0 < a) : Strong L (fun t => a*f t) x := by
  have hd := ((h.smooth.differentiableAt (by norm_num)).hasDerivAt.const_mul a).deriv
  refine ⟨contDiffAt_const.mul h.smooth,mul_pos ha h.pos,hd.symm ▸ mul_pos ha h.rise,?_⟩
  rw [bend,hd,iteratedDeriv_const_mul a h.smooth]
  have hh := mul_lt_mul_of_pos_left h.power (sq_pos_of_pos ha)
  unfold bend at hh
  linarith only [hh]

theorem add (u : Strong L f x) (v : Strong L g x) : Strong L (fun y => f y+g y) x := by
  have hd := ((u.smooth.differentiableAt (by norm_num)).hasDerivAt.fun_add
    (v.smooth.differentiableAt (by norm_num)).hasDerivAt).deriv
  refine ⟨u.smooth.add v.smooth,add_pos u.pos v.pos,hd.symm ▸ add_pos u.rise v.rise,?_⟩
  have he : bend L (fun y => f y+g y) x=bend L f x+bend L g x := by
    unfold bend
    rw [hd,show (fun t => f t + g t)=f+g from rfl,iteratedDeriv_add u.smooth v.smooth]
    ring
  rw [hd,he]
  have hsum := add_pos u.pos v.pos
  apply (mul_lt_mul_iff_right₀ (mul_pos u.pos v.pos)).mp
  linarith only [mul_lt_mul_of_pos_left u.power (mul_pos v.pos hsum),
    mul_lt_mul_of_pos_left v.power (mul_pos u.pos hsum),sq_nonneg (deriv f x*g x-deriv g x*f x)]

theorem comp {J : ℝ} (h : Strong J f (g x)) (hs : ContDiffAt ℝ 2 g x)
    (hp : 0 < deriv g x) (he : bend L g x=J*(deriv g x)^2) :
    Strong L (f ∘ g) x := by
  have hd := ((h.smooth.differentiableAt (by norm_num)).hasDerivAt.comp x
    (hs.differentiableAt (by norm_num)).hasDerivAt).deriv
  refine ⟨h.smooth.comp x hs,h.pos,hd.symm ▸ mul_pos h.rise hp,?_⟩
  have hh : bend L (f ∘ g) x=bend J f (g x)*(deriv g x)^2 := by
    unfold bend at *
    rw [hd,iteratedDeriv_comp_two h.smooth hs]
    linear_combination deriv f (g x)*he
  rw [hd,hh,Function.comp_apply]
  linarith only [mul_lt_mul_of_pos_right h.power (sq_pos_of_pos hp)]

end Strong
end FourCycles.Saddle.Middle
