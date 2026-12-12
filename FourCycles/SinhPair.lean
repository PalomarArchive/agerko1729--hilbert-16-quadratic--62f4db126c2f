module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two hyperbolic inequalities for §10.5

Put t = mx. Compare each expression with its value at x = t/2
while keeping t fixed. This gives the strict estimates for m < 2
directly from monotonicity of the two logarithmic derivatives.
-/

namespace FourCycles.SinhPair
open Real Set
noncomputable section

def H (x : ℝ) := cosh x / sinh x
def G (x : ℝ) := x*H x
def L (x : ℝ) := H x - 1/x
def U (x : ℝ) := sinh x / x

theorem Hd {x : ℝ} (hx : 0 < x) : HasDerivAt H (-1/sinh x^2) x := by
  have hs := sinh_pos_iff.mpr hx
  convert! (hasDerivAt_cosh x).div (hasDerivAt_sinh x) hs.ne' using 1
  congr 1
  linarith only [cosh_sq_sub_sinh_sq x]

theorem G_pos {x : ℝ} (hx : 0 < x) : ∃ d, 0 < d ∧ HasDerivAt G d x := by
  have hs := sinh_pos_iff.mpr hx
  have ht := self_lt_sinh_iff.mpr hx
  have hu : x < cosh x * sinh x := ht.trans_le (le_mul_of_one_le_left hs.le (one_le_cosh x))
  refine ⟨(cosh x * sinh x-x)/sinh x^2,by positivity,?_⟩
  convert! (hasDerivAt_id x).mul (Hd hx) using 1
  simp only [id_eq,H]
  field_simp; ring

theorem L_pos {x : ℝ} (hx : 0 < x) : ∃ d, 0 < d ∧ HasDerivAt L d x := by
  have hs := sinh_pos_iff.mpr hx
  have ht := self_lt_sinh_iff.mpr hx
  have hu : x^2 < sinh x ^ 2 := by nlinarith
  refine ⟨1/x^2-1/sinh x^2,sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity) hu),?_⟩
  convert! (Hd hx).sub ((hasDerivAt_const x 1).div (hasDerivAt_id x) hx.ne') using 1
  simp only [id_eq]
  ring

theorem rises {f : ℝ → ℝ} (h : ∀ x, 0 < x → ∃ d, 0 < d ∧ HasDerivAt f d x) :
    StrictMonoOn f (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · intro x hx
    obtain ⟨d,_,hd⟩ := h x hx
    exact hd.continuousAt.continuousWithinAt
  rw [interior_Ioi]
  intro x hx
  obtain ⟨d,he,hd⟩ := h x hx
  rwa [hd.deriv]

theorem G_mono : StrictMonoOn G (Ioi 0) := rises (fun _ h => G_pos h)
theorem L_mono : StrictMonoOn L (Ioi 0) := rises (fun _ h => L_pos h)

theorem U_pos {x : ℝ} (hx : 0 < x) : 0 < U x := div_pos (sinh_pos_iff.mpr hx) hx

theorem Ud {x : ℝ} (hx : 0 < x) : HasDerivAt U (U x * L x) x := by
  have hs := sinh_pos_iff.mpr hx
  convert! (hasDerivAt_sinh x).div (hasDerivAt_id x) hx.ne' using 1
  simp only [id_eq,U,L,H]
  field_simp

theorem double_G {t : ℝ} (ht : 0 < t) : G (2*t)-G t = t*sinh t/cosh t := by
  have hs := sinh_pos_iff.mpr ht
  have hc := cosh_pos t
  unfold G H
  rw [Real.cosh_two_mul, Real.sinh_two_mul]
  field_simp; ring

theorem growth_eq {t : ℝ} (ht : 0 < t) :
    G (2*t)-G t = (2+2/cosh t)*(G t-G (t/2)) := by
  have hh := double_G (show 0 < t/2 by linarith)
  rw [show 2*(t/2)=t by ring] at hh
  rw [double_G ht,hh]
  have he := Real.cosh_two_mul (t/2)
  have hf := Real.sinh_two_mul (t/2)
  rw [show 2*(t/2)=t by ring] at he hf
  have hc := cosh_pos t
  have hc' := cosh_pos (t/2)
  have hsum : cosh t + 1 = 2*cosh (t/2)^2 := by linarith only [he,cosh_sq_sub_sinh_sq (t/2)]
  field_simp
  rw [hf,hsum]
  ring

theorem growth {t x : ℝ} (ht : 0 < t) (hx : t/2 < x) :
    (3+2/cosh t)*(G t-G x) < G (t+2*x)-G x := by
  have ha : 0 < x := by linarith
  have hg := G_mono (show 0<t/2 by linarith) ha hx
  have hi := G_mono (show 0<2*t by linarith) (show 0<t+2*x by linarith) (by linarith)
  have hp := mul_lt_mul_of_pos_left hg (show 0 < 2+2/cosh t by have := cosh_pos t; positivity)
  linarith only [hp,hi,growth_eq ht]

def N (t x : ℝ) := U (t+2*x) / U x^2

theorem N_mono {t : ℝ} (ht : 0 < t) : StrictMonoOn (N t) (Ioi 0) := by
  apply rises
  intro x hx
  have hs : 0 < t+2*x := by linarith
  have hv := U_pos hx
  have hu := U_pos hs
  have hd := L_mono hx hs (show x < t+2*x by linarith)
  have hN : 0 < N t x := div_pos hu (sq_pos_of_pos hv)
  refine ⟨2*N t x*(L (t+2*x)-L x),by positivity,?_⟩
  have hg := ((hasDerivAt_id x).const_mul 2).const_add t
  convert! ((Ud hs).comp x hg).div ((Ud hx).pow 2) (pow_ne_zero 2 hv.ne') using 1
  simp only [N,Function.comp_apply,id_eq,Pi.pow_apply,Nat.cast_ofNat]
  field_simp; ring

theorem double_U {t : ℝ} (ht : 0 < t) : U (2*t) = U t*cosh t := by
  unfold U; rw [Real.sinh_two_mul]; field_simp

theorem product {t x : ℝ} (ht : 0 < t) (hx : t/2 < x) :
    cosh t * (1+cosh t) < 2*U t * N t x := by
  have hr := N_mono ht (show 0<t/2 by linarith) (show 0<x by linarith) hx
  have hs := mul_lt_mul_of_pos_left hr (show 0 < 2*U t by have := U_pos ht; positivity)
  apply lt_of_eq_of_lt _ hs
  have hh := double_U (show 0<t/2 by linarith)
  have he := Real.cosh_two_mul (t/2)
  rw [show 2*(t/2)=t by ring] at hh he
  have hsum : 1 + cosh t = 2*cosh (t/2)^2 := by linarith only [he,cosh_sq_sub_sinh_sq (t/2)]
  have hu := U_pos (show 0<t/2 by linarith)
  rw [N,show t+2*(t/2)=2*t by ring,double_U ht,hh,hsum]
  field_simp

end
end FourCycles.SinhPair
