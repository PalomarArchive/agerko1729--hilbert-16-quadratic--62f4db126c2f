module

public import FourCycles.ResponseCompare
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-!
# Affine response from slope 1/4 up to phase π (Lemma 3.10)

The denominator L and numerator R satisfy a linear differential
system that is regular even for the repeated characteristic root.
-/

namespace FourCycles.Response.Order.Affine
open Real Set Filter
open scoped Topology
noncomputable section

def lam (k : ℝ) := 1/4+k^2
def d (k t : ℝ) := if k = 0 then t/2 else sin (k*t)/(2*k)
def c (k t : ℝ) := cos (k*t)
def L (k t : ℝ) := cosh (t/2)-c k t
def R (k t : ℝ) := sinh (t/2)-d k t
def Z (k t : ℝ) := R k t/L k t
def S (k t : ℝ) := lam k*d k t/(L k t*(1-(Z k t)^2))
def D (k t : ℝ) := 8*Z k t*d k t/(1-(Z k t)^2)

theorem lam_pos (k : ℝ) : 0 < lam k := by unfold lam; positivity
@[simp] theorem at_zero (k : ℝ) : c k 0 = 1 ∧ d k 0 = 0 ∧ L k 0 = 0 ∧ R k 0 = 0 := by
  simp [L,R,d,c]

theorem sin_eq (k t : ℝ) : sin (k*t) = 2*k*d k t := by
  unfold d; split_ifs with h
  · simp [h]
  field_simp

theorem cd (k t : ℝ) : HasDerivAt (c k) (-2*k^2*d k t) t := by
  convert! ((hasDerivAt_id t).const_mul k).cos using 1
  simp only [id_eq,sin_eq]; ring

theorem dd (k t : ℝ) : HasDerivAt (d k) (c k t/2) t := by
  by_cases h : k = 0
  · rw [h,show d 0 = (fun t => t/2) by ext; simp [d]]
    simpa [c] using (hasDerivAt_id t).div_const 2
  rw [show d k = (fun t => sin (k*t)/(2*k)) by ext; simp [d,h]]
  convert! (((hasDerivAt_id t).const_mul k).sin.div_const (2*k)) using 1
  dsimp [c]; field_simp

theorem Ld (k t : ℝ) : HasDerivAt (L k) (R k t/2+2*lam k*d k t) t := by
  convert! (((hasDerivAt_id t).div_const 2).cosh.sub (cd k t)) using 1
  dsimp [R,lam]; ring

theorem Rd (k t : ℝ) : HasDerivAt (R k) (L k t/2) t := by
  convert! (((hasDerivAt_id t).div_const 2).sinh.sub (dd k t)) using 1
  dsimp [L]; ring

theorem polar (k t : ℝ) :
    (L k t)^2-(R k t)^2+2*L k t*c k t-2*R k t*d k t = 4*lam k*(d k t)^2 := by
  have h := sin_sq_add_cos_sq (k*t)
  rw [sin_eq] at h
  unfold L R c lam
  linarith only [cosh_sq_sub_sinh_sq (t/2),h]

variable {k t : ℝ}

theorem d_pos (hk : 0 ≤ k) (ht : 0 < t) (hπ : k*t < π) : 0 < d k t := by
  unfold d; split_ifs with h
  · positivity
  have hp := lt_of_le_of_ne' hk h
  exact div_pos (sin_pos_of_pos_of_lt_pi (mul_pos hp ht) hπ) (by positivity)

theorem d_le (hk : 0 ≤ k) (ht : 0 < t) : d k t ≤ t/2 := by
  rcases hk.eq_or_lt with rfl | hk
  · simp [d]
  have hm := sin_le (mul_pos hk ht).le
  rw [sin_eq] at hm
  nlinarith

theorem L_pos (k : ℝ) (ht : 0 < t) : 0 < L k t := by
  unfold L c
  exact sub_pos.mpr ((cos_le_one _).trans_lt (one_lt_cosh.mpr (by positivity)))

theorem Zmem (hk : 0 ≤ k) (ht : 0 < t) (hπ : k*t ≤ π) : Z k t ∈ Ioo 0 1 := by
  have hL := L_pos k ht
  have hR : 0 < R k t :=
    sub_pos.mpr ((d_le hk ht).trans_lt (self_lt_sinh_iff.mpr (by positivity)))
  refine ⟨div_pos hR hL,(div_lt_one hL).mpr ?_⟩
  let f := fun s => exp (s/2)*(L k s-R k s)
  have hd (s : ℝ) : HasDerivAt f (exp (s/2)*(2*lam k*d k s)) s := by
    convert! (((hasDerivAt_id s).div_const 2).exp.mul ((Ld k s).sub (Rd k s))) using 1
    dsimp; ring
  have hm : StrictMonoOn f (Icc 0 t) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun s _ => (hd s).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro s hs
    have hh : k*s < π := by
      rcases hk.eq_or_lt with rfl | hk
      · simpa using pi_pos
      exact (mul_lt_mul_of_pos_left hs.2 hk).trans_le hπ
    have := d_pos hk hs.1 hh
    have := lam_pos k
    rw [(hd s).deriv]; positivity
  have hu := hm (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht
  rw [show f 0 = 0 by simp [f]] at hu
  exact sub_pos.mp (pos_of_mul_pos_right hu (exp_pos _).le)

theorem R_eq (k : ℝ) (ht : 0 < t) : R k t = L k t*Z k t := by
  unfold Z; rw [mul_div_cancel₀ _ (L_pos k ht).ne']

theorem Zd (k : ℝ) (ht : 0 < t) :
    HasDerivAt (Z k) ((1-(Z k t)^2)/2-2*Z k t*lam k*d k t/L k t) t := by
  have hl := L_pos k ht
  convert! (Rd k t).div (Ld k t) hl.ne' using 1
  rw [R_eq k ht]
  field_simp; ring

theorem c_eq (k : ℝ) (ht : 0 < t) :
    c k t = -(1-(Z k t)^2)*L k t/2+Z k t*d k t+2*lam k*(d k t)^2/L k t := by
  have h := polar k t
  rw [R_eq k ht] at h
  have hl := L_pos k ht
  field_simp
  linarith only [h]

theorem exp_eq (k : ℝ) (ht : 0 < t) :
    exp (t/2) = L k t*(1+Z k t)+c k t+d k t ∧
    exp (-t/2) = L k t*(1-Z k t)+c k t-d k t := by
  have h := R_eq k ht
  have h₁ : cosh (t/2) = L k t+c k t := by unfold L; ring
  have h₂ : sinh (t/2) = L k t*Z k t+d k t := by unfold R at h; linarith only [h]
  rw [cosh_eq] at h₁
  rw [sinh_eq] at h₂
  rw [neg_div]
  constructor <;> linarith only [h₁,h₂]

theorem Z_deriv (ht : 0 < t) (hz : Z k t ∈ Ioo 0 1) :
    HasDerivAt (Z k) ((1-(Z k t)^2)*(1/2-2*Z k t*S k t)) t := by
  have hn : 1-(Z k t)^2 ≠ 0 := by nlinarith [hz.1,hz.2]
  have hl := L_pos k ht
  apply (Zd k ht).congr_deriv
  unfold S
  field_simp

theorem S_deriv (ht : 0 < t) (hz : Z k t ∈ Ioo 0 1) :
    HasDerivAt (S k) (-(1+3*(Z k t)^2)*(S k t)^2+Z k t*S k t-lam k/4) t := by
  have hn : 1-(Z k t)^2 ≠ 0 := by nlinarith [hz.1,hz.2]
  have hl := L_pos k ht
  have hd := ((dd k t).const_mul (lam k)).div
    ((Ld k t).mul (((Zd k ht).pow 2).const_sub 1)) (mul_ne_zero hl.ne' hn)
  apply hd.congr_deriv
  dsimp [S]
  rw [R_eq k ht,c_eq k ht]
  field_simp
  ring

theorem D_deriv (ht : 0 < t) (hz : Z k t ∈ Ioo 0 1) :
    HasDerivAt (D k) (D k t/(2*Z k t)-B t (Z k t)) t := by
  have hn : 1-(Z k t)^2 ≠ 0 := by nlinarith [hz.1,hz.2]
  have hl := L_pos k ht
  have h₀ := hz.1
  have h₁ := sub_pos.mpr hz.2
  have hd := (((Zd k ht).const_mul 8).mul (dd k t)).div
    (((Zd k ht).pow 2).const_sub 1) hn
  apply hd.congr_deriv
  dsimp [D,B]
  rw [(exp_eq k ht).1,(exp_eq k ht).2,c_eq k ht]
  field_simp
  ring

end
end FourCycles.Response.Order.Affine
