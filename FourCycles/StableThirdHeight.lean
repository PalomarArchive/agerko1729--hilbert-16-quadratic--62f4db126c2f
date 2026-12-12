module

public import FourCycles.SaddleHeight
public import FourCycles.StableThirdRange

@[expose] public section

/-! # Lowering the exponent in a comparison of logarithmic rates -/

namespace FourCycles.One.Stable.Third
open Set Saddle
noncomputable section
set_option maxHeartbeats 2000000

variable {p : Params} {x y r s : ℝ}

def base (p : Params) : Params := {p with q := 1/3}
theorem range (hp : p.saddleRange) : (base p).saddleRange :=
  (base p).saddleRange_of_positive hp.1 (by norm_num [base]) (by norm_num [base])

def ratio (p : Params) (x : ℝ) := S p x / S (base p) x

theorem ratio_pos (p : Params) (hx : 0 < x) : 0 < ratio p x :=
  div_pos (S_pos p hx) (S_pos _ hx)

private theorem ratio_d (p : Params) (hx : 0 < x) :
    HasDerivAt (ratio p) (-(p.q-1/3)*ratio p x/x) x := by
  have := S_pos (base p) hx
  convert! (S_deriv p hx).div (S_deriv (base p) hx) this.ne' using 1
  unfold Sd ratio
  field_simp
  simp only [Params.k,base]
  ring

theorem ratio_anti (hq : 1/3 < p.q) : StrictAntiOn (ratio p) (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _) (fun x hx => (ratio_d p hx).continuousAt.continuousWithinAt)
  rw [interior_Ioi]
  intro x hx
  rw [(ratio_d p hx).deriv]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (ratio_pos p hx)) hx

theorem compare_height (hp : p.saddleRange) (hq : 1/3 < p.q)
    (hx : x ∈ Ioo 0 p.A) (hy : p.A < y) :
    height p x ≤ height (base p) x * ratio p x ∧ height (base p) y * ratio p y ≤ height p y := by
  let B := base p
  let g := fun z => height p z-height B z*ratio p z
  have hd (z : ℝ) (hz : 0 < z) : HasDerivAt g
      (height B z*((p.q-1/3)*ratio p z/z)) z := by
    have hs := S_pos (base p) hz
    have he : heightD B z * ratio p z = heightD p z := by
      unfold B ratio heightD
      rw [show (base p).A = p.A from rfl]
      field_simp
    convert! (height_derivative p hp hz).sub
      ((height_derivative B (range hp) hz).mul (ratio_d p hz)) using 1
    rw [he];ring
  have hh : MonotoneOn g (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi _) (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hd z (interior_subset hz)).differentiableAt.differentiableWithinAt)
    rw [interior_Ioi]
    intro z hz
    rw [(hd z hz).deriv]
    rcases eq_or_ne z B.A with rfl|hne
    · simp [height_zero]
    exact (mul_pos (height_pos B (range hp) hz hne)
      (div_pos (mul_pos (sub_pos.mpr hq) (ratio_pos p hz)) hz)).le
  have he : g p.A = 0 := by
    unfold g
    rw [height_zero,show height B p.A = 0 from height_zero B]
    simp
  have h₁ := hh hx.1 hp.1 hx.2.le
  have h₂ := hh hp.1 (hp.1.trans hy) hy.le
  rw [he] at h₁ h₂
  exact ⟨sub_nonpos.mp h₁,sub_nonneg.mp h₂⟩

theorem cube (h : x ∈ Ioo 0 y) : ∃ r ∈ Ioo (0:ℝ) 1, x=y*r^3 := by
  let r := (x/y)^(1/3:ℝ)
  have hy := h.1.trans h.2
  have h₀ := div_pos h.1 hy
  have h₁ := (div_lt_one hy).mpr h.2
  have h₃ : r^3 = x/y := by
    unfold r
    rw [←Real.rpow_mul_natCast h₀.le]
    norm_num
  exact ⟨r,⟨Real.rpow_pos_of_pos h₀ _,Real.rpow_lt_one h₀.le h₁ (by norm_num)⟩,
    by rw [h₃];field_simp⟩

theorem scale_cube (p : Params) (hy : 0 < y) (hr : 0 < r) (he : x=y*r^3) :
    S (base p) x = S (base p) y*r^2 := by
  unfold S
  rw [he,Real.mul_rpow hy.le (by positivity),←Real.rpow_natCast_mul hr.le]
  norm_num [base,Params.k,Real.rpow_two]

def T (a x : ℝ) := (2-x)/(1+x)+x/(a-x)
def X (a y : ℝ) := 3*a/(y-a)+y/(1+y)
def L (p : Params) (x : ℝ) := x^2/((p.A-x)*(1+x)*S p x)
def R (p : Params) (y : ℝ) := y^2/((y-p.A)*(1+y)*S p y)

theorem scale_rate (p : Params) (hx : 0 < x) (hy : 0 < y) :
    ratio p x * L p x = L (base p) x ∧ ratio p y * R p y = R (base p) y := by
  have h₁ := S_pos p hx
  have h₂ := S_pos p hy
  constructor
  · unfold ratio L
    rw [show (base p).A = p.A from rfl]
    field_simp
  unfold ratio R
  rw [show (base p).A = p.A from rfl]
  field_simp

theorem left_form (hp : 0 < p.A) (hr : r ∈ Ioo 0 1) (hx : x = p.A*r^3) :
    let b := bins p.A r s
    0 < b.L ∧ T p.A x = b.D/b.L ∧
    L (base p) x = (p.A/S (base p) p.A)*r^4/b.L ∧
    height (base p) x * L (base p) x = b.U/(4*b.L) := by
  have hr' := hr.1
  have hn := sub_pos.mpr (pow_lt_one₀ hr.1.le hr.2 (by decide : (3:ℕ) ≠ 0))
  let b := bins p.A r s
  have hb : 0 < b.L := mul_pos hn (by positivity)
  have hs := S_pos (base p) hp
  have hS := scale_cube p hp hr.1 hx
  have hx' : p.A - x = p.A*(1-r^3) := by rw [hx];ring
  have hL : L (base p) x = (p.A/S (base p) p.A)*r^4/b.L := by
    unfold L
    rw [show (base p).A = p.A from rfl,hS,hx',hx]
    simp only [b,bins]
    field_simp
  refine ⟨hb,?_,hL,?_⟩
  · unfold T
    rw [hx',hx]
    simp only [bins]
    field_simp
  rw [hL,height_eq _ (by norm_num [base])]
  change (F (base p) p.A-F (base p) x)*_ = b.U/(4*b.L)
  unfold F K
  rw [hS,hx,show (base p).A = p.A from rfl,show (base p).q = 1/3 from rfl,
    show (base p).k = 2/3 by norm_num [base,Params.k]]
  field_simp
  simp only [b,bins]
  ring

theorem right_form (hp : 0 < p.A) (hs : s ∈ Ioo 0 1) (hy : p.A = y*s^3) :
    let b := bins p.A r s
    0 < b.M ∧ X p.A y = b.H/b.M ∧
    R (base p) y = (p.A/S (base p) p.A)*s^2/b.M ∧
    height (base p) y * R (base p) y = b.V/(4*b.M) := by
  have hs' := hs.1
  have hn := sub_pos.mpr (pow_lt_one₀ hs.1.le hs.2 (by decide : (3:ℕ) ≠ 0))
  let b := bins p.A r s
  have hb : 0 < b.M := mul_pos hn (by positivity)
  have hy' : 0 < y := pos_of_mul_pos_left (hy ▸ hp) (by positivity)
  have hsy := S_pos (base p) hy'
  have hS := scale_cube p hy' hs.1 hy
  have hya : y-p.A = y*(1-s^3) := by rw [hy];ring
  have hR : R (base p) y = (p.A/S (base p) p.A)*s^2/b.M := by
    unfold R
    rw [show (base p).A = p.A from rfl,hS,hya]
    simp only [b,bins,hy]
    field_simp;ring
  refine ⟨hb,?_,hR,?_⟩
  · unfold X
    rw [hya]
    simp only [bins,hy]
    field_simp;ring
  rw [hR,height_eq _ (by norm_num [base])]
  change (F (base p) p.A-F (base p) y)*_ = b.V/(4*b.M)
  unfold F K
  rw [hS,show (base p).A = p.A from rfl,show (base p).q = 1/3 from rfl,
    show (base p).k = 2/3 by norm_num [base,Params.k]]
  field_simp
  simp only [b,bins,hy]
  ring

end
end FourCycles.One.Stable.Third
