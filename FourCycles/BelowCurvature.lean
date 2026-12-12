module

public import FourCycles.BelowSmall

@[expose] public section

/-!
# Scaled curvature comparison below both roots

For J≥0, at equal slopes the two derivatives in z have
positive sum and the middle derivative is positive. Writing
ds/dz = (z−1)R with R decreasing converts this estimate to
the scaled height inequality of §6.3.
-/

open Set
namespace FourCycles.DoubleParams.Below
noncomputable section
variable (p : DoubleParams)

def height (y : ℝ) := p.F 1-p.F y
def weight (y : ℝ) := p.S y*(p.K-y)^4/(d p*p.K^2*y^3)
def curv (y : ℝ) := -deriv p.slope y / p.Fd y
def normDeriv (y : ℝ) := deriv p.slope y / z' p y

theorem height_eq (hp : p.regular) {y : ℝ} (hy : y ∈ Ioo 0 p.K) :
    -p.Fd y = (z p y-1)*z' p y*weight p y := by
  have h₀ := hy.1
  have h := sub_pos.mpr hy.2
  have hK := zero_lt_one.trans hp.1
  have hd : 0 < d p := sub_pos.mpr hp.1
  rw [z_sub_one p hy.2.ne,z',weight,Fd,A]
  field_simp
  ring

theorem wp (hp : p.regular) {y : ℝ} (hy : y ∈ Ioo 0 p.K) : 0 < weight p y := by
  have h₀ := hy.1
  have hs := p.S_pos h₀
  have h := sub_pos.mpr hy.2
  have hK := zero_lt_one.trans hp.1
  have hd : 0 < d p := sub_pos.mpr hp.1
  unfold weight
  positivity

theorem weight_anti (hp : p.regular) (hq : 1 < p.q) : StrictAntiOn (weight p) (Ioo 0 p.K) := by
  intro x hx y hy hxy
  have h₀ := hx.1
  have h₁ := hy.1
  have hv : p.S y < p.S x := Real.rpow_lt_rpow_of_neg h₀ hxy (sub_neg.mpr hq)
  have hx' := p.S_pos h₀
  have hy' := p.S_pos h₁
  have h := sub_pos.mpr hy.2
  have hK := zero_lt_one.trans hp.1
  have hd : 0 < d p := sub_pos.mpr hp.1
  unfold weight
  gcongr

theorem height_bound (hp : p.regular) (hq : 1 < p.q) {y : ℝ} (hy : y ∈ Ioo 0 p.K) :
    (y < 1 → 2*height p y < weight p y*(z p y-1)^2) ∧
    (1 < y → weight p y*(z p y-1)^2 < 2*height p y) := by
  let f := fun t => 2*height p t-weight p y*(z p t-1)^2
  have hd (t : ℝ) (ht : t ∈ Ioo 0 p.K) : HasDerivAt f
      (2*z' p t*(z p t-1)*(weight p t-weight p y)) t := by
    have h := (((p.F_deriv hp ht.1).const_sub (p.F 1)).const_mul 2).sub
      ((((zd p ht.2).sub_const 1).pow 2).const_mul (weight p y))
    refine h.congr_deriv ?_
    rw [height_eq p hp ht]
    ring
  have h₁ : f 1 = 0 := by simp [f,height,z,d,(sub_pos.mpr hp.1).ne']
  have he (x t : ℝ) (hx : 0 < x) (ht : t < p.K) (hxt : x < t)
      (h : ∀ u ∈ Ioo x t, 0 < (z p u-1)*(weight p u-weight p y)) : f x < f t := by
    have hs : Icc x t ⊆ Ioo 0 p.K := fun _ hu => ⟨hx.trans_le hu.1,hu.2.trans_lt ht⟩
    refine Excursion.rises hxt (fun u hu => (hd u (hs hu)).continuousAt.continuousWithinAt) ?_
    intro u hu
    rw [(hd u (hs (Ioo_subset_Icc_self hu))).deriv,mul_assoc]
    have hz : 0 < z' p u := div_pos (mul_pos (sub_pos.mpr hp.1) (zero_lt_one.trans hp.1))
      (sq_pos_of_pos (sub_pos.mpr (hu.2.trans ht)))
    exact mul_pos (mul_pos zero_lt_two hz) (h u hu)
  constructor
  · intro hl
    have hu := he y 1 hy.1 hp.1 hl (fun u hu => mul_pos_of_neg_of_neg
      (sub_neg.mpr (z_low p hp.1 hu.2))
      (sub_neg.mpr (weight_anti p hp hq hy ⟨hy.1.trans hu.1,hu.2.trans hp.1⟩ hu.1)))
    exact sub_neg.mp (hu.trans_eq h₁)
  intro hl
  have hu := he 1 y zero_lt_one hy.2 hl (fun u hu => mul_pos
    (sub_pos.mpr (z_middle p ⟨hu.1,hu.2.trans hy.2⟩))
    (sub_pos.mpr (weight_anti p hp hq ⟨zero_lt_one.trans hu.1,hu.2.trans hy.2⟩ hy hu.2)))
  exact sub_pos.mp (h₁.symm.trans_lt hu)

/-- The scaled comparison of height per unit z. -/
theorem scale_weight (hp : p.regular) (hq : 1 < p.q) {e i η : ℝ} (he : e ∈ Ioo 0 1)
    (hi : i ∈ Ioo 1 p.K) (hs : η ∈ Ioc 0 1) (hh : η*height p i ≤ height p e) :
    η*((z p i-1)*weight p i) ≤ (1-z p e)*weight p e := by
  have hv : e ∈ Ioo 0 p.K := ⟨he.1,he.2.trans hp.1⟩
  have hu : i ∈ Ioo 0 p.K := ⟨zero_lt_one.trans hi.1,hi.2⟩
  have hw := wp p hp hv
  have ht := wp p hp hu
  have hx := sub_pos.mpr (z_low p hp.1 he.2)
  have hy := sub_pos.mpr (z_middle p hi)
  rcases le_or_gt (z p i-1) (1-z p e) with h | h
  · exact (mul_le_of_le_one_left (mul_pos hy ht).le hs.2).trans
      (mul_le_mul h (weight_anti p hp hq hv hu (he.2.trans hi.1)).le ht.le hx.le)
  apply le_of_mul_le_mul_right _ hx
  have h₁ := (height_bound p hp hq hv).1 he.2
  have h₂ := (height_bound p hp hq hu).2 hi.1
  linarith only [hh,h₁,mul_lt_mul_of_pos_left h₂ hs.1,
    mul_lt_mul_of_pos_left h (mul_pos hs.1 (mul_pos hy ht))]

namespace Range
variable {p} (v : Range p)
include v

theorem norm_bound (hj : 0 ≤ J p) {y : ℝ} (hy : floor p < y) (hn : y ≠ 1) (hK : y < p.K) :
    a p*z p y^3 + 2*(p.slope y-p.γ) < z p y*normDeriv p y := by
  have hz := z_pos p v.hp.1 ⟨(floor_pos p v.hq).trans hy,hK⟩
  have ht := v.psi_inc hy hn hK (v.paired_pos hj hy hn).le
  rw [normDeriv,←mul_div_assoc,lt_div_iff₀ (v.zp hK),
    (sd p v.hp v.hv.ne' hn hK).deriv,slope',slope_eq p v.hp v.hv.ne' hn hK]
  linarith only [mul_pos (mul_pos v.ap (pow_pos hz 3)) ht]

theorem norm_sign (hj : 0 ≤ J p) {e i : ℝ} (he : e ∈ Ioo (floor p) 1)
    (hi : i ∈ Ioo 1 p.K) (hh : p.slope e = p.slope i) :
    0 < normDeriv p i ∧ -normDeriv p e < normDeriv p i := by
  let x := z p e
  let y := z p i
  let S := p.slope e-p.γ
  have he' := he.2.trans v.hp.1
  have hi' := (floor_lt p v.hq).trans hi.1
  have hx : 0 < x := z_pos p v.hp.1 ⟨(floor_pos p v.hq).trans he.1,he'⟩
  have hxy : x < y := (z_low p v.hp.1 he.2).trans (z_middle p hi)
  have hy := hx.trans hxy
  have hp : Ψ p i < Ψ p e := by
    rw [Ψ_eq,Ψ_eq]
    exact (div_neg_of_pos_of_neg (v.paired_pos hj hi' hi.1.ne') (sub_neg.mpr (z_middle p hi))).trans
      (div_pos (v.paired_pos hj he.1 he.2.ne) (sub_pos.mpr (z_low p v.hp.1 he.2)))
  have hu : 0 < (x+y)*S+a p*x^2*y^2 := by
    apply pos_of_mul_pos_right _ (sub_pos.mpr hxy).le
    have h₁ := slope_eq p v.hp v.hv.ne' he.2.ne he'
    have h₂ := slope_eq p v.hp v.hv.ne' hi.1.ne' hi.2
    rw [←hh] at h₂
    have hv : (y-x)*((x+y)*S+a p*x^2*y^2) = a p*x^2*y^2*(Ψ p e-Ψ p i) := by
      unfold S x y
      linear_combination (z p i)^2*h₁ - (z p e)^2*h₂
    rw [hv]
    exact mul_pos (mul_pos (mul_pos v.ap (sq_pos_of_pos hx)) (sq_pos_of_pos hy)) (sub_pos.mpr hp)
  have h₁ : a p*x^3+2*S < x*normDeriv p e := v.norm_bound hj he.1 he.2.ne he'
  have h₂ : a p*y^3+2*S < y*normDeriv p i := by
    unfold S
    rw [hh]
    exact v.norm_bound hj hi' hi.1.ne' hi.2
  constructor
  · apply pos_of_mul_pos_right _ (mul_pos (add_pos hx hy) hy).le
    have ht := mul_pos (mul_pos v.ap (sq_pos_of_pos hy))
      (mul_pos (sub_pos.mpr hxy) (show 0 < y+2*x by linarith only [hy,hx]))
    linarith only [ht,hu,mul_lt_mul_of_pos_left h₂ (add_pos hx hy)]
  apply lt_of_mul_lt_mul_left _ (mul_pos hx hy).le
  linarith only [mul_lt_mul_of_pos_left h₁ hy,mul_lt_mul_of_pos_left h₂ hx,hu,
    mul_nonneg (mul_pos (mul_pos v.ap hx) hy).le (sq_nonneg (y-x))]

theorem curv_eq {y : ℝ} (hy : y ∈ Ioo 0 p.K) :
    curv p y = normDeriv p y / ((z p y-1)*weight p y) := by
  unfold curv normDeriv
  rw [div_div,neg_div,←div_neg,height_eq p v.hp hy]
  ring

theorem scaled (hj : 0 ≤ J p) {e i η : ℝ} (he : e ∈ Ioo (floor p) 1)
    (hi : i ∈ Ioo 1 p.K) (hs : η ∈ Ioc 0 1) (hf : η*height p i ≤ height p e)
    (hh : p.slope e = p.slope i) : η*curv p e < curv p i := by
  have he' := (floor_pos p v.hq).trans he.1
  have hx : e ∈ Ioo 0 p.K := ⟨he',he.2.trans v.hp.1⟩
  have hy : i ∈ Ioo 0 p.K := ⟨zero_lt_one.trans hi.1,hi.2⟩
  have hw := scale_weight p v.hp v.hq ⟨he',he.2⟩ hi hs hf
  obtain ⟨h₁,h₂⟩ := v.norm_sign hj he hi hh
  have h₃ := mul_pos (sub_pos.mpr (z_low p v.hp.1 he.2)) (wp p v.hp hx)
  have h₄ := mul_pos (sub_pos.mpr (z_middle p hi)) (wp p v.hp hy)
  rw [v.curv_eq hx,v.curv_eq hy,show (z p e-1)*weight p e = -((1-z p e)*weight p e) by ring,
    div_neg,←neg_div,←mul_div_assoc,div_lt_div_iff₀ h₃ h₄]
  linarith only [mul_lt_mul_of_pos_right h₂ (mul_pos hs.1 h₄),mul_le_mul_of_nonneg_left hw h₁.le]

end Range
end
end FourCycles.DoubleParams.Below
