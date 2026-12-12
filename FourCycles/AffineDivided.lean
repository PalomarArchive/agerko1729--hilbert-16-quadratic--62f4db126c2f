module

public import FourCycles.AffineStar

@[expose] public section

/-! # Divided difference for the first variation at affine slope (Lemma 3.10) -/

namespace FourCycles.Response.Order.Affine
open Real Set
noncomputable section
variable {k t u v : ℝ}

theorem headroom (hk : 0 ≤ k) (ht : 0 < t) (hπ : k*t < π) :
    exp (t/2)*(1-Z k t) ≤ 2*(1+d k t) := by
  let E := exp (t/2)
  let I := exp (-t/2)
  have hE : 0 < E := exp_pos _
  have hI : 0 < I := exp_pos _
  have hi : I < 1 := exp_lt_one_iff.mpr (by linarith)
  have hEI : E*I = 1 := by unfold E I; rw [neg_div,exp_neg,mul_inv_cancel₀ hE.ne']
  have h₁ := d_pos hk ht hπ
  have hd : d k t ≤ E-1 := by
    unfold E; linarith [d_le hk ht,add_one_le_exp (t/2)]
  have hl : -1 ≤ c k t := neg_one_le_cos _
  have hu : c k t ≤ 1 := cos_le_one _
  have hh : 0 ≤ E+I-1+(E-2-2*d k t)*c k t+d k t*I := by
    rcases le_total 0 (E-2-2*d k t) with h | h
    · linarith only [mul_le_mul_of_nonneg_left hl h,hI,h₁,mul_pos h₁ hI]
    linarith only [mul_le_mul_of_nonpos_left hu h,
      mul_le_mul_of_nonpos_left hd (show I-2 ≤ 0 by linarith),hEI]
  have he := exp_eq k ht
  have hL : 2*L k t = E+I-2*c k t := by unfold E I; linarith only [he.1,he.2]
  have hZ : L k t*(1-Z k t) = I-c k t+d k t := by unfold I; linarith only [he.2]
  change E*(1-Z k t) ≤ _
  apply (mul_le_mul_iff_left₀ (L_pos k ht)).mp
  linarith only [hh,congrArg (E*·) hZ,congrArg ((1+d k t)*·) hL,hEI]

def ld (u v : ℝ) := (1-u-v-3*u*v)/((1+u)^2*(1+v)^2)
def rd (u v : ℝ) := (1+u+v-3*u*v)/((1-u)^2*(1-v)^2)
def quotient (t T u v : ℝ) :=
  T/(2*u*v)+2*(exp (t/2)*ld u v+exp (-t/2)*rd u v)

theorem divided (t T : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) :
    velocity t T v-velocity t T u = (u-v)*quotient t T u v := by
  have hp := hu.1
  have hq := hv.1
  have hr := sub_pos.mpr hu.2
  have hs := sub_pos.mpr hv.2
  unfold velocity B quotient ld rd
  field_simp; ring

private theorem divided_bounds (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) :
    -1/4 ≤ ld u v ∧ 1/(1-u)^2 < rd u v := by
  have hp := hu.1
  have hq := hv.1
  have hr := sub_pos.mpr hu.2
  have hs := sub_pos.mpr hv.2
  constructor
  · unfold ld
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [show 0 ≤ 4*v*(1-u)^2+4*u*(1-v)^2+4*(1-u)*(1-v)+(1-u)^2*(1-v)^2 by positivity]
  unfold rd
  have ht : 0 < 3-v := by linarith
  have hn : 0 < 1-v^2 := by nlinarith
  field_simp
  linarith only [show 0 < u*(1-v^2)+(1-u)*v*(3-v) by positivity]

private theorem aux {E y d : ℝ} (he : 0 < E) (hy : 0 < y) (hd : 0 < d)
    (h : E*y ≤ 2*(1+d)) : E/2 ≤ 2*(E⁻¹*(1/y^2))+2*d/y := by
  have ht := mul_pos he hy
  have hh : (E*y)^2 ≤ 4+4*d*(E*y) := by
    rcases le_total (E*y) 2 with h₁ | h₁
    · nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (show 0 ≤ 2+E*y by positivity),mul_pos hd ht]
    linarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2+E*y by positivity),
      mul_nonneg hd.le (sub_nonneg.mpr h₁)]
  field_simp
  linarith only [hh]

theorem quotient_pos (hk : 0 ≤ k) (ht : 0 < t) (hπ : k*t < π) (hv : v ∈ Ioo (0:ℝ) 1) :
    0 < quotient t (D k t) (Z k t) v := by
  have hu := Zmem hk ht hπ.le
  have hd := d_pos hk ht hπ
  have hp := hu.1
  have hq := hv.1
  have hr := sub_pos.mpr hu.2
  have hs : 0 < 1-(Z k t)^2 := by nlinarith [hu.2]
  obtain ⟨hl,hb⟩ := divided_bounds hu hv
  have hd' : 2*d k t/(1-Z k t) ≤ D k t/(2*Z k t*v) := by
    have hm : v*(1+Z k t) ≤ 2 := by
      linarith [mul_lt_mul_of_pos_left hu.2 hq,hv.2]
    rw [D]
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr hm) hr.le]
  have ha := aux (exp_pos _) hr hd (headroom hk ht hπ)
  have hE := mul_le_mul_of_nonneg_left hl (exp_pos (t/2)).le
  have hI := mul_lt_mul_of_pos_left hb (exp_pos (-t/2))
  rw [neg_div,exp_neg] at hI
  rw [quotient,neg_div,exp_neg]
  linarith only [hd',ha,hE,hI]

theorem phase_compare (hk : 0 ≤ k) (ht : 0 < t) (hπ : k*t < π)
    (hv : v ∈ Ioo (0:ℝ) 1) (h : v ≤ Z k t) :
    velocity t (D k t) (Z k t) ≤ velocity t (D k t) v := by
  rw [← sub_nonneg,divided t _ (Zmem hk ht hπ.le) hv]
  exact mul_nonneg (sub_nonneg.mpr h) (quotient_pos hk ht hπ hv).le

end
end FourCycles.Response.Order.Affine
