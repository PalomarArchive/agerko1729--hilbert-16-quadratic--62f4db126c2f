module

public import FourCycles.MomentRates

@[expose] public section

/-!
# The derivative of G with respect to squared frequency (§7.2)

Its strict decrease follows from a second order differential
inequality, avoiding a termwise comparison of infinite series.
-/

namespace FourCycles.SinhPair
open Real Set
noncomputable section

private def aux (x : ℝ) := cosh x*sinh x^2+x*sinh x-2*x^2*cosh x
private def auxd (x : ℝ) := 3*sinh x*cosh x^2-3*x*cosh x-2*x^2*sinh x

private theorem aux_deriv (x : ℝ) : HasDerivAt aux (auxd x) x := by
  have hs := hasDerivAt_sinh x
  have hc := hasDerivAt_cosh x
  have hd := hasDerivAt_id x
  convert! ((hc.mul (hs.pow 2)).add (hd.mul hs)).sub (((hd.pow 2).const_mul 2).mul hc) using 1
  simp only [auxd,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,id_eq]
  linear_combination sinh x * cosh_sq_sub_sinh_sq x

private theorem aux_deriv₂ (x : ℝ) :
    HasDerivAt auxd (aux x+8*sinh x*(cosh x*sinh x-x)) x := by
  have hs := hasDerivAt_sinh x
  have hc := hasDerivAt_cosh x
  have hd := hasDerivAt_id x
  convert! (((hs.const_mul 3).mul (hc.pow 2)).sub ((hd.const_mul 3).mul hc)).sub
    (((hd.pow 2).const_mul 2).mul hs) using 1
  simp only [aux,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,id_eq]
  linear_combination -3*cosh x*cosh_sq_sub_sinh_sq x

private theorem aux_pos {x : ℝ} (hx : 0 < x) : 0 < aux x := by
  have hg : StrictMonoOn (fun t => (auxd t-aux t)*exp t) (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (by unfold auxd aux; fun_prop)
    rw [interior_Ici]
    intro t ht
    have hd : HasDerivAt (fun t => (auxd t-aux t)*exp t)
        (8*sinh t*(cosh t*sinh t-t)*exp t) t := by
      convert! ((aux_deriv₂ t).sub (aux_deriv t)).mul (hasDerivAt_exp t) using 1
      simp only [Pi.sub_apply]; ring
    have hs := sinh_pos_iff.mpr ht
    have he : t < cosh t*sinh t := (self_lt_sinh_iff.mpr ht).trans_le
      (le_mul_of_one_le_left hs.le (one_le_cosh t))
    rw [hd.deriv]; positivity
  have h₀ : aux 0 = 0 ∧ auxd 0 = 0 := by simp [aux,auxd]
  have hsub {t : ℝ} (ht : 0 < t) : 0 < auxd t-aux t := by
    have hh := hg (show (0:ℝ) ≤ 0 from le_rfl) ht.le ht
    simp only [h₀.1,h₀.2,sub_zero,zero_mul] at hh
    exact pos_of_mul_pos_left hh (exp_pos _).le
  have hf : StrictMonoOn (fun t => aux t*exp (-t)) (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (by unfold aux; fun_prop)
    rw [interior_Ici]
    intro t ht
    have hd : HasDerivAt (fun t => aux t*exp (-t)) ((auxd t-aux t)*exp (-t)) t := by
      convert! (aux_deriv t).mul ((hasDerivAt_id t).neg.exp) using 1
      simp only [Pi.neg_apply,id_eq]; ring
    rw [hd.deriv]
    exact mul_pos (hsub ht) (exp_pos _)
  have hh := hf (show (0:ℝ) ≤ 0 from le_rfl) hx.le hx
  simp only [h₀.1,zero_mul] at hh
  exact pos_of_mul_pos_left hh (exp_pos _).le

theorem g_ratio : StrictAntiOn (fun x => g x/x) (Ioi 0) := by
  have hd {x : ℝ} (hx : 0 < x) :
      HasDerivAt (fun t => g t / t) (-aux x/(x^2*sinh x^3)) x := by
    have hs := sinh_pos_iff.mpr hx
    have hu := (Hd hx).sub ((hasDerivAt_id x).div ((hasDerivAt_sinh x).pow 2) (pow_ne_zero 2 hs.ne'))
    convert! hu.div (hasDerivAt_id x) hx.ne' using 1
    simp only [Pi.sub_apply,Pi.div_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,id_eq,H,aux]
    field_simp; ring
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
    (fun t ht => (hd ht).continuousAt.continuousWithinAt)
  rw [interior_Ioi]
  intro t ht
  rw [(hd ht).deriv]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (aux_pos ht)) (mul_pos (sq_pos_of_pos ht)
    (pow_pos (sinh_pos_iff.mpr ht) _))

variable {x m j : ℝ}

theorem ad_lower (hx : 0 < x) (hj : 0 < j) (hj' : j ≤ 4) :
    j/4*ad x 4 ≤ ad x j := by
  have hh := g_ratio.antitoneOn (mul_pos hj hx) (by positivity : 0 < 4*x)
    (mul_le_mul_of_nonneg_right hj' hx.le)
  change g (4*x)/(4*x) ≤ g (j*x)/(j*x) at hh
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at hh
  unfold ad
  linarith only [hh]

theorem a_growth (hx : 0 < x) (hm : 1 ≤ m) (hm' : m ≤ 2) :
    (m^2-1)/2*ad x 4 ≤ a x (2*m)-a x 2 := by
  let f := fun j => a x j-j^2*(ad x 4/8)
  have hd {j : ℝ} (hj : 0 < j) : HasDerivAt f (ad x j-j/4*ad x 4) j := by
    convert! (a_deriv hx hj).sub (((hasDerivAt_id j).pow 2).mul_const (ad x 4/8)) using 1
    simp only [id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one]; ring
  have hf : MonotoneOn f (Ioc 0 4) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc _ _)
      (fun t ht => (hd ht.1).continuousAt.continuousWithinAt)
      (fun t ht => (hd (interior_subset ht).1).differentiableAt.differentiableWithinAt)
    intro t ht
    obtain ⟨h₁,h₂⟩ := interior_subset ht
    rw [(hd h₁).deriv,sub_nonneg]
    exact ad_lower hx h₁ h₂
  have hh := hf (show (2:ℝ) ∈ Ioc 0 4 by norm_num)
    (show 2*m ∈ Ioc 0 4 by constructor <;> linarith) (by linarith)
  unfold f at hh
  linarith only [hh]

end
end FourCycles.SinhPair
