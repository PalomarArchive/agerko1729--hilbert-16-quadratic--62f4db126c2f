module

public import FourCycles.Frequency
public import FourCycles.ReflectedHigh
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

/-!
# Hyperbolic bounds for the reflected shell (§7.3)

The logarithm of sinh(x)/x has a supporting quadratic with
leading coefficient (x coth x − 1)/(2x²). Two differentiations
suffice to prove the required monotonicity.
-/

noncomputable section
namespace FourCycles.SinhPair

open Real Set

def normal (x : ℝ) := sinh x / x
def rate (x : ℝ) := (G x-1)/x^2

theorem normal_pos {x : ℝ} (hx : 0 < x) : 0 < normal x := div_pos (sinh_pos_iff.mpr hx) hx

theorem normal_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt normal (x*rate x*normal x) x := by
  have hs := sinh_pos_iff.mpr hx
  refine ((hasDerivAt_sinh x).div (hasDerivAt_id' x) hx.ne').congr_deriv ?_
  dsimp [rate,G,H,normal]
  field_simp

theorem rate_pos {x : ℝ} (hx : 0 < x) : 0 < rate x :=
  div_pos (sub_pos.mpr (one_lt_G hx)) (sq_pos_of_pos hx)

theorem normal_mono : StrictMonoOn normal (Ioi 0) := by
  apply rises
  intro t ht
  exact ⟨_,mul_pos (mul_pos ht (rate_pos ht)) (normal_pos ht),normal_deriv ht⟩

private theorem first_gap {x : ℝ} (hx : 0 < x) :
    0 < x^2+x*sinh x*cosh x-2*sinh x^2 := by
  let f := fun t => t^2+t*sinh t*cosh t-2*sinh t^2
  let v := fun t => 2*t+t*(sinh t^2+cosh t^2)-3*sinh t*cosh t
  have hd (t : ℝ) : HasDerivAt f (v t) t := by
    refine ((((hasDerivAt_id' t).pow 2).add
      (((hasDerivAt_id' t).mul (hasDerivAt_sinh t)).mul (hasDerivAt_cosh t))).sub
      (((hasDerivAt_sinh t).pow 2).const_mul 2)).congr_deriv ?_
    dsimp [v]; ring
  have hv (t : ℝ) : HasDerivAt v (4*sinh t*(t*cosh t-sinh t)) t := by
    let s := hasDerivAt_sinh t
    let c := hasDerivAt_cosh t
    refine ((((hasDerivAt_id' t).const_mul 2).add
      ((hasDerivAt_id' t).mul ((s.pow 2).add (c.pow 2)))).sub
      ((s.const_mul 3).mul c)).congr_deriv ?_
    dsimp
    linear_combination -2*cosh_sq_sub_sinh_sq t
  have hm : StrictMonoOn v (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (fun t _ => (hv t).continuousAt.continuousWithinAt)
    rw [interior_Ici]
    intro t ht
    have hs := sinh_pos_iff.mpr ht
    have h := one_lt_G ht
    rw [G,H,←mul_div_assoc,lt_div_iff₀ hs,one_mul] at h
    rw [(hv t).deriv]
    positivity
  have hm' : StrictMonoOn f (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (fun t _ => (hd t).continuousAt.continuousWithinAt)
    rw [interior_Ici]
    intro t ht
    change 0 < t at ht
    rw [(hd t).deriv]
    have hz : v 0 = 0 := by simp [v]
    exact hz ▸ hm (show (0:ℝ) ≤ 0 from le_rfl) ht.le ht
  simpa [f] using hm' (show (0:ℝ) ≤ 0 from le_rfl) hx.le hx

theorem rate_decreases : StrictAntiOn rate (Ioi 0) := by
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt rate
      (-(t^2+t*sinh t*cosh t-2*sinh t^2)/(sinh t^2*t^3)) t := by
    have hs := sinh_pos_iff.mpr ht
    refine (((Gd ht).sub_const 1).div ((hasDerivAt_id' t).pow 2) (pow_ne_zero _ ht.ne')).congr_deriv ?_
    dsimp [g,H,G]
    field_simp
    ring
  apply strictAntiOn_of_deriv_neg (convex_Ioi _) (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
  rw [interior_Ioi]
  intro t ht
  change 0 < t at ht
  have hs := sinh_pos_iff.mpr ht
  rw [(hd t ht).deriv]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (first_gap ht)) (by positivity)

theorem supporting {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log (normal y / normal x) ≤ rate x*(y^2-x^2)/2 := by
  let f := fun z => log (normal z) - rate x*z^2/2
  have hd (s : ℝ) (hs : 0 < s) : HasDerivAt f (s*(rate s-rate x)) s := by
    have hv := normal_pos hs
    refine (((normal_deriv hs).log hv.ne').sub
      ((((hasDerivAt_id' s).pow 2).const_mul _).div_const 2)).congr_deriv ?_
    dsimp
    field_simp
  have h : f y ≤ f x := by
    rcases lt_trichotomy y x with h | h | h
    · have hm := strictMonoOn_of_deriv_pos (convex_Icc y x)
        (fun s hs => (hd s (hy.trans_le hs.1)).continuousAt.continuousWithinAt) (by
          rw [interior_Icc]
          intro s hs
          have hz := hy.trans hs.1
          rw [(hd s hz).deriv]
          exact mul_pos hz (sub_pos.mpr (rate_decreases hz hx hs.2)))
      exact (hm ⟨le_rfl,h.le⟩ ⟨h.le,le_rfl⟩ h).le
    · rw [h]
    have hm := strictAntiOn_of_deriv_neg (convex_Icc x y)
      (fun s hs => (hd s (hx.trans_le hs.1)).continuousAt.continuousWithinAt) (by
        rw [interior_Icc]
        intro s hs
        have hz := hx.trans hs.1
        rw [(hd s hz).deriv]
        exact mul_neg_of_pos_of_neg hz (sub_neg.mpr (rate_decreases hx hz hs.1)))
    exact (hm ⟨le_rfl,h.le⟩ ⟨h.le,le_rfl⟩ h).le
  rw [log_div (normal_pos hy).ne' (normal_pos hx).ne']
  unfold f at h
  linarith only [h]

def Plus (k t : ℝ) := normal ((k+1)*t) / normal (k*t)
def Minus (k t : ℝ) := normal ((k-1)*t) / normal (k*t)

theorem bounds {k t : ℝ} (hk : 1 < k) (ht : 0 < t) :
    let v := Plus k t * Minus k t - 1
    0 < v ∧ (k^2-1)*v < 1 ∧ k*v ≤ Plus k t / Minus k t - 1 := by
  let p := Plus k t
  let n := Minus k t
  have hm : 0 < k-1 := sub_pos.mpr hk
  have ha : 0 < (k+1)*t := by positivity
  have hb : 0 < (k-1)*t := by positivity
  have hc : 0 < k*t := by positivity
  have hq : 0 < k^2-1 := by nlinarith
  have hp : 0 < p := div_pos (normal_pos ha) (normal_pos hc)
  have hn : 0 < n := div_pos (normal_pos hb) (normal_pos hc)
  change 0 < p*n-1 ∧ (k^2-1)*(p*n-1) < 1 ∧ k*(p*n-1) ≤ p/n-1
  have hs := sinh_pos_iff.mpr ht
  have hs' := sinh_pos_iff.mpr hc
  have ht' : k*sinh t < sinh (k*t) := by
    have h := (div_lt_div_iff₀ ht hc).mp (normal_mono ht hc (by nlinarith : t < k*t))
    exact (mul_lt_mul_iff_left₀ ht).mp (by linarith only [h])
  have he : (k^2-1)*(p*n-1)*sinh (k*t)^2 = sinh (k*t)^2-(k*sinh t)^2 := by
    have h : sinh ((k+1)*t)*sinh ((k-1)*t) = sinh (k*t)^2-sinh t^2 := by
      rw [show (k+1)*t=k*t+t by ring,show (k-1)*t=k*t-t by ring,sinh_add,sinh_sub]
      linear_combination sinh (k*t)^2 * cosh_sq_sub_sinh_sq t - sinh t^2 * cosh_sq_sub_sinh_sq (k*t)
    unfold p n Plus Minus normal
    field_simp
    rw [mul_comm t (k-1)]
    linear_combination (k^2-1)*k^2*h
  have hv₁ := sq_pos_of_pos (mul_pos (zero_lt_one.trans hk) hs)
  have hv₂ : (k*sinh t)^2 < sinh (k*t)^2 := (sq_lt_sq₀ (by positivity) hs'.le).mpr ht'
  have hv : 0 < (k^2-1)*(p*n-1) :=
    pos_of_mul_pos_left (he.symm ▸ sub_pos.mpr hv₂) (sq_nonneg _)
  refine ⟨pos_of_mul_pos_right hv hq.le,?_ ,?_⟩
  · apply (mul_lt_mul_iff_left₀ (sq_pos_of_pos hs')).mp
    linarith only [he,hv₁]
  have he' : log (p*n) ≤ (1/k)*log (p/n) := by
    have h₁ : log p ≤ rate (k*t)*(((k+1)*t)^2-(k*t)^2)/2 := supporting hc ha
    have h₂ : log n ≤ rate (k*t)*(((k-1)*t)^2-(k*t)^2)/2 := supporting hc hb
    have h₃ := rate_pos hc
    rw [log_mul hp.ne' hn.ne',log_div hp.ne' hn.ne',one_div_mul_eq_div]
    apply (le_div_iff₀ (zero_lt_one.trans hk)).mpr
    linarith only [mul_le_mul_of_nonneg_left h₁ hm.le,
      mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ k+1),show 0 ≤ rate (k*t)*k*t^2 by positivity]
  have hα : 0 ≤ 1/k := by positivity
  have hβ : 0 ≤ 1-1/k := sub_nonneg.mpr ((div_le_one (zero_lt_one.trans hk)).mpr hk.le)
  have hJ := convexOn_exp.2 (mem_univ (log (p/n))) (mem_univ (0:ℝ))
    hα hβ (by ring : 1/k+(1-1/k)=1)
  simp only [smul_eq_mul,mul_zero,add_zero,exp_zero,mul_one,exp_log (div_pos hp hn)] at hJ
  have hr := (exp_le_exp.mpr he').trans hJ
  rw [exp_log (mul_pos hp hn)] at hr
  field_simp at hr ⊢
  linarith only [hr]

theorem reflected {k l h m z L M : ℝ} (hk : 1 < k) (hl : 0 < l) (hh : l < h)
    (hm : m = -(k+1)/k) (hz : 1 < z)
    (hz' : z = (l*h^(k+1)-h*l^(k+1))/(h^(k+1)-l^(k+1)))
    (hL : L = l*h/(m*z)) (hM : M = m/(m+2)*(1-(l+h)*z/(l*h))) :
    0 < One.Certificate.target m z L M := by
  let t := (log h-log l)/2
  have ht : 0 < t := by unfold t; exact div_pos (sub_pos.mpr (log_lt_log hl hh)) (by norm_num)
  let u := exp t
  let j := exp (k*t)
  have hu : 1 < u := one_lt_exp_iff.mpr ht
  have hj : 1 < j := one_lt_exp_iff.mpr (by positivity)
  have huj : 1 < j*u := by nlinarith
  have hj' : j^2-1 ≠ 0 := by nlinarith
  have hj'' : (j*u)^2-1 ≠ 0 := by nlinarith
  have hj₃ : u^2*j^2-1 ≠ 0 := by rwa [mul_pow,mul_comm] at hj''
  have hh' := hl.trans hh
  have he : h = l*u^2 := by
    unfold u
    rw [pow_two,←exp_add,show t+t=log h-log l by unfold t; ring,exp_sub,exp_log hl,exp_log hh']
    field_simp
  have he' : h^(k+1) = l^(k+1)*(j*u)^2 := by
    rw [rpow_def_of_pos hh',rpow_def_of_pos hl]
    unfold j u
    rw [←exp_add,pow_two,←exp_add,←exp_add]
    congr 1
    unfold t
    ring
  let p := Plus k t
  let n := Minus k t
  have hp : 0 < p := div_pos (normal_pos (by positivity)) (normal_pos (by positivity))
  have hn : 0 < n := div_pos (normal_pos (by positivity)) (normal_pos (by positivity))
  have hz₀ : z = l*u^2*(j^2-1)/((j*u)^2-1) := by
    have hpow := (rpow_pos_of_pos hl (k+1)).ne'
    rw [hz',he',he,show l^(k+1)*(j*u)^2-l^(k+1) = l^(k+1)*((j*u)^2-1) by ring]
    field_simp
  have hp₀ : p = k/(k+1)*((j*u)^2-1)/(u*(j^2-1)) := by
    unfold p Plus normal
    rw [sinh_eq,sinh_eq,exp_neg,exp_neg,show (k+1)*t=k*t+t by ring,exp_add]
    change ((j*u-(j*u)⁻¹)/2/(k*t+t))/((j-j⁻¹)/2/(k*t)) = _
    rw [show j-j⁻¹ = (j^2-1)/j by field_simp]
    field_simp
  have hn₀ : n = k/(k-1)*(j^2-u^2)/(u*(j^2-1)) := by
    unfold n Minus normal
    rw [sinh_eq,sinh_eq,exp_neg,exp_neg,show (k-1)*t=k*t-t by ring,exp_sub]
    change ((j/u-(j/u)⁻¹)/2/(k*t-t))/((j-j⁻¹)/2/(k*t)) = _
    rw [show j-j⁻¹ = (j^2-1)/j by field_simp,show k*t-t=(k-1)*t by ring]
    field_simp [(sub_pos.mpr hk).ne']
  have hmp : m*z*p = -(l*u) := by
    rw [hm,hz₀,hp₀]
    field_simp
  have hnm : M = n/p := by
    have hk' := (sub_pos.mpr hk).ne'
    have h₁ : m+2 = (k-1)/k := by rw [hm]; field_simp; ring
    apply (eq_div_iff hp.ne').mpr
    rw [hM,h₁,hm,he,hz₀,hp₀,hn₀]
    field_simp
    ring
  have hL' : L = m*z*(1+(p*n-1))*(1+(p/n-1)) := by
    have hm' : m < 0 := by rw [hm]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
    rw [hL,he]
    field_simp [hm'.ne]
    linear_combination -n*(m*z*p-l*u)*hmp
  have hM' : M = 1/(1+(p/n-1)) := by rw [hnm,show 1+(p/n-1)=p/n by ring,one_div,inv_div]
  obtain ⟨hv,hv',hw⟩ := bounds hk ht
  rw [hL',hM',hm]
  exact One.Certificate.Reflected.high_positive hk hz hv hv' hw

end FourCycles.SinhPair
