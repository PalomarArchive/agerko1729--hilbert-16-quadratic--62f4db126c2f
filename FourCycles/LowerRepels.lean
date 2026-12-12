module

public import FourCycles.LowerMean
public import FourCycles.LowerSlopePacked

@[expose] public section

/-! # Multiplier with two negative residues, q > 1 (§7.3) -/

open Set
noncomputable section
namespace FourCycles.DoubleParams

variable (p : DoubleParams)

def lowIndex (s : ℝ) := p.ZL s / p.χ
def lowDistance (s : ℝ) := 1/s-1
def lowShell (s : ℝ) :=
  let t := p.lowIndex s
  p.q*(p.q+1) - p.χ*(1-t)*(1+p.χ*(1-t)) + p.χ*(2-3*t)^2/(4*lowDistance s)

section
variable (hp : p.regular) (hq : 1 < p.q) (hl : p.L < -1/(4*(1+2*p.q)^2))
  (hu : p.U < 0) (hv : p.V < 0) {s : ℝ}
include hp hq hl hu

theorem low_B (hs : 0 < s) (hs' : s < p.K) (hn : s ≠ 1)
    (hd : 0 < p.D s) (ht : p.lowIndex s ≤ 1) :
    (1+2*p.q)^2 * p.B s < (p.χ-p.ZL s)*p.Λ s-p.lowIndex s/4 := by
  have hc : 0 < p.χ := sub_pos.mpr hq
  have ht' : p.ZL s ≤ p.χ := (div_le_one hc).mp ht
  have ht₀ : 0 < p.lowIndex s := div_pos (div_pos hs (sub_pos.mpr hs')) hc
  have hf : 0 < p.N s := pos_of_mul_pos_right hd (p.S_pos hs).le
  have hn' := hp.2.2.2.2
  have hk := hp.1
  have he : (1+2*p.q)^2*p.B s = (p.χ-p.ZL s)*p.Λ s + (1+2*p.q)^2*
      ((p.ZL s-p.χ)*p.N s+p.lowIndex s*p.L+p.U*s*(p.K-1)/((p.K-s)*(s-1)^2)) := by
    rw [p.N_eq hp hs.ne' hn hs'.ne]
    unfold B b lowIndex ZL Λ L
    field_simp [sub_ne_zero.mpr hn, (sub_neg.mpr hs').ne,(sub_pos.mpr hs').ne']
    unfold χ k
    ring
  have h₁ := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht') hf.le
  have h₂ : p.U*s*(p.K-1)/((p.K-s)*(s-1)^2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hu.le hs.le) (by linarith))
      (by positivity)
  have h₃ := mul_lt_mul_of_pos_left ((lt_div_iff₀ (by positivity : 0<4*(1+2*p.q)^2)).mp hl) ht₀
  rw [he]
  linarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (1+2*p.q)) (add_nonpos h₁ h₂),h₃]

theorem low_shell_bound (hs : 0 < s) (hs' : s < p.K) (hn : s ≠ 1)
    (hd : 0 < p.D s) (ht : p.lowIndex s ≤ 1) :
    0 < p.A s*((1+2*p.q)^2*p.slope s - p.lowShell s) := by
  have hc : 0 < p.χ := sub_pos.mpr hq
  have h₁ := hp.2.2.2.2
  have he : p.A s*((1+2*p.q)^2*p.slope s-p.lowShell s) =
      s^2*((p.χ-p.ZL s)*p.Λ s-p.lowIndex s/4-(1+2*p.q)^2*p.B s) := by
    dsimp only [slope,γ,A,lowShell,lowDistance,lowIndex,Λ,ZL]
    field_simp [sub_ne_zero.mpr hn,sub_ne_zero.mpr hn.symm,(sub_neg.mpr hs').ne,(sub_pos.mpr hs').ne']
    unfold χ
    ring
  rw [he]
  exact mul_pos (sq_pos_of_pos hs) (sub_pos.mpr (p.low_B hp hq hl hu hs hs' hn hd ht))

include hv

theorem low_B_large (hs' : s < p.K) (ht : 1 ≤ p.lowIndex s) :
    (1+2*p.q)^2*p.B s < -1/4 := by
  have hc : 0 < p.χ := sub_pos.mpr hq
  have ht' : p.χ ≤ p.ZL s := (one_le_div hc).mp ht
  have hh := (le_div_iff₀ (sub_pos.mpr hs')).mp ht'
  have he : 0 ≤ p.q*s+p.k*p.K := by unfold χ at hh; unfold k; linarith only [hh]
  have he' : 0 ≤ p.q*s+p.k*1 := by
    linarith only [he,mul_le_mul_of_nonpos_left hp.1.le (show p.k ≤ 0 from (sub_neg.mpr hq).le)]
  have hb : p.B s ≤ p.L := by
    have h₁ : 0 ≤ p.b 1 s := div_nonneg he' (sq_nonneg _)
    have h₂ : 0 ≤ p.b p.K s := div_nonneg he (sq_nonneg _)
    unfold B
    linarith only [mul_nonpos_of_nonpos_of_nonneg hu.le h₁,mul_nonpos_of_nonpos_of_nonneg hv.le h₂]
  have hn := hp.2.2.2.2
  linarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg (1+2*p.q)),
    (lt_div_iff₀ (by positivity : 0<4*(1+2*p.q)^2)).mp hl]

theorem low_large_bound (hs : s ∈ Ioo 1 p.K) (ht : 1 ≤ p.lowIndex s) :
    (1+2*p.q)^2*p.slope s < p.q*(p.q+1)+p.χ*p.lowIndex s/(4*lowDistance s) := by
  have hc : 0 < p.χ := sub_pos.mpr hq
  have hn := hp.2.2.2.2
  have h₁ := hs.1
  have h₂ := hs.2
  have ha := p.A_middle hs
  have he : p.A s*((1+2*p.q)^2*p.slope s-(p.q*(p.q+1)+p.χ*p.lowIndex s/(4*lowDistance s))) =
      s^2*(-1/4-(1+2*p.q)^2*p.B s) := by
    dsimp only [slope,γ,A,lowDistance,lowIndex,ZL]
    field_simp [(sub_neg.mpr h₁).ne,(sub_neg.mpr h₂).ne,(sub_pos.mpr h₂).ne',(sub_pos.mpr h₁).ne']
    ring
  have hh := mul_pos (sq_pos_of_pos (zero_lt_one.trans h₁)) (sub_pos.mpr (p.low_B_large hp hq hl hu hv h₂ ht))
  rw [←he] at hh
  exact sub_neg.mp (neg_of_mul_pos_right hh ha.le)

theorem low_inner_bound (hs : s ∈ Ioo 1 p.K) (hd : 0 < p.D s) : p.slope s < p.γ := by
  have hc : 0 < p.χ := sub_pos.mpr hq
  have hx := zero_lt_one.trans hs.1
  have hδ : lowDistance s < 0 := sub_neg.mpr ((div_lt_one hx).mpr hs.1)
  apply (lt_div_iff₀ (sq_pos_of_ne_zero hp.2.2.2.2)).mpr
  rcases le_total 1 (p.lowIndex s) with ht | ht
  · have he := p.low_large_bound hp hq hl hu hv hs ht
    have hf : p.χ*p.lowIndex s/(4*lowDistance s) ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    linarith only [he,hf]
  have hh := p.low_shell_bound hp hq hl hu hx hs.2 hs.1.ne' hd ht
  have he := neg_of_mul_pos_right hh (p.A_middle hs).le
  have hf : p.χ*(2-3*p.lowIndex s)^2/(4*lowDistance s) ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have h₁ : 0 ≤ p.χ*(1-p.lowIndex s)*(1+p.χ*(1-p.lowIndex s)) := by positivity
  dsimp only [lowShell] at he
  linarith only [he,hf,h₁]

end

theorem S_tangent (hq : 1 < p.q) {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    (1+p.χ*(1-x/y))*p.S y ≤ p.S x := by
  have hy := hx.trans hxy
  have hc : 0 < p.χ := sub_pos.mpr hq
  have hk : p.k = -p.χ := by unfold k χ; ring
  let f := fun t => p.S t + (p.χ*p.S y/y)*t
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt f (p.k*p.S t/t + p.χ*p.S y/y) t := by
    simpa only [mul_one] using! (p.S_deriv ht).add ((hasDerivAt_id' t).const_mul (p.χ*p.S y/y))
  have hh : StrictAntiOn f (Icc x y) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun t ht => (hd t (hx.trans_le ht.1)).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro t ht
    have hp := hx.trans ht.1
    have he : p.χ*p.S y/y < p.χ*p.S t/t := by
      apply (div_lt_div_iff₀ hy hp).mpr
      exact (mul_lt_mul_of_pos_left ht.2 (mul_pos hc (p.S_pos hy))).trans
        (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (p.S_decr hq hp hy ht.2) hc) hy)
    rw [(hd t hp).deriv,hk,neg_mul,neg_div]
    linarith only [he]
  have hh' := hh ⟨le_rfl,hxy.le⟩ ⟨hxy.le,le_rfl⟩ hxy
  dsimp only [f] at hh'
  rw [div_mul_cancel₀ _ hy.ne'] at hh'
  simp only [div_eq_mul_inv] at hh' ⊢
  linarith only [hh']

theorem low_constraints (hq : 1 < p.q) {x y : ℝ} (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 1 p.K)
    (hF : p.F x = p.F y) (hΛ : 0 < p.Λ x) :
    let t := p.lowIndex x
    let z := p.lowIndex y
    t*(1+p.χ*z)*lowDistance x+z*(1+p.χ*t)*(-lowDistance y) = z-t ∧
      (1+p.χ*(1-t))*lowDistance x ≤ (1+p.χ*t)*(-lowDistance y) := by
  have hc : 0 < p.χ := sub_pos.mpr hq
  have hxy := hx.2.trans hy.1
  have h₁ := hx.1
  have h₂ := hx.1.trans hxy
  have h₃ := hxy.trans hy.2
  have h₄ := hy.2
  have he : (1+p.χ*(1-x/y))*p.Λ x ≤ p.Λ y := by
    have ha := mul_le_mul_of_nonneg_right (p.S_tangent hq h₁ hxy) hΛ.le
    rw [p.Λ_eq hq h₁,hF,←p.Λ_eq hq h₂] at ha
    apply (mul_le_mul_iff_right₀ (p.S_pos h₂)).mp
    linarith only [ha]
  constructor
  · unfold lowIndex lowDistance ZL
    field_simp [(sub_pos.mpr h₃).ne',(sub_pos.mpr h₄).ne']
    ring
  have ha : p.Λ y-(1+p.χ*(1-x/y))*p.Λ x = p.q*(y-x)*(p.K-x)/(x*y)*
      ((1+p.χ*p.lowIndex x)*(-lowDistance y)-(1+p.χ*(1-p.lowIndex x))*lowDistance x) := by
    unfold Λ lowIndex lowDistance ZL
    field_simp [(sub_pos.mpr h₃).ne',(sub_pos.mpr h₄).ne']
    unfold χ
    ring
  have hd := sub_nonneg.mpr he
  rw [ha] at hd
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hd (by positivity))

theorem low_pair_order (hp : p.regular) (hq : 1 < p.q) (hl : p.L < -1/(4*(1+2*p.q)^2))
    (hu : p.U < 0) (hv : p.V < 0) {x y : ℝ} (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 1 p.K)
    (hF : p.F x = p.F y) (hdx : 0 < p.D x) (hdy : 0 < p.D y) :
    p.slope y < p.slope x := by
  have hc : 0 < p.χ := sub_pos.mpr hq
  have hxy := hx.2.trans hy.1
  have h₁ := hx.1
  have h₂ := hx.1.trans hxy
  have h₃ := hxy.trans hy.2
  have h₄ := hy.2
  have ha := p.A_low hp.1 hx.2
  have ht : 0 < p.lowIndex x := div_pos (div_pos h₁ (sub_pos.mpr h₃)) hc
  have hp' := sq_pos_of_ne_zero hp.2.2.2.2
  have high (h : (1+2*p.q)^2*p.B x ≤ 0) : p.slope y < p.slope x := by
    refine (p.low_inner_bound hp hq hl hu hv hy hdy).trans_le ?_
    have hb := nonpos_of_mul_nonpos_right h hp'
    unfold slope
    linarith only [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ x^2/p.A x by positivity) hb]
  rcases le_or_gt 1 (p.lowIndex x) with hj | hj
  · exact high (le_of_lt ((p.low_B_large hp hq hl hu hv h₃ hj).trans (by norm_num)))
  rcases le_or_gt (p.Λ x) 0 with hΛ | hΛ
  · apply high
    have hs : p.ZL x ≤ p.χ := (div_le_one hc).mp hj.le
    linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs) hΛ,
      p.low_B hp hq hl hu h₁ h₃ hx.2.ne hdx hj.le,ht]
  obtain ⟨hrel,hbound⟩ := p.low_constraints hq hx hy hF hΛ
  have hx' : 0 < lowDistance x := sub_pos.mpr ((one_lt_div h₁).mpr hx.2)
  have hy' : 0 < -lowDistance y := neg_pos.mpr (sub_neg.mpr ((div_lt_one h₂).mpr hy.1))
  have htz : p.lowIndex x < p.lowIndex y := by
    have hz : 0 < p.lowIndex y := div_pos (div_pos h₂ (sub_pos.mpr h₄)) hc
    rw [←sub_pos,←hrel]
    positivity
  have ht' := LowSlopes.slope_order hc ht hj htz hx' hy' hrel hbound
  have hx'' := p.low_shell_bound hp hq hl hu h₁ h₃ hx.2.ne hdx hj.le
  have he := pos_of_mul_pos_right hx'' ha.le
  apply (mul_lt_mul_iff_right₀ hp').mp
  split_ifs at ht' with hz
  · have hi := neg_of_mul_pos_right (p.low_shell_bound hp hq hl hu h₂ h₄ hy.1.ne' hdy hz)
      (p.A_middle hy).le
    have hg := mul_le_mul_of_nonneg_left ht' hc.le
    dsimp only [lowShell] at he hi
    simp only [div_eq_mul_inv,inv_neg,mul_inv_rev] at hg he hi
    linarith only [he,hi,hg]
  have hi := p.low_large_bound hp hq hl hu hv hy (le_of_not_ge hz)
  have hg := mul_le_mul_of_nonneg_left ht' hc.le
  dsimp only [lowShell] at he
  simp only [div_eq_mul_inv,inv_neg,mul_inv_rev] at hg he hi
  linarith only [he,hi,hg]

theorem Graph.lower_repels {p : DoubleParams} {m : ℝ} (g : Graph p m) (hp : p.regular)
    (hq : 1 < p.q) (hl : p.L < -1/(4*(1+2*p.q)^2)) (hv : p.V < 0) (hm : m < 1) :
    0 < g.exponent := by
  obtain ⟨h,h'⟩ := g.low_only hp (hm.trans hp.1) hv.le
  have hu := g.U_neg hp.1 hm h.stop.le
  have hd (y : ℝ) (hy : y ∈ Ioo 1 g.h) : 0 < p.D y :=
    mul_pos (p.S_pos (zero_lt_one.trans hy.1))
      (div_pos_of_neg_of_neg (g.above _ ⟨hm.trans hy.1,hy.2.le⟩) (p.A_middle ⟨hy.1,hy.2.trans h'⟩))
  obtain ⟨e,i,he,hi⟩ := h.tracks hp
  have hf := i.dominates e hp (by norm_num) (by rw [hi,g.uh]) (by rw [hi,g.dh])
    (fun y hy => (p.low_inner_bound hp hq hl hu hv ⟨hy.1,hy.2.trans h'⟩ (hd y hy)).trans (p.gamma_lt hp))
    (fun y hy x hx hF hD => p.low_pair_order hp hq hl hu hv ⟨g.lp.trans hx.1,hx.2⟩
      ⟨hy.1,hy.2.trans h'⟩ hF.symm (hD ▸ hd y hy) (hd y hy))
  exact sub_pos.mpr (by simpa only [he,hi,one_mul] using hf)

theorem large_count (hp : p.regular) (hq : 1 < p.q) (hl : p.L < -1/(4*(1+2*p.q)^2))
    {a : Plane} (ha : 0 < a.2) (ht : p.field.trace a ≠ 0) : (p.field.nest a).encard ≤ 2 := by
  apply lower_count_of_residue hp hq (p.L_neg hp hl) _ ha ht
  intro v hv he hf
  have hq' : 1 < v.q := by rwa [he]
  have hl' : v.L < -1/(4*(1+2*v.q)^2) := by rwa [he,hf]
  exact ⟨fun _ g _ => g.lower_repels hv hq' hl',fun _ g _ => g.lower_excludes hv hq' hl'⟩

theorem large_not_upperFour (hp : p.regular) (hq : 1 < p.q)
    (hl : p.L < -1/(4*(1+2*p.q)^2)) : ¬p.field.upperFour := by
  rintro ⟨a,ha,hs,h⟩
  have hn := h.trans ((p.field.hyperbolic_count a).trans (p.large_count hp hq hl ha hs))
  norm_num at hn

end FourCycles.DoubleParams
