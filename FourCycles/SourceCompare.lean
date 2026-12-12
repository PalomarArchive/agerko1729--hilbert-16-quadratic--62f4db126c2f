module

public import FourCycles.SourceVariance

@[expose] public section

/-!
# Equal-slope comparison for F(A) ≤ 0 (§11.2)

The left variance estimate is uniform in the mark and only
requires one match. Thus no height-ratio test or polynomial
enumeration is needed in the nonpositive-primitive case.
-/
noncomputable section
open Set
namespace FourCycles.Saddle.Source

variable {p : Params} (s : Source p)
def chi (p : Params) (x : ℝ) := (3*x-2)/(x-p.k)

theorem chi_bound {x : ℝ} (hx : x ∈ Ioo (2/3) 1) (hq : 1/3 ≤ p.q) :
    0 < chi p x ∧ chi p x ≤ 3 := by
  have hk : p.k ≤ 2/3 := by unfold Params.k; linarith
  have hh := sub_pos.mpr (hk.trans_lt hx.1)
  exact ⟨div_pos (by linarith [hx.1]) hh,(div_le_iff₀ hh).mpr (by linarith)⟩

include s
theorem pole_chi {x : ℝ} (hx : x ∈ Ioo (2/3) 1) (hq : 1/3 ≤ p.q) (hu : 1-2*p.q ≤ p.p) :
    chi p x*(M p x)^2 ≤ f p x*f₂ p x := by
  have hk : p.k ≤ 2/3 := by unfold Params.k; linarith
  have hh := sub_pos.mpr (hk.trans_lt hx.1)
  have hv := sub_pos.mpr (s.upper.trans hx.1)
  have hx' : x ∈ Ioo 0 1 := ⟨by linarith [hx.1],hx.2⟩
  have hd := s.D_pos hx'
  have hR := R_pos hx'
  have he : (x-p.k)*(x-p.p) = D p x-R x := by unfold D R Params.k; ring
  have h₁ : 0 ≤ 3*p.q-1 := by linarith
  have h₂ : 0 ≤ (3*p.q-1)*D p x-(p.q-p.p)*(x-p.k)*(x-p.p) := by
    by_cases h : p.q ≤ p.p
    · linarith only [mul_nonneg h₁ hd.le,mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr h) (mul_pos hh hv).le]
    have h' := mul_le_mul_of_nonneg_right (show p.q-p.p ≤ 3*p.q-1 by linarith) hd.le
    linarith only [h',congrArg (fun u => (p.q-p.p)*u) he,
      mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) hR.le]
  have heq : (f p x*f₂ p x-chi p x*(M p x)^2)*((x-p.k)*(D p x)^2) =
      (M p x)^2*R x*((3*p.q-1)*D p x-(p.q-p.p)*(x-p.k)*(x-p.p)) := by
    have hc : (x-p.k)*chi p x = 3*x-2 := mul_div_cancel₀ _ hh.ne'
    have h₃ := s.pole_product hx' (s.upper.trans hx.1).ne'
    have h₄ : 3*p.k=3-3*p.q := by unfold Params.k; ring
    linear_combination (x-p.k)*h₃ - (M p x)^2*(D p x)^2*hc -
      (M p x)^2*(3*p.q-1)*D p x*he - (M p x)^2*(D p x)^2*h₄
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ (mul_pos hh (sq_pos_of_pos hd))
  rw [heq]
  positivity

theorem W₀_eq {y : ℝ} (hy : 0 < y) :
    s.W₀ y = p.β*(1-z y)-p.C+p.t^2*((1+p.q)*(p.A-1)/y+p.q*p.A/y^2) := by
  unfold W₀ U Shape.P
  have h := s.level
  rw [theta_eq] at h
  have := s.hk
  have := s.hq
  unfold K Params.γ at *
  field_simp at *
  linear_combination -y^2*h

theorem large_bound {y : ℝ} (hy : 2 < y) (hq : 1/3 ≤ p.q) :
    g p (z y)*(z y-p.k)*s.W₀ y < p.β*s.Z (z y) := by
  let x := z y
  have hy' : 0 < y := by linarith
  have hx : x ∈ Ioo (2/3) 1 := ⟨(lt_div_iff₀ (by linarith)).mpr (by linarith),(z_mem hy').2⟩
  have hk : p.k ≤ 2/3 := by unfold Params.k; linarith
  have hh := sub_pos.mpr (hk.trans_lt hx.1)
  have hg := (s.right_pole ⟨s.upper.trans hx.1,hx.2⟩).1
  have h₁ : (1+p.q)*(p.A-1)/y < (1+p.q)/2 := by
    apply (div_lt_iff₀ hy').mpr
    linarith only [mul_lt_mul_of_pos_left (show p.A-1 < y/2 by linarith [s.small])
      (show 0 < 1+p.q by linarith [s.hq])]
  have h₂ : p.q*p.A/y^2 < p.q/2 := by
    apply (div_lt_iff₀ (sq_pos_of_pos hy')).mpr
    linarith only [mul_lt_mul_of_pos_left (show p.A < y^2/2 by nlinarith [s.small]) s.hq]
  have ht := sq_pos_of_pos (t_pos p s.hp)
  have hw : s.W₀ y < p.β*(1-x)+p.t^2*(1+p.q) := by
    rw [s.W₀_eq hy']
    linarith only [mul_lt_mul_of_pos_left h₁ ht,mul_lt_mul_of_pos_left h₂ ht,ht,s.hp.2.1]
  have hv : p.t^2*(1+p.q)*(x-p.k) < p.γ := by
    unfold Params.γ
    have h : x-p.k < p.q := by unfold Params.k; linarith [hx.2]
    linarith only [mul_lt_mul_of_pos_left h (mul_pos ht (show 0 < 1+p.q by linarith [s.hq]))]
  have hz : (x-p.k)*s.W₀ y < -p.β*Y p (p.f s.w.b) x := by
    have he : p.f s.w.b*p.k = s.N := div_mul_cancel₀ _ s.hk.ne'
    unfold Y
    rw [he]
    linarith only [mul_lt_mul_of_pos_left hw hh,hv,mul_pos s.hk s.hp.2.1,s.N_eq]
  rw [s.coeff_eq]
  change g p x*(x-p.k)*s.W₀ y < p.β*(-g p x*Y p (p.f s.w.b) x)
  linarith only [mul_lt_mul_of_pos_left hz hg]

theorem right_product {y : ℝ} (hy : p.A < y) (hq : 1/3 ≤ p.q)
    (hu : 1-2*p.q ≤ p.p) (hw : 0 < W p y) (h₁ : slope p y ≤ p.γ)
    (h₂ : 0 < s.curvature y) :
    W p y*s.curvature y < 3*(p.γ-slope p y)^2 := by
  let x := z y
  have hy' := s.hp.1.trans hy
  have hlarge := (s.right hy h₁ h₂.le).2
  have hx : x ∈ Ioo (2/3) 1 :=
    ⟨(lt_div_iff₀ (by linarith)).mpr (by linarith),(z_mem hy').2⟩
  have hk : p.k ≤ 2/3 := by unfold Params.k; linarith
  have hh := sub_pos.mpr (hk.trans_lt hx.1)
  have hZ : 0 < s.Z x := by
    rw [s.slope_eq hy' hy.ne'] at h₁
    have ht := s.M_right ⟨s.upper.trans hx.1,hx.2⟩
    apply pos_of_mul_pos_right _ s.hβ.le
    unfold Q at h₁
    linarith only [h₁,mul_neg_of_neg_of_pos s.α ht]
  obtain ⟨hg,hf,_⟩ := s.right_pole ⟨s.upper.trans hx.1,hx.2⟩
  have hv : -p.α*f p x < s.W₀ y := by
    rw [s.W_norm hy' hy.ne'] at hw
    linarith only [pos_of_mul_pos_right hw (S_pos p hy').le]
  have hv' := (mul_pos (neg_pos.mpr s.α) hf).trans hv
  obtain ⟨hχ,hχ'⟩ := chi_bound hx hq
  have he : chi p x*(x-p.k) = 3*x-2 := div_mul_cancel₀ _ hh.ne'
  have h₃ := s.log_bound (z_mem hy') (s.upper.trans hx.1).ne' hZ
  have h₄ : s.U₂ x < g p x*chi p x*(x-p.k)*s.Z x := by
    rw [mul_assoc (g p x) (chi p x) (x-p.k),he]
    unfold U₂
    linarith only [mul_lt_mul_of_pos_left h₃ hg]
  have h₅ : s.W₀ y*(p.β*s.U₂ x) < chi p x*(p.β*s.Z x)^2 := by
    linarith only [mul_lt_mul_of_pos_left h₄ (mul_pos hv' s.hβ),
      mul_lt_mul_of_pos_right (s.large_bound hlarge hq) (mul_pos hχ (mul_pos s.hβ hZ))]
  have h₆ : chi p x*(-p.α*M p x)^2 ≤ (-p.α*f p x)*(-p.α*f₂ p x) := by
    linarith only [mul_le_mul_of_nonneg_left (s.pole_chi hx hq hu) (sq_nonneg p.α)]
  have h₇ := cauchy_sub hv (mul_pos (neg_pos.mpr s.α) hf) hχ.le h₅ h₆
  rw [s.slope_eq hy' hy.ne',s.product_norm hy' hy.ne']
  change (s.W₀ y+p.α*f p x)*(p.β*s.U₂ x+p.α*f₂ p x) < 3*(p.γ-(p.γ-p.β*s.Z x-p.α*M p x))^2
  linarith only [h₇,mul_le_mul_of_nonneg_right hχ' (sq_nonneg (p.β*s.Z x+p.α*M p x))]

theorem equal_slope {l n : ℝ} (hm : matched p) (hq : 1/3 ≤ p.q)
    (hA : p.k/(1+p.q) ≤ p.A) (hl : l ∈ Ioo 0 p.A) (hn : p.A < n)
    (hw : 0 < W p n) (he : slope p n = slope p l) :
    W p n*s.curvature n < W p l*s.curvature l := by
  have hp := p.saddleRange_of_cases (.inl s.hp)
  have hu : 1-2*p.q ≤ p.p := by
    have ht := (div_le_iff₀ (show 0 < 1+p.q by linarith)).mp hA
    rw [Params.p,le_div_iff₀ (show 0 < 1+p.A by linarith [s.hp.1])]
    unfold Params.k at ht
    linarith only [ht,mul_nonneg (show 0 ≤ 3*p.q-1 by linarith)
      (show 0 ≤ 1+p.A by linarith [s.hp.1])]
  have hK : K p l ≤ 0 := by
    have h := height_pos p hp hl.1 hl.2.ne
    rw [height_eq p (by linarith : p.q ≠ -1)] at h
    have h' := One.initial_nonpos hp s.hq s.hk hA
    apply nonpos_of_mul_nonpos_right _ (S_pos p hl.1)
    change F p l ≤ 0
    linarith only [h,h']
  have hleft := s.left_mixed hl hq hm hK
  rcases le_or_gt (s.curvature n) 0 with h | h
  · linarith only [hleft,mul_nonpos_of_nonneg_of_nonpos hw.le h,sq_nonneg (p.γ-slope p l)]
  have hright := s.right_product hn hq hu hw (he.trans_lt (s.left hl).1).le h
  rw [he] at hright
  exact hright.trans hleft

end FourCycles.Saddle.Source
