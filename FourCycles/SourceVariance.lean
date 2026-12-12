module

public import FourCycles.SourcePairBound

@[expose] public section

/-!
# A variance estimate on the left (§11.2)

In the smooth component separate the profile that peaks at the
section. The remaining J component and the pole have different
logarithmic slopes. Their variance compensates the possible deficit
in the pole curvature when p > q.
-/
noncomputable section
open Set
namespace FourCycles.Saddle.Source

def Y (p : Params) (a x : ℝ) := (p.k-x)*(1-x)-a*p.k
def V (p : Params) (a x : ℝ) :=
  (2*(1-x)+R x/(p.p-x))*Y p a x+R x*(2*x-1-p.k)
def T (p : Params) (x : ℝ) := D p x/(p.p-x)
def L (p : Params) (x : ℝ) :=
  3*(T p x)^2+(3*p.q-1)*T p x+(p.q-p.p)*R x/(p.p-x)

variable {p : Params} (s : Source p)
include s

theorem coeff_eq (x : ℝ) : s.Z x = -g p x*Y p (p.f s.w.b) x := by
  rw [s.Z_eq]
  unfold Y Params.f
  rw [div_mul_cancel₀ _ s.hk.ne']
  unfold Shape.c
  ring

theorem coeff_curv {x : ℝ} (hx : x ∈ Ioo 0 p.p) :
    s.U₂ x = (g p x)^2*V p (p.f s.w.b) x := by
  have := sub_ne_zero.mpr hx.2.ne
  have := sub_ne_zero.mpr hx.2.ne'
  unfold V Y Params.f
  rw [div_mul_cancel₀ _ s.hk.ne']
  unfold U₂ g Zd H Hd rd ratio R Shape.c
  field_simp
  ring

theorem pole_coeff {x : ℝ} (hx : x ∈ Ioo 0 p.p) :
    M p x = -g p x*f p x*T p x ∧ f₂ p x = (g p x)^2*f p x*L p x := by
  have hh := s.D_pos ⟨hx.1,hx.2.trans s.one⟩
  have := sub_ne_zero.mpr hx.2.ne
  have := sub_ne_zero.mpr hx.2.ne'
  have := (sub_pos.mpr (hx.2.trans s.one)).ne'
  have := hx.1.ne'
  constructor
  · unfold M g f T
    field_simp
    ring
  unfold f₂ g f L T Md M R
  field_simp
  unfold D Params.k
  ring

theorem section_peak {x : ℝ} (hx : x ∈ Ioo 0 p.p) (hq : 1/3 ≤ p.q) :
    0 < 1-p.f p.p-x ∧ 0 < Y p (p.f p.p) x ∧
      3*(Y p (p.f p.p) x)^2 < (1-p.f p.p-x)*V p (p.f p.p) x := by
  let c := 1+p.k-p.p
  have hu := sub_pos.mpr hx.2
  have hc : 1 < c := by unfold c; linarith only [s.below,s.b_lt]
  have hv := sub_pos.mpr ((hx.2.trans s.one).trans hc)
  have hk := sub_pos.mpr ((hx.2.trans s.below).trans s.b_lt)
  have he : Y p (p.f p.p) x = (p.p-x)*(c-x) := by
    unfold Y Params.f c
    rw [div_mul_cancel₀ _ s.hk.ne']
    ring
  have hy : 0 < Y p (p.f p.p) x := by rw [he]; exact mul_pos hu hv
  have h₂ : Y p (p.f p.p) x < (p.k-x)*(1-p.f p.p-x) := by
    unfold Y
    linarith only [mul_pos s.f_pos hx.1]
  have hp := pos_of_mul_pos_right (hy.trans h₂) hk.le
  have he' : V p (p.f p.p) x = (1-x)*(2*c-3*x)*(p.p-x) := by
    unfold V
    rw [he]
    unfold R c
    field_simp
    ring
  have h₃ : 3*(p.k-x)*(c-x) < (1-x)*(2*c-3*x) := by
    have ht : 0 ≤ 2-3*p.k := by unfold Params.k; linarith
    linarith only [mul_nonneg ht hv.le,mul_pos hx.1 (sub_pos.mpr hc)]
  refine ⟨hp,hy,?_⟩
  rw [he,he']
  rw [he] at h₂
  linarith only [mul_lt_mul_of_pos_right h₂ (mul_pos hu hv),
    mul_lt_mul_of_pos_right h₃ (mul_pos hu hp)]

omit s in
theorem J_coeff {x : ℝ} (hx : x ∈ Ioo 0 p.p) :
    V p 0 x = (1-x)*(3*(p.k-x)^2+(3*p.q-1)*(p.k-x)+R x/(p.p-x)*(p.k-p.p)) ∧
    T p x - (p.k-x) = R x/(p.p-x) := by
  have := sub_ne_zero.mpr hx.2.ne'
  unfold V Y R T D
  constructor <;> field_simp <;> unfold Params.k <;> ring

/-- The two logarithmic slopes differ by exactly R/(p-x). -/
theorem variance {x a b : ℝ} (hx : x ∈ Ioo 0 p.p) (hq : 1/3 ≤ p.q)
    (ha : 0 < a) (hb : 0 < b) (hsize : b*p.k*(p.p-x) ≤ a*(p.k-p.p)) :
    3*(a*(p.k-x)+b*T p x)^2 <
      (a+b)*(a*(3*(p.k-x)^2+(3*p.q-1)*(p.k-x)+R x/(p.p-x)*(p.k-p.p))+b*L p x) := by
  let t := R x/(p.p-x)
  have hu := sub_pos.mpr hx.2
  have ht : 0 < t := div_pos (R_pos ⟨hx.1,hx.2.trans s.one⟩) hu
  have hk : p.k ≤ 2/3 := by unfold Params.k; linarith
  have h₁ : p.k*(p.p-x)+(p.k-p.p) < 3*(1-x) := by
    have hp := s.upper
    have hv := hx.1
    linarith only [mul_le_mul_of_nonneg_right hk hu.le,hk,hp,hx.2,hv]
  have h₂ : (a+b)*p.k*x < 3*a*t := by
    apply (mul_lt_mul_iff_left₀ hu).mp
    have he : t*(p.p-x)=R x := div_mul_cancel₀ _ hu.ne'
    unfold R at he
    linarith only [mul_lt_mul_of_pos_left h₁ (mul_pos ha hx.1),
      mul_le_mul_of_nonneg_right hsize hx.1.le,congrArg (fun u => a*u) he]
  have h₃ : p.p-p.q < p.k*p.p := by
    rw [Params.k]
    linarith only [mul_pos s.hq (sub_pos.mpr s.one)]
  have h₄ : 0 < 3*a*b*t+(a+b)*(a*(p.k-p.p)+b*(p.q-p.p)) := by
    linarith only [mul_lt_mul_of_pos_right h₂ hb,mul_le_mul_of_nonneg_left hsize (add_pos ha hb).le,
      mul_lt_mul_of_pos_right h₃ (mul_pos (add_pos ha hb) hb)]
  have h₅ := sub_pos.mpr ((hx.2.trans s.below).trans s.b_lt)
  have he : T p x = p.k-x+t := by linarith only [(J_coeff hx).2]
  have h₆ : 0 ≤ (3*p.q-1)*(a*(p.k-x)+b*(p.k-x+t)) := by
    have hq' : 0 ≤ 3*p.q-1 := by linarith
    positivity
  unfold L
  rw [he,show (p.q-p.p)*R x/(p.p-x) = (p.q-p.p)*t by unfold t; ring]
  change 3*(a*(p.k-x)+b*(p.k-x+t))^2 <
    (a+b)*(a*(3*(p.k-x)^2+(3*p.q-1)*(p.k-x)+t*(p.k-p.p))+
      b*(3*(p.k-x+t)^2+(3*p.q-1)*(p.k-x+t)+(p.q-p.p)*t))
  linarith only [mul_pos ht h₄,mul_nonneg (add_pos ha hb).le h₆]

theorem mixture {x : ℝ} (hx : x ∈ Ioo 0 p.p) (hq : 1/3 ≤ p.q) (hm : matched p) :
    3*(p.β*s.Z x+p.α*M p x)^2 <
      (p.β*s.U x+p.α*f p x)*(p.β*s.U₂ x+p.α*f₂ p x) := by
  let w := weight p
  let a := (p.β-w)*(1-x)
  let b := p.α*f p x
  have hh := sub_pos.mpr (hx.2.trans s.one)
  have hw := s.weight_pos
  have ha : 0 < a := mul_pos (sub_pos.mpr s.weight_lt) hh
  have hb : 0 < b := mul_pos_of_neg_of_neg s.α (s.left_pole hx).2.1
  have hs : b*p.k*(p.p-x) ≤ a*(p.k-p.p) := by
    unfold b f a
    have he : (1-p.p)*(1-x)/(x-p.p)*(p.p-x) = -(1-p.p)*(1-x) := by
      have := sub_ne_zero.mpr hx.2.ne
      field_simp
      ring
    linarith only [congrArg (fun z => p.α*p.k*z) he,
      mul_lt_mul_of_pos_right (s.pole_size hm hq) hh]
  have hv := s.variance hx hq ha hb hs
  have h₁ : 3*(a*(p.k-x)+b*T p x)^2 <
      (a+b)*((p.β-w)*V p 0 x+b*L p x) := by
    rw [(J_coeff hx).1]
    unfold a at hv ⊢
    linarith only [hv]
  obtain ⟨h₀,_,ht⟩ := s.section_peak hx hq
  have h₂ : 3*(w*Y p (p.f p.p) x)^2 ≤ w*(1-p.f p.p-x)*(w*V p (p.f p.p) x) := by
    linarith only [mul_lt_mul_of_pos_left ht (sq_pos_of_pos hw)]
  have h₃ := cauchy_lt (add_pos ha hb) (mul_pos hw h₀) (by norm_num : (0:ℝ) ≤ 3) h₁ h₂
  have he : w*p.f p.p = p.β*p.f s.w.b := s.weight_eq.trans s.level.symm
  have hU : a+b+w*(1-p.f p.p-x) = p.β*s.U x+p.α*f p x := by
    unfold a b U Shape.P
    linarith only [he]
  have hY : a*(p.k-x)+b*T p x+w*Y p (p.f p.p) x = p.β*Y p (p.f s.w.b) x+b*T p x := by
    unfold a Y
    linarith only [congrArg (fun c => p.k*c) he]
  have hV : (p.β-w)*V p 0 x+b*L p x+w*V p (p.f p.p) x = p.β*V p (p.f s.w.b) x+b*L p x := by
    unfold V Y
    linarith only [congrArg (fun c => (2*(1-x)+R x/(p.p-x))*p.k*c) he]
  change 3*(a*(p.k-x)+b*T p x+w*Y p (p.f p.p) x)^2 <
      (a+b+w*(1-p.f p.p-x))*((p.β-w)*V p 0 x+b*L p x+w*V p (p.f p.p) x) at h₃
  rw [hU,hY,hV] at h₃
  rw [s.coeff_eq,s.coeff_curv hx,(s.pole_coeff hx).1,(s.pole_coeff hx).2]
  unfold b at h₃
  linarith only [mul_lt_mul_of_pos_left h₃ (sq_pos_of_ne_zero (s.left_pole hx).1.ne)]

theorem left_mixed {y : ℝ} (hy : y ∈ Ioo 0 p.A) (hq : 1/3 ≤ p.q)
    (hm : matched p) (hK : K p y ≤ 0) :
    3*(p.γ-slope p y)^2 < W p y*s.curvature y := by
  let x := z y
  have hx : x ∈ Ioo 0 p.p := ⟨(z_mem hy.1).1,z_order hy.1 hy.2⟩
  have hh := s.mixture hx hq hm
  have ht := mul_nonpos_of_nonneg_of_nonpos (gamma_pos p s.hp).le hK
  have hv := add_pos (mul_pos s.hβ (s.left_smooth hx hq).2.2.1)
    (mul_pos_of_neg_of_neg s.α (s.left_pole hx).2.2)
  rw [s.slope_eq hy.1 hy.2.ne,s.product_norm hy.1 hy.2.ne]
  change 3*(p.γ-(p.γ-p.β*s.Z x-p.α*M p x))^2 <
    (p.β*s.U x-p.γ*K p y+p.α*f p x)*(p.β*s.U₂ x+p.α*f₂ p x)
  linarith only [hh,mul_nonpos_of_nonpos_of_nonneg ht hv.le]

end FourCycles.Saddle.Source
