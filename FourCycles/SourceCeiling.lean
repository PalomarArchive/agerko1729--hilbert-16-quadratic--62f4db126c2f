module

public import FourCycles.SourceFloor

@[expose] public section

/-! # Upper bounds for the two weighted tests on the right (§11.3) -/

noncomputable section
open Set
namespace FourCycles.Saddle.SourceChecks
variable {p : Params} (s : Source p)
include s

theorem tail_large (hq : p.q < 1/3) {y : ℝ} (hy : 3-2*p.q < 2*p.q*y) : 3 < y := by
  apply (mul_lt_mul_iff_right₀ s.hq).mp
  linarith only [hq,hy]

theorem squared_F (hq : p.q < 1/3) (ha : p.A ≤ 1) {y : ℝ} (hy : 3-2*p.q < 2*p.q*y) :
    p.γ/2*(Saddle.K p y*y)^2 < p.θ/(2*p.k)*y^2+p.θ*p.A/(2*p.q) := by
  have hbig := tail_large s hq hy
  have hy' : 0 < y := by linarith
  have hq' := s.hq
  have hk := s.hk
  have hg := gamma_pos p s.hp
  have hθ := theta_pos p s.hp
  have hA := s.hp.1
  let u := p.A/((1+p.q)*y)
  have hu : 0 < u := by unfold u;positivity
  have he : u*((1+p.q)*y) = p.A := div_mul_cancel₀ _ (by positivity)
  have h₁ : y*u < p.A := by linarith only [mul_pos hu (mul_pos hq' hy'),he]
  have h₂ : p.k*u < y := by
    have hv : u < 1 := by linarith only [mul_lt_mul_of_pos_right hbig hu,h₁,ha]
    unfold Params.k
    linarith only [hv,hbig,mul_pos hq' hu]
  have h₃ : 2*y*u+p.k*u^2 < p.A/p.q := by
    have hb : 3*p.A < p.A/p.q := by rw [lt_div_iff₀ hq'];linarith only [mul_lt_mul_of_pos_right hq hA]
    linarith only [h₁,mul_lt_mul_of_pos_right h₂ hu,hb]
  have h₄ : (1-p.A)/p.q < y/p.k := by
    rw [div_lt_div_iff₀ hq' hk]
    linarith only [hy,show p.k=1-p.q from rfl,mul_pos hA hk]
  have hform : Saddle.K p y*y = -(y/p.k+u)+(1-p.A)/p.q := by
    unfold u Saddle.K
    field_simp
    ring
  have hK : 0 < -(Saddle.K p y*y) := by linarith only [hform,h₄,hu]
  have hK' : -(Saddle.K p y*y) ≤ y/p.k+u := by
    linarith only [hform,div_nonneg (sub_nonneg.mpr ha) hq'.le]
  have hbound : p.k*(Saddle.K p y*y)^2 < y^2/p.k+p.A/p.q := by
    have hv := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hK.le hK' 2) hk.le
    have hu' : p.k*(y/p.k+u)^2=y^2/p.k+2*y*u+p.k*u^2 := by field_simp;ring
    linarith only [hv,hu',h₃]
  have hγ : p.γ < p.θ*p.k := by
    rw [theta_eq,add_mul,div_mul_cancel₀ _ hk.ne']
    linarith only [mul_pos s.hp.2.1 hk]
  have heq : p.θ/(2*p.k)*y^2+p.θ*p.A/(2*p.q) = p.θ/2*(y^2/p.k+p.A/p.q) := by field_simp
  rw [heq]
  linarith only [mul_le_mul_of_nonneg_right hγ.le (sq_nonneg (Saddle.K p y*y)),mul_lt_mul_of_pos_left hbound hθ]

theorem energy_ceiling (hq : p.q < 1/3) (ha : p.A ≤ 1) {y : ℝ} (hy : 3-2*p.q < 2*p.q*y) :
    p.q*(1-2*p.q)*Ebar p y < y*K p.q p.A y (actual p) := by
  have hbig := tail_large s hq hy
  have hy' : 0 < y := by linarith
  have hq' := s.hq
  have hk := s.hk
  have hS : 0 < 1-2*p.q := by linarith
  have hS₀ : 1-p.q*2 ≠ 0 := by linarith
  have hθ := theta_pos p s.hp
  have he : y*K p.q p.A y (actual p)-p.q*(1-2*p.q)*Ebar p y =
      p.q*(1-2*p.q)*(p.θ/(2*p.k)*y^2+p.θ*p.A/(2*p.q)-p.γ/2*(Saddle.K p y*y)^2)+
      p.q*p.θ*(1-p.A)*y := by
    rw [Ebar_eq hy']
    unfold K actual
    dsimp
    field_simp
    ring
  have := sub_pos.mpr (squared_F s hq ha hy)
  rw [←sub_pos,he]
  positivity

theorem small_cube (hq : p.q < 1/3) (ha : p.A ≤ 1) {y : ℝ} (hy : 3-2*p.q < 2*p.q*y)
    (ht : 0 < T p.q p.A y (actual p)) (hx : 0 < X p.q p.A y (actual p)) :
    p.q*(1-2*p.q)*Ebar p y*X p.q p.A y (actual p)^2 < T p.q p.A y (actual p)^3 := by
  have hb := tail_large s hq hy
  have h₁ : 0 < y := by linarith
  have h₂ : p.A < y := by linarith
  have hd := del_right h₁ h₂
  have he := energy_ceiling s hq ha hy
  have h := (cone s hq).small_upper_sum ha hy h₂
  have hq' := s.hq
  let r := delta p.A y/y
  have hr : 0 < r := div_pos hd h₁
  have hz : 0 < Z p.q p.A y (actual p) := by unfold Z;positivity
  have hf : 0 < extra p.q p.A y := by unfold extra;positivity
  have heq : y*(3*L p.q p.A y (actual p)-2*Z p.q p.A y (actual p)) =
      3*r^2*T p.q p.A y (actual p)-2*r^3*X p.q p.A y (actual p) := by
    unfold L Z r
    field_simp
  have hlin : p.q*(1-2*p.q)*Ebar p y < 3*r^2*T p.q p.A y (actual p)-2*r^3*X p.q p.A y (actual p) := by
    linarith only [he,heq,mul_lt_mul_of_pos_left h h₁,mul_pos h₁ (mul_pos hf hz)]
  linarith only [mul_lt_mul_of_pos_right hlin (sq_pos_of_pos hx),
    mul_nonneg (sq_nonneg (T p.q p.A y (actual p)-r*X p.q p.A y (actual p)))
      (show 0 ≤ T p.q p.A y (actual p)+2*r*X p.q p.A y (actual p) by positivity)]

theorem middle_cube (hq : p.q < 1/3) (ha : p.A ∈ Ioo 1 ((1+p.q)/(1-p.q))) {y : ℝ}
    (hy : 2 < y) (hv : p.A < y) (ht : 0 < T p.q p.A y (actual p)) (hx : 0 < X p.q p.A y (actual p)) :
    Pbar p y*X p.q p.A y (actual p)^2 < T p.q p.A y (actual p)^3 := by
  have hy' := s.hp.1.trans hv
  let r := rho p.q p.A y
  have hr : 0 < r := by
    unfold r
    rw [rho_eq s hy']
    exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (neg_neg_of_pos s.hk) hy') (K_neg s hy' ha.1.le)
  have hl : Pbar p y < 3*r^2*T p.q p.A y (actual p)-2*r^3*X p.q p.A y (actual p) :=
    (P_bounds s hy' hv.ne' hq).2.trans_lt ((cone s hq).mid_upper_sum ha hy hv)
  linarith only [mul_lt_mul_of_pos_right hl (sq_pos_of_pos hx),
    mul_nonneg (sq_nonneg (T p.q p.A y (actual p)-r*X p.q p.A y (actual p)))
      (show 0 ≤ T p.q p.A y (actual p)+2*r*X p.q p.A y (actual p) by positivity)]

end FourCycles.Saddle.SourceChecks
