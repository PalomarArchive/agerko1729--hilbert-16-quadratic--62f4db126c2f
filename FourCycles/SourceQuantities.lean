module

public import FourCycles.SourceLocation
public import FourCycles.SourcePotential
public import FourCycles.LowerExclusion

@[expose] public section

/-! # The physical quantities represented by the polynomial tests (§11.3) -/

noncomputable section
open Set
namespace FourCycles.Saddle.SourceChecks
variable (p : Params)

def actual : Res := ⟨p.β,p.θ,-p.α⟩
def Wbar (y : ℝ) := W p y/S p y
def Ebar (y : ℝ) := energy p y*(y/S p y)^2
def weighted (y : ℝ) := p.q*p.k/2*((1+p.q)*(-F p y)*W p y+(1-2*p.q)*energy p y)
def Pbar (y : ℝ) := weighted p y*(y/S p y)^2

variable {p} (s : Source p)
include s

theorem cone (hq : p.q < 1/3) : Cone p.q p.A (actual p) := by
  refine ⟨⟨s.hq,hq⟩,s.hp.1,theta_pos p s.hp,s.hβ,neg_pos.mpr s.α,?_⟩
  have hn := s.N_upper
  have he : p.β*s.N = p.k*p.θ := by
    rw [s.N_eq,theta_eq,mul_add,mul_div_cancel₀ _ s.hk.ne']
  have hk : (1-p.p)*(p.k-p.p) = (p.k-p.q*p.A)/(1+p.A)^2 := by
    have := s.hp.1
    unfold Params.p Params.k
    field_simp
    ring
  rw [hk] at hn
  have h := mul_lt_mul_of_pos_left hn s.hβ
  rw [he,←mul_div_assoc,lt_div_iff₀ (sq_pos_of_pos (show 0 < 1+p.A by linarith [s.hp.1]))] at h
  unfold Params.k at h
  dsimp only [actual]
  linarith only [h]

theorem Wbar_eq {y : ℝ} (hy : 0 < y) (hn : y ≠ p.A) :
    Wbar p y = -p.γ*Saddle.K p y-p.θ+p.β/(1+y)+p.α/(y-p.A) := by
  have := S_pos p hy
  rw [Wbar,force p s.hp hy hn]
  unfold F J pole
  field_simp

omit s in
theorem Ebar_eq {y : ℝ} (hy : 0 < y) :
    Ebar p y = p.γ/2*(Saddle.K p y*y)^2-p.θ/(2*p.k)*y^2+
      (p.β+p.α-p.θ*(1-p.A))/(1-2*p.q)*y+(p.A*(p.β-p.θ)-p.α)/(2*p.q) := by
  have := S_pos p hy
  unfold Ebar energy F
  field_simp

theorem rho_eq {y : ℝ} (hy : 0 < y) : rho p.q p.A y = -p.k*y*Saddle.K p y := by
  have := s.hq
  have := s.hk
  unfold rho Inputs.G Inputs.n Inputs.k inputs Saddle.K
  field_simp
  unfold Params.k
  ring

theorem K_neg {y : ℝ} (hy : 0 < y) (ha : 1 ≤ p.A) : Saddle.K p y < 0 := by
  have := s.hq
  have := s.hk
  have := s.hp.1
  unfold Saddle.K
  exact sub_neg.mpr ((add_neg_of_neg_of_nonpos (div_neg_of_neg_of_pos neg_one_lt_zero s.hk)
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha) (by positivity))).trans (by positivity))

theorem P_eq {y : ℝ} (hy : 0 < y) (hn : y ≠ p.A) (hq : p.q < 1/3) :
    Pbar p y = P p.q p.A y (actual p)+3*p.q*p.γ/(4*p.k)*(rho p.q p.A y)^2 := by
  have hK : (inputs p.q p.A y).G = -p.q*(1+p.q)*p.k*y^2*Saddle.K p y := by
    have hr := rho_eq s hy
    have := s.hq
    unfold rho at hr
    rw [div_eq_iff (by positivity)] at hr
    linarith only [hr]
  have hW : Pbar p y = p.q*p.k/2*((1+p.q)*(-Saddle.K p y)*y^2*Wbar p y+(1-2*p.q)*Ebar p y) := by
    have := S_pos p hy
    unfold Pbar weighted F Wbar Ebar
    field_simp
  rw [hW,Wbar_eq s hy hn,Ebar_eq hy,rho_eq s hy]
  unfold P Inputs.P
  rw [hK]
  have := s.hq
  have := s.hk
  have h₁ : 0 < 1-2*p.q := by linarith
  have hS₀ : 1-p.q*2 ≠ 0 := by linarith
  unfold Inputs.f Inputs.E Inputs.D Inputs.L Inputs.M Inputs.k Inputs.s actual inputs delta
  dsimp
  field_simp
  unfold Params.k
  ring

theorem P_bounds {y : ℝ} (hy : 0 < y) (hn : y ≠ p.A) (hq : p.q < 1/3) :
    P p.q p.A y (actual p) ≤ Pbar p y ∧ Pbar p y ≤ P₁ p.q p.A y (actual p) := by
  have hk := s.hk
  have hq' := s.hq
  have hg := gamma_pos p s.hp
  rw [P_eq s hy hn hq]
  refine ⟨by exact le_add_of_nonneg_right (by positivity),?_⟩
  have he : 3*p.q*p.γ/(4*p.k) ≤ 3*p.q*p.θ/4 := by
    rw [theta_eq]
    have h := s.hp.2.1
    field_simp
    linarith only [mul_pos hk h]
  unfold P₁
  change _ ≤ _ + 3*p.q*p.θ*_/4
  linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg (rho p.q p.A y))]

omit s in
theorem J_eq {y : ℝ} (hy : 0 < y) (hn : y ≠ p.A) :
    (inputs p.q p.A y).J (actual p) = (delta p.A y)^2*CommonSource.G p y := by
  unfold Inputs.J Inputs.D Inputs.L Inputs.M Inputs.k actual inputs delta CommonSource.G CommonSource.r CommonSource.b
  dsimp
  field_simp
  unfold Params.k
  ring

omit s in
theorem Jd_eq {y : ℝ} (hy : 0 < y) (hn : y ≠ p.A) :
    (inputs p.q p.A y).Jd (actual p) = (delta p.A y)^3*CommonSource.Gd p y := by
  unfold Inputs.Jd Inputs.L Inputs.M actual inputs delta CommonSource.Gd CommonSource.rd CommonSource.bd
  dsimp
  field_simp
  ring

omit s in
theorem T_eq {y : ℝ} (hy : 0 < y) (hn : y ≠ p.A) :
    T p.q p.A y (actual p) = p.γ-slope p y := by
  rw [T,J_eq hy hn,CommonSource.slope_eq p hy hn]
  unfold CommonSource.U delta
  field_simp
  ring

theorem X_eq {y : ℝ} (hy : 0 < y) (hn : y ≠ p.A) :
    X p.q p.A y (actual p) = s.curvature y*S p y/y := by
  have hd := (s.slope_deriv hy hn).unique (CommonSource.slope_d p hy hn)
  have hc := mul_right_cancel₀ (heightD_ne p hy hn) hd
  have := S_pos p hy
  rw [X,Inputs.H,J_eq hy hn,Jd_eq hy hn,hc]
  unfold CommonSource.C2 CommonSource.U CommonSource.Ud heightD inputs delta
  dsimp
  field_simp

end FourCycles.Saddle.SourceChecks
