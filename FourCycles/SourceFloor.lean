module

public import FourCycles.SourceQuantities

@[expose] public section

/-! # Lower bound for the primitive at every left position (§11.3) -/

noncomputable section
open Set
namespace FourCycles.Saddle.SourceChecks
variable {p : Params} (s : Source p)
include s

theorem base_pos (hq : p.q < 1/3) : 0 < P₀ p.q p.A (actual p) := by
  have := s.hp.1
  have := sub_pos.mpr s.β
  have := neg_pos.mpr s.α
  have : 0 < 1-2*p.q := by linarith
  unfold P₀ actual
  dsimp
  positivity

theorem source_lower (ha : p.A ≤ 1) {y : ℝ} (hy : 3 < y) (hw : 0 < W p y) :
    p.C+p.γ*(1-p.A)/p.q-p.γ/(2*(1+p.q)) < p.β+p.α := by
  have hp : p.A < y := by linarith
  have hy' := s.hp.1.trans hp
  have hq := s.hq
  have hk := s.hk
  have hg := gamma_pos p s.hp
  have hb : 0 < Wbar p y := div_pos hw (S_pos p hy')
  have hW : (1+y)*Wbar p y = p.β+p.α*(1+y)/(y-p.A)-
      (p.C*(1+y)+p.γ*(1-p.A)/p.q*(1+1/y)-p.γ/(1+p.q)*(p.A*(1+y)/y^2)) := by
    rw [Wbar_eq s hy' hp.ne',theta_eq]
    unfold Saddle.K
    field_simp
    ring
  have h₁ : p.α*(1+y)/(y-p.A) ≤ p.α := by
    rw [div_le_iff₀ (sub_pos.mpr hp)]
    exact mul_le_mul_of_nonpos_left (by linarith [s.hp.1]) s.α.le
  have h₂ : p.A*(1+y)/y^2 ≤ 1/2 := by
    rw [div_le_iff₀ (sq_pos_of_pos hy')]
    linarith only [mul_le_mul_of_nonneg_right ha (show 0 ≤ 1+y by linarith),hy,
      mul_pos (sub_pos.mpr hy) hy']
  have h₃ : 0 ≤ p.γ*(1-p.A)/p.q := by positivity
  rw [show p.γ/(2*(1+p.q)) = p.γ/(1+p.q)*(1/2) by field_simp]
  linarith only [hW,h₁,mul_pos (show 0 < 1+y by linarith) hb,mul_pos s.hp.2.1 hy',
    mul_nonneg h₃ (one_div_pos.mpr hy').le,mul_le_mul_of_nonneg_left h₂ (show 0 ≤ p.γ/(1+p.q) by positivity)]

theorem energy_floor (hq : p.q < 1/3) (ha : p.A ≤ 1) {y x : ℝ} (hy : 3 < y) (hw : 0 < W p y)
    (hx : x ∈ Ioc 0 p.A) :
    P₀ p.q p.A (actual p) < p.q*(1-2*p.q)*Ebar p x := by
  have ht := source_lower s ha hy hw
  have hq' := s.hq
  have hk := s.hk
  have hg := gamma_pos p s.hp
  have hC := s.hp.2.1
  have hx' := hx.1
  have hS : 0 < 1-2*p.q := by linarith
  have hS₀ : 1-p.q*2 ≠ 0 := by linarith
  have hSk : p.k ≤ 2*(1-2*p.q) := by unfold Params.k;linarith
  have hS' : 1-2*p.q ≤ p.k := by unfold Params.k;linarith
  have ha' := s.hp.1
  have h₁ : 0 ≤ p.A-(1-2*p.q)*x/(2*p.k) := by
    rw [sub_nonneg,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hS' hx'.le,mul_le_mul_of_nonneg_left hx.2 hk.le,mul_pos hk ha']
  have h₂ : 0 ≤ (1-2*p.q)*p.A/(p.k*x)-1/2 := by
    rw [sub_nonneg,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hSk ha'.le,mul_le_mul_of_nonneg_left hx.2 hk.le]
  let f := p.β+p.α-(p.C+p.γ*(1-p.A)/p.q-p.γ/(2*(1+p.q)))
  have hf : 0 < f := sub_pos.mpr ht
  have he : p.q*(1-2*p.q)*Ebar p x-P₀ p.q p.A (actual p) =
      p.q*x*(f+p.C*(p.A-(1-2*p.q)*x/(2*p.k))+
        p.γ/(1+p.q)*((1-2*p.q)*p.A/(p.k*x)-1/2)+
        (1-2*p.q)*p.γ*x/2*(Saddle.K p x+1/p.k)^2) := by
    rw [Ebar_eq hx']
    unfold P₀ actual f
    dsimp
    rw [theta_eq]
    unfold Saddle.K
    field_simp
    unfold Params.k
    ring
  rw [←sub_pos,he]
  positivity

omit s in
theorem energy_positive {y : ℝ} (he : 0 < Ebar p y) : 0 < energy p y :=
  pos_of_mul_pos_left he (sq_nonneg _)

theorem middle_energy (hq : p.q < 1/3) (ha : 1 ≤ p.A) (hm : matched p) : 0 < energy p p.A := by
  have hg := gamma_pos p s.hp
  have hθ := theta_pos p s.hp
  have hk := s.hk
  have hq' := s.hq
  have hA := s.hp.1
  have hβ := s.hβ
  have hS : 0 < 1-2*p.q := by linarith
  have hS₀ : 1-p.q*2 ≠ 0 := by linarith
  have hv : p.θ*p.k*(1+p.A)^2 < p.β*(p.k-p.q*p.A) := (cone s hq).max
  have hr := (lt_div_iff₀ hq').mp s.radius
  have h₁ : 2*p.θ < p.β := by
    apply (mul_lt_mul_iff_left₀ hk).mp
    linarith only [hv,mul_pos (mul_pos hβ hq') hA,
      mul_lt_mul_of_pos_left (show 2 < (1+p.A)^2 by nlinarith only [ha]) (mul_pos hθ hk)]
  have h₂ : p.θ/(2*p.k)*p.A^2 < (p.A*(p.β-p.θ)-p.α)/(2*p.q) := by
    rw [div_mul_eq_mul_div,div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_lt_mul_of_pos_left hr (mul_pos hA hθ),mul_lt_mul_of_pos_left h₁ (mul_pos hA hk),
      mul_neg_of_pos_of_neg hk s.α]
  have h₃ : 0 < p.β+p.α-p.θ*(1-p.A) := by
    linarith only [(source_test p s.hp s.α.le hm).2,mul_nonpos_of_nonneg_of_nonpos hθ.le (sub_nonpos.mpr ha)]
  apply energy_positive
  rw [Ebar_eq hA]
  linarith only [h₂,mul_pos (div_pos h₃ hS) hA,mul_nonneg (show 0 ≤ p.γ/2 by positivity) (sq_nonneg (Saddle.K p p.A*p.A))]

end FourCycles.Saddle.SourceChecks
