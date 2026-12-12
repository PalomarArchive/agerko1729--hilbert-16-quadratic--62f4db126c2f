module

public import FourCycles.SourceScales

@[expose] public section

/-!
# The pole contribution to an equal-slope pair (§11.2)

The exterior deficit splits into a positive smooth part and a
positive pole part. The two reciprocal-coordinate estimates
bound its size from below.
-/
noncomputable section
open Set
namespace FourCycles.Saddle.Source

def portion (p : Params) (l : ℝ) := l/p.A
def gapL (p : Params) (l : ℝ) := 1-portion p l
def coefL (p : Params) (l : ℝ) := p.β*((p.k-p.q*l)/(1+l)^2)-n p
def smoothL (p : Params) (l : ℝ) := l^2*coefL p l/((1+l)*(p.A-l))
def poleL (p : Params) (l : ℝ) := l^2*(p.k*p.A+p.q*l)/((1+l)*(p.A-l)^3)

variable {p : Params} (s : Source p) {l : ℝ}
include s in
theorem deficit_left (hl : l ∈ Ioo 0 p.A) : deficit p l = smoothL p l-p.α*poleL p l := by
  have hk := s.hk
  have h₁ := hl.1
  have h₂ := (sub_pos.mpr hl.2).ne'
  have h₃ := (sub_neg.mpr hl.2).ne
  have hs := S_pos p hl.1
  unfold deficit smoothL poleL coefL slope regularD Sd Jd poleD heightD n
  rw [theta_eq]
  field_simp
  ring

namespace Counterpair
variable {s} {y : ℝ} (h : s.Counterpair l y)
include h

theorem u_pos : 0 < portion p l := div_pos h.low.1 s.hp.1
theorem u_one : portion p l < 1 := (div_lt_one s.hp.1).mpr h.low.2
theorem gap_pos : 0 < gapL p l := sub_pos.mpr h.u_one
theorem section_mul : portion p l*p.A = l := div_mul_cancel₀ _ (h.low.1.trans h.low.2).ne'
theorem gap_mul : gapL p l*p.A = p.A-l := by unfold gapL;linarith only [h.section_mul]

theorem distance : p.q*gapL p l < portion p l := by
  have hK := pos_of_mul_pos_right h.section_bound.1 (S_pos p h.low.1).le
  have ha := s.hp.1
  have hk := s.hk
  have hl := h.low.1
  have hq := s.hq
  have hv : p.A/((1+p.q)*l^2) < 1/(p.q*l) := by
    unfold K at hK
    have hh := (div_lt_div_iff_of_pos_right (mul_pos hq hl)).mpr (show 1-p.A < 1 by linarith)
    linarith only [hK,hh,div_neg_of_neg_of_pos neg_one_lt_zero hk]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hv
  apply (mul_lt_mul_iff_left₀ ha).mp
  rw [mul_assoc,h.gap_mul,h.section_mul]
  apply (mul_lt_mul_iff_left₀ hl).mp
  linarith only [hv]

theorem portion_large : 1/4 < portion p l := by
  have hh := (mul_le_mul_of_nonneg_right h.q h.gap_pos.le).trans_lt h.distance
  unfold gapL at hh
  linarith only [hh]

theorem pole_form : poleL p l*((1+l)*(gapL p l)^3) =
    (portion p l)^2*(p.k+p.q*portion p l) := by
  have := h.low.1
  have := s.hp.1
  have := (sub_pos.mpr h.low.2).ne'
  unfold poleL gapL portion
  field_simp

theorem pole_lower : 9/10*p.q^2 < poleL p l := by
  have hv : gapL p l < p.k+p.q*portion p l := by
    have := h.distance
    unfold gapL Params.k at *
    linarith
  have h₁ := pow_le_pow_left₀ (mul_pos s.hq h.gap_pos).le h.distance.le 2
  have h₂ : 9/10*(1+l) < 1 := by linarith only [h.low.2,h.tinyA.2]
  have hgap := pow_pos h.gap_pos 3
  apply (mul_lt_mul_iff_left₀ (mul_pos (show 0 < 1+l by linarith [h.low.1]) hgap)).mp
  rw [h.pole_form]
  linarith only [mul_lt_mul_of_pos_right h₂ (mul_pos (sq_pos_of_pos s.hq) hgap),
    mul_le_mul_of_nonneg_right h₁ h.gap_pos.le,mul_lt_mul_of_pos_left hv (sq_pos_of_pos h.u_pos)]

theorem b₂_bound : b₂ p (1/y) ≤ (10/9)*p.q := by
  have h₁ : p.A*(1/y) ≤ 1/100 := by
    linarith only [mul_lt_mul_of_pos_left h.xsmall s.hp.1,h.tinyA.2]
  have h₂ : (99/100)^2 ≤ (1-p.A*(1/y))^2 := pow_le_pow_left₀ (by norm_num) (by linarith only [h₁]) 2
  have h₃ := mul_le_mul_of_nonneg_left h₁ s.hk.le
  unfold b₂
  rw [div_le_iff₀ (sq_pos_of_pos (sub_pos.mpr h.pole_pos))]
  have hk : p.k ≤ 2*p.q := by unfold Params.k;linarith only [h.q]
  linarith only [mul_le_mul_of_nonneg_left h₂ s.hq.le,hk,h₃,s.hq]

theorem ratio_bounded : s.rho y*(p.q+5/4*(1/y)) ≤ p.q := by
  let x := 1/y
  have hx : 0 < x := h.x_pos
  have hq := s.hq
  have hr := h.rpos
  have h₁ : s.rho y*p.q ≤ b₁ p x := by
    linarith only [h.ratio_bound,mul_lt_mul_of_pos_left h.den_gt (mul_pos hr hq)]
  have h₂ : b₁ p x*(p.q+5/4*x) ≤ p.q^2 := by
    unfold b₁
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have hn : 0 ≤ p.k+2*p.q-5/4 := by unfold Params.k;linarith only [h.q]
    linarith only [mul_nonneg hn (mul_pos hx hq).le,mul_nonneg s.hk.le (sq_nonneg x),sq_nonneg (p.q*x)]
  apply (mul_le_mul_iff_left₀ hq).mp
  change s.rho y*(p.q+5/4*x)*p.q ≤ _
  linarith only [h₂,mul_le_mul_of_nonneg_right h₁ (show 0 ≤ p.q+5/4*x by positivity)]

theorem n_upper : n p < p.β*(p.q-p.k*(1/y)) := by
  let x := 1/y
  have hx : 0 < x := h.x_pos
  have hv : 0 < dd p x := (mul_pos s.hp.1 s.hq).trans h.residue.2.2.2.2
  have hu : d₁ p x ≤ p.q-(2-p.q)*x := by
    have hu' : 1 ≤ (1+x)^3 := one_le_pow₀ (by linarith)
    have hp : 0 < p.q-(2-p.q)*x := (div_pos_iff_of_pos_right (by positivity)).mp h.d₁_pos
    exact div_le_self hp.le hu'
  have hw : p.q-(2-p.q)*x ≤ (p.q-p.k*x)*dd p x := by
    have hh : p.A+2*p.A*x ≤ x := by
      have ht : p.A < x/200 := h.tinyA.1
      linarith only [ht,hx,mul_lt_mul_of_pos_right h.tinyA.2 hx]
    have h₁ := mul_le_mul_of_nonneg_left hh s.hq.le
    have h₂ := mul_pos (mul_pos s.hk hx) (show 0 < p.A+2*p.A*x by have := s.hp.1;positivity)
    unfold dd Params.k at *
    linarith only [h₁,h₂,mul_lt_mul_of_pos_right h.Q hx,hx]
  apply (mul_lt_mul_iff_left₀ hv).mp
  change n p*dd p x < p.β*(p.q-p.k*x)*dd p x
  rw [mul_assoc]
  exact h.residue.2.2.2.1.trans_le (mul_le_mul_of_nonneg_left (hu.trans hw) s.hβ.le)

theorem coef_size : 4*p.β*l < coefL p l ∧ coefL p l < p.β*p.k := by
  have hp := h.low.1
  have hk := s.hk
  have hq := s.hq
  have h₁ : p.k-3*l ≤ (p.k-p.q*l)/(1+l)^2 := by
    rw [le_div_iff₀ (by positivity)]
    unfold Params.k
    linarith only [hp,mul_pos hq hp,sq_nonneg l,mul_nonneg hq.le (sq_nonneg l),pow_pos hp 3]
  have h₂ : (p.k-p.q*l)/(1+l)^2 ≤ p.k := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_pos hq hp,mul_pos hk hp,mul_nonneg hk.le (sq_nonneg l)]
  have h₃ : p.q-p.k*(1/y)+4*l < p.k-3*l := by
    have hv := mul_lt_mul_of_pos_right h.k h.x_pos
    linarith only [h.k,h.Q,h.low.2,h.tinyA.1,hv,hp]
  unfold coefL
  exact ⟨by linarith only [h.n_upper,mul_lt_mul_of_pos_left (h₃.trans_le h₁) s.hβ],
    by linarith only [s.n_pos,mul_le_mul_of_nonneg_left h₂ s.hβ.le]⟩

theorem smooth_pos : 0 < smoothL p l := by
  have hv := (mul_pos (mul_pos (by norm_num) s.hβ) h.low.1).trans h.coef_size.1
  have ha := sub_pos.mpr h.low.2
  have hp := h.low.1
  unfold smoothL
  positivity

theorem split : deficit p y = smoothL p l-p.α*poleL p l := by
  rw [←s.deficit_left h.low,deficit,deficit,h.eqn]

theorem deficit_size : p.β*p.q*(1/y)*(s.rho y)^2 < deficit p y := by
  let x := 1/y
  let r := s.rho y
  let d := deficit p y
  let D := den p x
  let M := poleL p l
  have hx : 0 < x := h.x_pos
  have hr : 0 < r := h.rpos
  have hd : 0 < d := h.dpos
  have hD : 1 < D := h.den_gt
  have hm : 9/10*p.q^2 < M := h.pole_lower
  have hM : 0 < M := (by positivity : 0 ≤ 9/10*p.q^2).trans_lt hm
  have he : -p.α*M < d := by change -p.α*poleL p l < deficit p y;linarith only [h.smooth_pos,h.split]
  have hi : p.β*p.q*x*r*D < d*D-p.α*x*b₂ p x := by
    have hw : d*D=n p+x*p.β*b₁ p x+x*p.α*b₂ p x := h.drelation
    have ht : r*D*p.q < b₁ p x := h.ratio_bound
    linarith only [hw,s.n_pos,mul_lt_mul_of_pos_left ht (mul_pos hx s.hβ)]
  have hj : p.q*b₂ p x ≤ 5/4*M*D := by
    have ht : b₂ p x ≤ 10/9*p.q := h.b₂_bound
    linarith only [mul_le_mul_of_nonneg_left ht s.hq.le,hm,sq_nonneg p.q,mul_lt_mul_of_pos_left hD hM]
  have hj' : -p.α*x*b₂ p x*p.q ≤ 5/4*d*x*D := by
    linarith only [mul_le_mul_of_nonneg_left hj (mul_pos (neg_pos.mpr s.α) hx).le,
      mul_lt_mul_of_pos_right he (mul_pos hx (zero_lt_one.trans hD))]
  have hk : r*(p.q+5/4*x) ≤ p.q := h.ratio_bounded
  apply (mul_lt_mul_iff_left₀ (mul_pos (zero_lt_one.trans hD) s.hq)).mp
  change p.β*p.q*x*r^2*(D*p.q) < d*(D*p.q)
  linarith only [mul_lt_mul_of_pos_right hi (mul_pos hr s.hq),mul_le_mul_of_nonneg_left hj' hr.le,
    mul_le_mul_of_nonneg_left hk (mul_pos hd (zero_lt_one.trans hD)).le]

end Counterpair
end FourCycles.Saddle.Source
