module

public import FourCycles.SourcePotential

@[expose] public section

/-!
# Scales of a putative equal-slope pair (§11.2)

Normalize the right curvature by the full slope deficit from γ.
The resulting ratio is bounded above by b₁/(q D). In this
normalization the common deficit is an exact difference of
positive terms, without a correction from the leading slope.
-/
noncomputable section
open Set
namespace FourCycles.Saddle.Source
variable {p : Params} (s : Source p)

structure Counterpair (l y : ℝ) : Prop where
  q : 1/3 ≤ p.q
  Q : p.q < 1/2
  A : p.A < p.k/(1+p.q)
  C : p.q/(1-2*p.q)^2 ≤ p.C
  low : l ∈ Ioo 0 p.A
  high : p.A < y
  eqn : slope p l = slope p y
  curv : s.curvature l < s.curvature y
  prod : W p l*s.curvature l ≤ W p y*s.curvature y
  pot : 0 < potential p y

def deficit (p : Params) (y : ℝ) := p.γ-slope p y
def rho (y : ℝ) := s.curvature y*S p y/deficit p y
def scaleK (p : Params) (y : ℝ) := p.A/S p p.A*S p y

namespace Counterpair
variable {s} {l y : ℝ} (h : s.Counterpair l y)
include h

theorem y_pos : 0 < y := s.hp.1.trans h.high
theorem k : 1/2 < p.k := by unfold Params.k;linarith [h.Q]
theorem sig : 0 < 1-2*p.q := by linarith [h.Q]
theorem small : p.A < 1/2 := (s.positive_small h.q h.A).1
theorem x_pos : 0 < 1/y := one_div_pos.mpr h.y_pos
theorem pole_pos : p.A*(1/y) < 1 := by rw [mul_one_div,div_lt_one h.y_pos];exact h.high
theorem Lpos : 0 < s.curvature l := (s.left h.low).2
theorem Rpos : 0 < s.curvature y := h.Lpos.trans h.curv
theorem below : slope p y ≤ p.γ := h.eqn.symm.trans_le (s.left h.low).1.le
theorem tail : slope p y < -p.k*p.C ∧ 2 < y := s.right h.high h.below h.Rpos.le
theorem excess : n p < deficit p y := by unfold deficit n;linarith only [h.tail.1]
theorem dpos : 0 < deficit p y := s.n_pos.trans h.excess
theorem rpos : 0 < s.rho y := div_pos (mul_pos h.Rpos (S_pos p h.y_pos)) h.dpos
theorem rdef : s.rho y*deficit p y = s.curvature y*S p y := div_mul_cancel₀ _ h.dpos.ne'
theorem kpos : 0 < scaleK p y := mul_pos (div_pos s.hp.1 (S_pos p s.hp.1)) (S_pos p h.y_pos)

theorem residue :
    1/y < p.q/(2-p.q) ∧ 0 < res p (1/y) ∧ 0 < ratioR p (1/y) ∧
      n p*dd p (1/y) < p.β*d₁ p (1/y) ∧ p.A*p.q < dd p (1/y) := by
  apply s.reciprocal_bounds h.q h.A h.x_pos h.pole_pos <;> simp [h.below,h.Rpos]

theorem xsmall : 1/y < 1/3 := h.residue.1.trans
  ((div_lt_iff₀ (by linarith [h.Q])).mpr (by linarith [h.Q]))

theorem drelation :
    deficit p y*den p (1/y) = n p + (1/y)*p.β*b₁ p (1/y)+(1/y)*p.α*b₂ p (1/y) := by
  have he := s.reciprocal_slope h.x_pos h.pole_pos
  rw [one_div_one_div] at he
  have hh : slope p y+p.k*p.C = -((1/y)*res p (1/y)/den p (1/y)) := by linarith only [he]
  have ht := (eq_div_iff (den_pos h.x_pos h.pole_pos).ne').mp (neg_eq_iff_eq_neg.mpr hh)
  unfold deficit den res n at *
  linarith only [ht]

theorem den_gt : 1 < den p (1/y) := by
  have hg := (mul_pos s.hp.1 s.hq).trans h.residue.2.2.2.2
  unfold dd at hg
  unfold den
  linarith only [mul_pos h.x_pos hg,mul_pos s.hp.1 (sq_pos_of_pos h.x_pos)]

theorem d₁_pos : 0 < d₁ p (1/y) :=
  pos_of_mul_pos_right ((mul_pos s.n_pos ((mul_pos s.hp.1 s.hq).trans h.residue.2.2.2.2)).trans
    h.residue.2.2.2.1) s.hβ.le

theorem bpos : 0 < b₁ p (1/y) ∧ b₁ p (1/y) < p.q ∧ 0 < b₂ p (1/y) := by
  let x := 1/y
  have hx : 0 < x := h.x_pos
  have hk := s.hk
  have hq := s.hq
  have ha := s.hp.1
  have hp : 0 < 1-p.A*x := sub_pos.mpr h.pole_pos
  have hh := (div_pos_iff_of_pos_right (show 0 < (1+x)^3 by positivity)).mp h.d₁_pos
  have hb : 0 < p.q-p.k*x := by unfold Params.k;linarith only [hh,hx]
  have hi : 1 ≤ (1+x)^2 := by nlinarith only [hx]
  exact ⟨div_pos hb (by positivity),(div_lt_iff₀ (by positivity)).mpr (by
    linarith only [mul_pos hk hx,mul_le_mul_of_nonneg_left hi hq.le]),by unfold b₂;positivity⟩

theorem ratio_bound : s.rho y*den p (1/y)*p.q < b₁ p (1/y) := by
  let x := 1/y
  have hx : 0 < x := h.x_pos
  have hk := s.hk
  have hq := s.hq
  have hβ := s.hβ
  have hA := s.hp.1
  have hv : 0 < 1-p.A*x := sub_pos.mpr h.pole_pos
  have hd : 0 < den p x := zero_lt_one.trans h.den_gt
  have hu : 0 < dd p x := (mul_pos hA hq).trans h.residue.2.2.2.2
  have hw : 0 < res p x := h.residue.2.1
  have h₁ : p.q*d₁ p x ≤ (b₁ p x)^2 := by
    have he : ((b₁ p x)^2-p.q*d₁ p x)*(1+x)^4 = x^2 := by
      unfold b₁ d₁ Params.k
      field_simp
      ring
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (he.symm ▸ sq_nonneg _) (by positivity))
  have h₂ : b₂ p x ≤ d₂ p x := by
    have he : (d₂ p x-b₂ p x)*(1-p.A*x)^3 = p.A*x*(1+p.q+p.k*p.A*x) := by
      unfold b₂ d₂
      field_simp
      unfold Params.k
      ring
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (he.symm ▸ (show 0 ≤ p.A*x*(1+p.q+p.k*p.A*x) by positivity))
      (by positivity))
  have h₃ := mul_le_mul h.bpos.2.1.le h₂ h.bpos.2.2.le hq.le
  have hs : s.rho y*deficit p y*den p x=x*ratioR p x := by
    have he := s.reciprocal_curvature h.x_pos h.pole_pos
    rw [one_div_one_div,←h.rdef] at he
    exact (eq_div_iff hd.ne').mp he
  have hr : ratioR p x*den p x < p.β*d₁ p x+p.α*d₂ p x := by
    rw [ratioR,div_mul_cancel₀ _ hd.ne',dr]
    linarith only [mul_pos s.n_pos hu,show 0 < x*res p x*dd p x/den p x by positivity]
  apply (mul_lt_mul_iff_right₀ (mul_pos h.dpos hd)).mp
  change deficit p y*den p x*(s.rho y*den p x*p.q) < deficit p y*den p x*b₁ p x
  have he : deficit p y*den p x=n p+x*p.β*b₁ p x+x*p.α*b₂ p x := h.drelation
  change b₁ p x*b₂ p x ≤ p.q*d₂ p x at h₃
  have hb : 0 < b₁ p x := h.bpos.1
  linarith only [congrArg (fun u => p.q*den p x*u) hs,congrArg (fun u => b₁ p x*u) he,
    mul_lt_mul_of_pos_left hr (mul_pos hx hq),mul_le_mul_of_nonneg_left h₁ (mul_pos hx hβ).le,
    mul_le_mul_of_nonpos_left h₃ (mul_neg_of_pos_of_neg hx s.α).le,mul_pos s.n_pos hb]

theorem ratio_one : s.rho y < 1 := by
  have h' := h.ratio_bound.trans h.bpos.2.1
  have hr := (mul_lt_mul_iff_left₀ s.hq).mp (h'.trans_eq (one_mul _).symm)
  linarith only [hr,mul_lt_mul_of_pos_left h.den_gt h.rpos]

theorem projected_bound : 3*(deficit p y)^2 <
    (W p l+p.γ*F p l)*s.curvature l := by
  let x := z l
  have hx : x ∈ Ioo 0 p.p := ⟨(z_mem h.low.1).1,z_order h.low.1 h.low.2⟩
  have hp := (s.positive_small h.q h.A).2
  have hq : p.p ≤ p.q := by unfold Params.k at hp;linarith only [hp,h.q]
  obtain ⟨hu,_,_,hs⟩ := s.left_smooth hx h.q
  obtain ⟨_,hf,_⟩ := s.left_pole hx
  have h₁ : 3*(p.β*s.Z x)^2 < (p.β*s.U x)*(p.β*s.U₂ x) := by
    linarith only [mul_lt_mul_of_pos_left hs (sq_pos_of_pos s.hβ)]
  have h₂ : 3*(p.α*M p x)^2 ≤ (p.α*f p x)*(p.α*f₂ p x) := by
    linarith only [mul_le_mul_of_nonneg_left (s.left_pole_bound hx h.q hq) (sq_nonneg p.α)]
  have hh := cauchy_lt (mul_pos s.hβ hu) (mul_pos_of_neg_of_neg s.α hf)
    (by norm_num : (0:ℝ) ≤ 3) h₁ h₂
  have he : W p l+p.γ*F p l = S p l*(p.β*s.U x+p.α*f p x) := by
    rw [s.W_norm h.low.1 h.low.2.ne]
    unfold W₀ F x
    ring
  rw [he,deficit,←h.eqn,s.slope_eq h.low.1 h.low.2.ne]
  have hd := s.curvature_norm h.low.1 h.low.2.ne
  change _ = p.β*s.U₂ x+p.α*f₂ p x at hd
  change 3*(p.γ-(p.γ-p.β*s.Z x-p.α*M p x))^2 < _
  linarith only [hh,congrArg (fun u => (p.β*s.U x+p.α*f p x)*u) hd]

theorem section_bound : 0 < F p l ∧ 3*n p*S p y < p.γ*F p p.A*s.rho y := by
  have h₁ := s.positive_right h.q h.A h.high h.below h.Rpos
  have he : slope p y+p.k*p.C = -(deficit p y-n p) := by unfold deficit n;ring
  rw [he,neg_sq] at h₁
  have h₂ : W p l*s.curvature l < 3*(deficit p y-n p)^2 := by
    apply (mul_lt_mul_iff_right₀ s.hq).mp
    linarith only [h₁,mul_le_mul_of_nonneg_left h.prod s.hq.le,
      mul_nonneg (show 0 ≤ 3*p.q-1 by linarith [h.q]) (sq_nonneg (deficit p y-n p))]
  have h₃ : 3*n p*deficit p y < p.γ*F p l*s.curvature l := by
    linarith only [h.projected_bound,h₂,mul_lt_mul_of_pos_left h.excess s.n_pos]
  have hl : 0 < p.γ*F p l := pos_of_mul_pos_left
    ((mul_pos (mul_pos (by norm_num) s.n_pos) h.dpos).trans h₃) h.Lpos.le
  have hp := p.saddleRange_of_cases (.inl s.hp)
  have hv := height_pos p hp h.low.1 h.low.2.ne
  rw [height_eq p (by linarith [h.q])] at hv
  have h₄ := mul_lt_mul_of_pos_left (sub_pos.mp hv) (gamma_pos p s.hp)
  have h₅ := h₃.trans (mul_lt_mul h₄ h.curv.le h.Lpos (hl.trans h₄).le)
  refine ⟨pos_of_mul_pos_right hl (gamma_pos p s.hp).le,?_⟩
  apply (mul_lt_mul_iff_left₀ h.dpos).mp
  linarith only [mul_lt_mul_of_pos_right h₅ (S_pos p h.y_pos),congrArg (fun v => p.γ*F p p.A*v) h.rdef]

theorem gamma_section : p.γ*F p p.A*p.A < p.t^2*S p p.A := by
  have ha := s.hp.1
  have hk : 0 < p.k := by linarith only [h.k]
  have hq := s.hq
  have he : p.γ*F p p.A*p.A*p.k = p.t^2*S p p.A*(p.k-(1+p.q)*p.A) := by
    unfold F K Params.γ
    field_simp
    unfold Params.k
    ring
  apply (mul_lt_mul_iff_left₀ hk).mp
  rw [he]
  have := t_pos p s.hp
  have := S_pos p ha
  exact mul_lt_mul_of_pos_left (sub_lt_self _ (by positivity)) (by positivity)

theorem scale_bound : 2/3*scaleK p y < (9/25)*(1-2*p.q)^2*s.rho y := by
  have ht : p.t ≤ 3/5 := by
    rw [Params.t,inv_eq_one_div,div_le_iff₀ (by linarith [h.q])]
    linarith only [h.q]
  have hs := S_pos p s.hp.1
  have hc := (div_le_iff₀ (sq_pos_of_pos h.sig)).mp h.C
  have hsize : 2/3 ≤ 3*n p*(1-2*p.q)^2 := by
    have h₁ : 2/3 ≤ 3*p.k*p.q := by
      unfold Params.k
      linarith only [mul_nonneg (sub_nonneg.mpr h.q) (show 0 ≤ 2/3-p.q by linarith [h.Q])]
    unfold n
    linarith only [h₁,mul_le_mul_of_nonneg_left hc s.hk.le,
      mul_pos (gamma_pos p s.hp) (sq_pos_of_pos h.sig)]
  have h₁ : 3*n p*scaleK p y < p.t^2*s.rho y := by
    apply (mul_lt_mul_iff_left₀ hs).mp
    have he : scaleK p y*S p p.A = p.A*S p y := by unfold scaleK;field_simp
    linarith only [congrArg (fun z => 3*n p*z) he,mul_lt_mul_of_pos_right h.gamma_section h.rpos,
      mul_lt_mul_of_pos_right h.section_bound.2 s.hp.1]
  linarith only [mul_lt_mul_of_pos_right h₁ (sq_pos_of_pos h.sig),
    mul_le_mul_of_nonneg_right hsize h.kpos.le,mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (t_pos p s.hp).le ht 2) (mul_pos (sq_pos_of_pos h.sig) h.rpos).le]

theorem scale_small : scaleK p y < 3/50*s.rho y := by
  have hh := pow_le_pow_left₀ h.sig.le (show 1-2*p.q ≤ 1/3 by linarith [h.q]) 2
  linarith only [h.scale_bound,mul_le_mul_of_nonneg_right hh h.rpos.le]

theorem tiny : p.A*y < (scaleK p y)^2 := by
  have h₁ := Ssq_div_mono h.Q s.hp.1 (show p.A < 1 by linarith [h.small])
  have h₂ := Ssq_div_mono h.Q zero_lt_one (show 1 < y by linarith [h.tail.2])
  have h₃ : S p 1 = 1 := Real.one_rpow _
  simp only [h₃,one_pow,div_one,div_lt_one s.hp.1,one_lt_div h.y_pos] at h₁ h₂
  have hs := S_pos p s.hp.1
  unfold scaleK
  rw [mul_pow,div_pow,div_mul_eq_mul_div,lt_div_iff₀ (sq_pos_of_pos hs)]
  linarith only [mul_lt_mul_of_pos_left h₁ (mul_pos s.hp.1 h.y_pos),
    mul_lt_mul_of_pos_left h₂ (sq_pos_of_pos s.hp.1)]

theorem tinyA : p.A < (1/y)/200 ∧ p.A < 1/600 := by
  have hh : scaleK p y ≤ 3/50 := by linarith only [h.scale_small,h.ratio_one]
  have hu : p.A*y < 1/200 := by linarith only [h.tiny,pow_le_pow_left₀ h.kpos.le hh 2]
  have ha : p.A < (1/y)/200 := by
    rw [show 1/y/200 = (1/200)/y by ring,lt_div_iff₀ h.y_pos]
    exact hu
  exact ⟨ha,by linarith only [ha,h.xsmall]⟩

end Counterpair
end FourCycles.Saddle.Source
