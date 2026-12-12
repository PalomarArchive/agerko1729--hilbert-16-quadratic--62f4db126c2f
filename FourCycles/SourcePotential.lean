module

public import FourCycles.SourceRadial

@[expose] public section

/-!
# Primitive of the two source forces (§§11.2 and 11.3)

Writing the powers as S²/y and S²/y² avoids any comparison
of the additive constants of independently integrated profiles.
-/
noncomputable section
open Set
namespace FourCycles.Saddle

def energy (p : Params) (y : ℝ) :=
  p.γ/2*(F p y)^2 - p.θ/(2*p.k)*(S p y)^2 +
  (p.β+p.α-p.θ*(1-p.A))/(1-2*p.q)*((S p y)^2/y) +
  (p.A*(p.β-p.θ)-p.α)/(2*p.q)*((S p y)^2/y^2)

def potential (p : Params) (y : ℝ) := energy p y-energy p p.A

variable {p : Params} {x y : ℝ}

theorem energy_cont (hp : p.indefinite) (hy : 0 < y) : ContinuousAt (energy p) y := by
  have := (F_deriv p hp hy).continuousAt
  have := (S_deriv p hy).continuousAt
  unfold energy
  fun_prop (disch := positivity)

theorem energy_d (hp : p.indefinite) (hq : p.q < 1/2) (hy : 0 < y) (hn : y ≠ p.A) :
    HasDerivAt (energy p) (W p y*heightD p y) y := by
  have h := hasDerivAt_id y
  have hs := (S_deriv p hy).pow 2
  have hf := (F_deriv p hp hy).pow 2
  have h₁ := (hf.const_mul (p.γ/2)).sub (hs.const_mul (p.θ/(2*p.k)))
  have h₂ := (hs.div h hy.ne').const_mul ((p.β+p.α-p.θ*(1-p.A))/(1-2*p.q))
  have h₃ := (hs.div (h.pow 2) (sq_pos_of_pos hy).ne').const_mul ((p.A*(p.β-p.θ)-p.α)/(2*p.q))
  refine ((h₁.add h₂).add h₃).congr_deriv ?_
  rw [force p hp hy hn]
  have hq' := hp.2.2.1
  have hk := k_pos p hp
  have hh : 0 < 1-2*p.q := by linarith
  unfold Sd heightD J pole
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.pow_apply,id_eq]
  field_simp
  unfold Params.k
  ring

theorem Ssq_div_mono (hq : p.q < 1/2) (hx : 0 < x) (h : x < y) :
    (S p x)^2/x < (S p y)^2/y := by
  have hd (v : ℝ) (hv : 0 < v) :
      HasDerivAt (fun v => (S p v)^2/v) ((1-2*p.q)*(S p v)^2/v^2) v := by
    refine (((S_deriv p hv).pow 2).div (hasDerivAt_id v) hv.ne').congr_deriv ?_
    simp [Sd,Params.k]
    field_simp
    ring
  have hm : StrictMonoOn (fun v => (S p v)^2/v) (Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi _) (fun _ h => (hd _ h).continuousAt.continuousWithinAt)
    intro v hv
    have h : 0 < v := interior_subset hv
    rw [(hd _ h).deriv]
    have := S_pos p h
    have : 0 < 1-2*p.q := by linarith
    positivity
  exact hm hx (hx.trans h) h

theorem Ssq_div_anti (hq : 0 < p.q) (hx : 0 < x) (h : x < y) :
    (S p y)^2/y^2 < (S p x)^2/x^2 := by
  have he (u : ℝ) (hu : 0 < u) : S p u/u = u^(-p.q) := by
    rw [show -p.q=p.k-1 by unfold Params.k;ring,Real.rpow_sub hu,Real.rpow_one]
    rfl
  rw [←div_pow,←div_pow,he _ (hx.trans h),he _ hx]
  exact pow_lt_pow_left₀ (Real.rpow_lt_rpow_of_neg hx h (neg_neg_of_pos hq))
    (Real.rpow_nonneg (hx.trans h).le _) (by norm_num)

theorem potential_lt (s : Source p) (hq : p.q < 1/2) (ha : p.A < 1) (hy : p.A < y)
    (hf : (F p y)^2 ≤ (F p p.A)^2) :
    potential p y < p.β/(1-2*p.q)*((S p y)^2/y) +
      p.α/(2*p.q)*((S p p.A)^2/p.A^2-(S p y)^2/y^2) := by
  have hk := s.hk
  have hq' := s.hq
  have hA := s.hp.1
  have hθ := theta_pos p s.hp
  have hγ := gamma_pos p s.hp
  have hβ := s.hβ
  have hs := S_pos p hA
  have hs' : (S p p.A)^2 < (S p y)^2 :=
    pow_lt_pow_left₀ (S_mono p s.hp hA hy) hs.le (by norm_num)
  have hpos : 0 < 1-2*p.q := by linarith
  have hb : (p.β+p.α-p.θ*(1-p.A))/(1-2*p.q) ≤ p.β/(1-2*p.q) := by
    rw [div_le_div_iff_of_pos_right hpos]
    linarith only [s.α,mul_pos hθ (sub_pos.mpr ha)]
  have hd : -(p.α/(2*p.q)) ≤ (p.A*(p.β-p.θ)-p.α)/(2*p.q) := by
    rw [←neg_div,div_le_div_iff_of_pos_right (by positivity)]
    linarith only [mul_pos hA (sub_pos.mpr s.β)]
  unfold potential energy
  linarith only [mul_le_mul_of_nonneg_left hf (show 0 ≤ p.γ/2 by positivity),
    mul_lt_mul_of_pos_left hs' (show 0 < p.θ/(2*p.k) by positivity),
    mul_le_mul_of_nonneg_right hb (sub_pos.mpr (Ssq_div_mono hq hA hy)).le,
    mul_le_mul_of_nonneg_right hd (sub_pos.mpr (Ssq_div_anti hq' hA hy)).le,
    show 0 < p.β/(1-2*p.q)*((S p p.A)^2/p.A) by positivity]

namespace Waves
variable {l m n r : ℝ} (a : Waves p l n r) (hr : SourceRows p l n m)
    (hi : p.indefinite) (hq : p.q < 1/2)
include hr hi hq

theorem right_primitive : a.i.Primitive (potential p ∘ right p) := by
  have hp := p.saddleRange_of_cases (.inl hi)
  refine ⟨by simp [Function.comp_apply,right_zero p hp,potential],?_,?_⟩
  · rw [a.hi]
    intro u hu
    have hv : 0 < right p u := by
      rcases hu.1.eq_or_lt with rfl | h
      · rw [right_zero p hp];exact hp.1
      exact hp.1.trans (Saddle.right_spec p hp hr.high ⟨h,hu.2⟩).1
    exact ((energy_cont hi hv).sub continuousAt_const).comp_continuousWithinAt
      (right_cont p hp hr.high u hu)
  intro u hu
  rw [a.wi,Function.comp_apply]
  obtain ⟨h,h',_,hd⟩ := Saddle.right_spec p hp hr.high (a.hi ▸ Ioo_subset_Ioc_self hu)
  have hv := hp.1.trans h
  have hn := h.ne'
  refine (((energy_d hi hq hv hn).sub_const (energy p p.A)).comp u hd).congr_deriv ?_
  rw [mul_assoc,mul_inv_cancel₀ (heightD_ne p hv hn),mul_one]

theorem left_primitive : a.e.Primitive (potential p ∘ left p) := by
  have hp := p.saddleRange_of_cases (.inl hi)
  refine ⟨by simp [Function.comp_apply,left_zero p hp,potential],?_,?_⟩
  · rw [a.he]
    intro u hu
    have hv : 0 < left p u := by
      rcases hu.1.eq_or_lt with rfl | h
      · rw [left_zero p hp];exact hp.1
      exact hr.low.1.trans_le (Saddle.left_spec p hp hr.low.1 hr.low.2 ⟨h,hu.2⟩).1
    exact ((energy_cont hi hv).sub continuousAt_const).comp_continuousWithinAt
      (left_cont p hp hr.low.1 hr.low.2 u hu)
  intro u hu
  rw [a.we,Function.comp_apply]
  obtain ⟨h,h',_,hd⟩ := Saddle.left_spec p hp hr.low.1 hr.low.2 (a.he ▸ Ioo_subset_Ioc_self hu)
  have hv := hr.low.1.trans_le h
  have hn := h'.ne
  refine (((energy_d hi hq hv hn).sub_const (energy p p.A)).comp u hd).congr_deriv ?_
  rw [mul_assoc,mul_inv_cancel₀ (heightD_ne p hv hn),mul_one]

theorem potential_pos {i j μ : ℝ} (hb : a.i.Bad a.e i j μ) : 0 < potential p (right p i) := by
  have hp := p.saddleRange_of_cases (.inl hi)
  have hl := a.left_primitive hr hi hq
  have hh := hb.potential _ _ (a.right_primitive hr hi hq) hl
  have hm : StrictMonoOn (potential p ∘ left p) (Icc 0 (a.e.U 0)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hl.cont
    rw [interior_Icc]
    intro u hu
    rw [(hl.diff u hu).deriv]
    exact a.exterior_pos hr hp (Ioo_subset_Ioc_self hu)
  have h := hm (left_mem_Icc.mpr (hb.right.1.le.trans hb.right.2)) (Ioc_subset_Icc_self hb.right) hb.right.1
  rw [hl.zero] at h
  exact (mul_pos (sq_pos_of_pos hb.pos) h).trans hh

end Waves
end FourCycles.Saddle
