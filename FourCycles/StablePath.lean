module

public import FourCycles.StableDrive
public import FourCycles.StableNarrow
public import FourCycles.StableUnit

@[expose] public section

/-!
# A single quadratic path to the joined endpoint

Increase the restoring polynomial by a positive multiple of y+S.
For q > 1/3 also add a multiple of (y-A)^2. At the endpoint
the pole vanishes, and for these indices θ vanishes as well.
The corrected roots keep opposite signs at every earlier parameter.
-/

namespace FourCycles.One.Stable
open Set
noncomputable section
set_option maxHeartbeats 1100000

structure Path (p : Params) (g : Drive) : Prop where
  H : p.saddleRange
  q : 0 < p.q
  k : 0 < p.k
  S : ∀ y > 0, 0 < g.eval y
  quad : g.quad = if 1/3 < p.q then -p.θ else 0
  corner : Positive.correction p 0 < 0
  const : 0 < g.const
  scale : p.θ < 0
  pole : 0 < p.α
  amplitude : 0 < p.β
  inc : g.quad*(1+p.A)^2 ≤ g.eval (-1)
  joined : (g.shift p 1).α = 0

variable {p : Params} {v : Positive.Profile} {g : Drive}

theorem path_exists (h : Positive.Represents p v) (hd : v.d < 0) (hv : 1 < v.S) :
    ∃ g, Path p g := by
  let f := if 1/3 < p.q then -p.θ else 0
  let a := v.u*(-v.d)
  let g : Drive := ⟨f,a-2*f*p.A,a*v.S+f*p.A^2⟩
  have hq := h.q ▸ v.q_pos
  have hk : 0 < p.k := sub_pos.mpr (h.q ▸ v.q_lt)
  have hA := h.A ▸ v.A_pos
  have hH := p.saddleRange_of_positive hA hq (h.q ▸ v.q_lt)
  have ht : p.θ < 0 := neg_pos.mp (h.u_eq ▸ v.u_pos)
  have hf : 0 ≤ f := by unfold f;split <;> linarith
  have hα := sink_residue h hd
  have hβ := beta_pos h hv
  have ha : 0 < a := mul_pos v.u_pos (neg_pos.mpr hd)
  have he (y : ℝ) : g.eval y = a*(y+v.S)+f*(y-p.A)^2 := by unfold g Drive.eval;dsimp;ring
  refine ⟨g,hH,hq,hk,?_,rfl,?_,?_,ht,hα,hβ,?_,?_⟩
  · intro y hy;rw [he];positivity
  · rw [h.correction_eq,zero_sub,zero_add]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg v.u_pos (neg_neg_of_pos v.ρ_pos)) v.S_pos
  · change 0 < a*v.S+f*p.A^2
    positivity
  · rw [he]
    change f*(1+p.A)^2 ≤ _
    linarith only [mul_pos ha (sub_pos.mpr hv)]
  rw [Drive.shifted_α,he,sub_self,zero_pow (by decide),mul_zero,add_zero,one_mul,sub_eq_zero,
    eq_div_iff (by positivity)]
  unfold a
  linear_combination h.shift_eq

namespace Path
variable (w : Path p g) {t : ℝ}
include w

theorem range (t : ℝ) : (g.shift p t).saddleRange := w.H
theorem quad_ge : 0 ≤ g.quad := by rw [w.quad];split <;> linarith [w.scale]
theorem quad_le : g.quad ≤ -p.θ := by rw [w.quad];split <;> linarith [w.scale]
theorem theta (ht : t ∈ Ico 0 1) : (g.shift p t).θ < 0 := by
  rw [Drive.shifted_θ]
  linarith only [mul_le_mul_of_nonneg_left w.quad_le ht.1,mul_lt_mul_of_pos_right ht.2 (neg_pos.mpr w.scale)]
theorem alpha_eq (t : ℝ) : (g.shift p t).α = (1-t)*p.α := by
  have h := w.joined
  rw [Drive.shifted_α,one_mul,sub_eq_zero] at h
  rw [Drive.shifted_α,mul_div_assoc,←h];ring
theorem beta (ht : 0 ≤ t) : p.β ≤ (g.shift p t).β := by
  have hA := w.H.1
  have hh := (mul_nonneg w.quad_ge (sq_nonneg (1+p.A))).trans w.inc
  rw [Drive.shifted_β];exact le_add_of_nonneg_right (by positivity)
theorem theta_le (ht : t ∈ Icc 0 1) : (g.shift p t).θ ≤ 0 := by
  rw [Drive.shifted_θ]
  linarith only [mul_le_mul_of_nonneg_right ht.2 w.quad_ge,w.quad_le]
theorem alpha (ht : t < 1) : 0 < (g.shift p t).α := by
  rw [w.alpha_eq];exact mul_pos (sub_pos.mpr ht) w.pole
theorem correction (t y : ℝ) :
    Positive.correction (g.shift p t) y = Positive.correction p y-t*g.eval y := by
  have := w.H.1
  simp only [Positive.correction,Drive.shifted_A,Drive.shifted_α,Drive.shifted_β,Drive.shifted_θ]
  unfold Drive.eval;field_simp;ring

theorem profile (ht : t ∈ Ico 0 1) : ∃ b, Positive.Represents (g.shift p t) b ∧ b.d < 0 := by
  have hp := w.range t
  have hv : Positive.correction (g.shift p t) 0 < 0 := by
    rw [w.correction]
    simp only [Drive.eval,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add]
    exact (sub_le_self _ (mul_nonneg ht.1 w.const.le)).trans_lt w.corner
  obtain ⟨b,hb⟩ := represented hp.1 w.q w.k (w.theta ht) hv
  have hz := mul_pos (show 0 < 1+(g.shift p t).A by linarith [hp.1]) (w.alpha ht.2)
  rw [hb.shift_eq] at hz
  exact ⟨b,hb,neg_of_mul_pos_right (pos_of_mul_pos_left hz (add_pos hp.1 b.S_pos).le)
    (neg_nonpos.mpr b.u_pos.le)⟩

theorem retains (hs : tilt p ∨ 1+4*p.k*p.C ≤ 0) (t : ℝ) :
    tilt (g.shift p t) ∨ 1+4*(g.shift p t).k*(g.shift p t).C ≤ 0 := by
  by_cases hq : 1/3 < p.q
  · left;intro hm
    have hi : index p < 2 := (div_lt_iff₀ w.q).mpr (by unfold Params.k;linarith)
    exact (hi.not_gt hm).elim
  have hz : g.quad = 0 := by rw [w.quad,ite_eq_right hq]
  rcases hs with hs|hs
  · left
    unfold tilt
    rw [Drive.shifted_θ,hz,mul_zero,add_zero]
    exact hs
  right
  change 1+4*p.k*(p.C+t*g.quad) ≤ 0
  rwa [hz,mul_zero,add_zero]

theorem terminal (s : Saddle.Flights (g.shift p 1)) :
    if 1/3 < p.q then s.i.duration < s.e.duration else s.e.duration < s.i.duration := by
  have hb := w.amplitude.trans_le (w.beta zero_le_one)
  split
  · rename_i hq
    have ht : (g.shift p 1).θ = 0 := by rw [Drive.shifted_θ,w.quad,ite_eq_left hq];ring
    exact Saddle.unit_duration (w.range 1) w.k (by change 1-p.q < 2/3;linarith) w.joined ht hb s
  rename_i hq
  have ht : (g.shift p 1).θ < 0 := by rw [Drive.shifted_θ,w.quad,ite_eq_right hq,mul_zero,add_zero];exact w.scale
  exact RegularEnd.duration ⟨w.range 1,w.q,w.k,w.joined,ht,hb⟩ (.inl (le_of_not_gt hq)) s

end Path
end
end FourCycles.One.Stable
