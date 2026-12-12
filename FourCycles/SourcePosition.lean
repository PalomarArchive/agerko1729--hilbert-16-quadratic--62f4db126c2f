module

public import FourCycles.SourceQuartic

@[expose] public section

/-! # Removing the moving pole in a source pair (Lemma 10.7) -/

noncomputable section
open Set Filter
open scoped Topology
namespace FourCycles.Saddle.CommonSource
variable (p : Params)

def bulk (v : ℝ) := p.β*J p v-p.θ*S p v
def plate (a v : ℝ) := bulk p v+p.α*S p v/v+a*height p v
def limb (v : ℝ) := -p.α*p.A*((1+p.q)*v-p.q*p.A)/(v-p.A)^2

def quartic (a : ℝ) : SourceQuartic :=
  ⟨a-p.k*p.θ, a*(3-p.A)-p.q*(p.β+p.α)-2*p.k*p.θ,
    a*(3-3*p.A)+p.k*(p.β-p.θ)-2*p.q*p.α, a*(1-3*p.A)-p.q*p.α,-p.A*a⟩

theorem bulk_deriv {v : ℝ} (hv : 0 < v) :
    HasDerivAt (bulk p) ((S p v/v)*(p.β*r p v-p.k*p.θ)) v := by
  apply (((J_deriv p hv).const_mul p.β).sub ((S_deriv p hv).const_mul p.θ)).congr_deriv
  unfold Sd Jd r
  field_simp

theorem plate_deriv (hp : p.saddleRange) (a : ℝ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (plate p a) ((S p v/v^2)*(quartic p a).ratio v) v := by
  apply (((bulk_deriv p hv).add (((S_deriv p hv).const_mul p.α).div
    (hasDerivAt_id v) hv.ne')).add ((height_derivative p hp hv).const_mul a)).congr_deriv
  unfold SourceQuartic.ratio SourceQuartic.eval quartic heightD Sd r
  dsimp
  field_simp
  unfold Params.k
  ring

theorem fixed_slope (a : ℝ) {v : ℝ} (hv : 0 < v) (hn : v ≠ p.A) :
    (v-p.A)*(1+v)/v*(slope p v-p.γ+a) = (quartic p a).ratio v+limb p v := by
  rw [slope_eq p hv hn]
  unfold SourceQuartic.ratio SourceQuartic.eval quartic limb U G r b
  dsimp
  field_simp
  unfold Params.k
  ring

variable {p} (s : CommonSource p)
include s

theorem limb_pos (ha : p.α < 0) (hq : p.q < 0) {v : ℝ} (hv : 0 < v) (hn : v ≠ p.A) :
    0 < limb p v := by
  have ht : 0 < (1+p.q)*v-p.q*p.A := by
    linarith only [mul_pos (show 0 < 1+p.q by linarith [s.h.lo]) hv,mul_neg_of_neg_of_pos hq s.h.reg.1]
  exact div_pos (mul_pos (mul_pos (neg_pos.mpr ha) s.h.reg.1) ht) (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))

theorem limb_increases (ha : p.α < 0) (hq : p.q < 0) {v : ℝ} (hv : v ∈ Ioo 0 p.A) :
    ∃ a, 0 < a ∧ HasDerivAt (limb p) a v := by
  have hq' : 0 < 1+p.q := by linarith [s.h.lo]
  have hpos : 0 < p.A-v := sub_pos.mpr hv.2
  have hn := sub_ne_zero.mpr hv.2.ne
  have he := (hasDerivAt_id v)
  have hi := ((he.const_mul (1+p.q)).sub_const (p.q*p.A)).const_mul (-p.α*p.A)
  have hd : HasDerivAt (limb p)
      ((-p.α*p.A)*(1+p.q)/(v-p.A)^2+2*limb p v/(p.A-v)) v := by
    apply (hi.div ((he.sub_const p.A).pow 2) (pow_ne_zero _ hn)).congr_deriv
    unfold limb
    dsimp
    field_simp
    ring
  have := neg_pos.mpr ha
  have := s.h.reg.1
  have := s.limb_pos ha hq hv.1 hv.2.ne
  exact ⟨_,by positivity,hd⟩

theorem fixed_negative (ha : p.α < 0) (hq : p.q < 0) {a v : ℝ} (hv : 0 < v) (hn : v ≠ p.A)
    (hz : slope p v-p.γ+a = 0) : (quartic p a).eval v < 0 := by
  have he := fixed_slope p a hv hn
  rw [hz,mul_zero] at he
  have hh := s.limb_pos ha hq hv hn
  have h : (quartic p a).ratio v < 0 := by linarith only [he,hh]
  simpa only [zero_mul] using ((div_lt_iff₀ (show 0 < v*(1+v)^2 by positivity)).mp h)

theorem moving_pole {v : ℝ} (hv : 0 < v) (hn : v ≠ p.A) :
    W p v = -p.γ*F p v+bulk p v+p.α*pole p v := by
  rw [force_regular p s.h.reg.1 s.h.hk.ne' s.h.reg.2.2.1 (by linarith [s.h.lo]) s.h.reg.2.2.2 hv hn]
  unfold bulk
  ring

theorem sample_remove {u v : ℝ} (hu : u ∈ Ioo 0 p.A) (hv : p.A < v) (hq : p.q < 0)
    (hh : height p u < height p v) (hw : W p u < W p v) :
    bulk p u < bulk p v ∧ ∀ a, 0 < a → plate p a u < plate p a v := by
  have hp := s.h.reg.1.trans hv
  have hF : F p v < F p u := by rw [height_eq p s.h.index] at hh;linarith only [hh]
  rw [s.moving_pole hu.1 hu.2.ne,s.moving_pole hp hv.ne'] at hw
  have h₁ : bulk p u+p.α*pole p u < bulk p v+p.α*pole p v := by
    linarith only [hw,mul_lt_mul_of_neg_left hF (s.h.gamma hq)]
  have hl : pole p u < 0 := div_neg_of_pos_of_neg (S_pos p hu.1) (sub_neg.mpr hu.2)
  have hr : S p v/v < pole p v :=
    div_lt_div_of_pos_left (S_pos p hp) (sub_pos.mpr hv) (by linarith [s.h.reg.1])
  have hh' : 0 < pole p v := (div_pos (S_pos p hp) hp).trans hr
  constructor
  · linarith only [h₁,mul_nonneg_of_nonpos_of_nonpos s.α hl.le,mul_nonpos_of_nonpos_of_nonneg s.α hh'.le]
  intro a ha
  unfold plate
  rw [mul_div_assoc,mul_div_assoc]
  linarith only [h₁,mul_lt_mul_of_pos_left hh ha,mul_le_mul_of_nonpos_left hr.le s.α,
    mul_le_mul_of_nonpos_left (hl.trans (div_pos (S_pos p hu.1) hu.1)).le s.α]

end FourCycles.Saddle.CommonSource
