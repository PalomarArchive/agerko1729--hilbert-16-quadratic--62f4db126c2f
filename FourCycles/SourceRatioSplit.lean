module

public import FourCycles.SourceCubic
public import FourCycles.NegativeWave

@[expose] public section

/-! # Smooth and pole terms at a slope contact (§11.4) -/

noncomputable section
open Set Filter
open scoped Topology
namespace FourCycles.Saddle.CommonSource
variable {p : Params} (s : CommonSource p)

def poleRatio (x : ℝ) := (1-p.p)*(1-x)*Source.D p x/((s.w.c-x)*(x-s.w.b)*(x-p.p)^2)
def poleRatioD (x : ℝ) := s.poleRatio x*
  (-1/(1-x)+1/(s.w.c-x)-1/(x-s.w.b)+(p.q-p.p)/Source.D p x-2/(x-p.p))
def logZ (y : ℝ) := WeakPower.D s.w (z y)/WeakPower.B p y
def forceSlope (x : ℝ) := p.γ-(1-p.p)*WeakPower.Z s.w x*(p.β+p.α*s.poleRatio x)

include s

theorem z_sub {y : ℝ} (hy : 0 < y) :
    z y-p.p = (y-p.A)/((1+y)*(1+p.A)) := by
  have := s.h.reg.1
  unfold z Params.p
  field_simp
  ring

theorem z_ne {y : ℝ} (hy : 0 < y) (hn : y ≠ p.A) : z y ≠ p.p := by
  rcases lt_or_gt_of_ne hn with h|h
  · exact (z_order hy h).ne
  exact (z_order s.h.reg.1 h).ne'

theorem pole_num {y : ℝ} (hy : 0 < y) :
    Source.D p (z y) = (p.k*p.A+p.q*y)/((1+y)*(1+p.A)) := by
  have := s.h.reg.1
  unfold Source.D z Params.p Params.k
  field_simp
  ring

theorem pole_left {x : ℝ} (hx : x < p.p) (hq : p.q ≤ p.p) :
    0 < Source.D p x := by
  have h := mul_pos s.pos (sub_pos.mpr s.one)
  unfold Source.D Params.k
  linarith only [h,mul_le_mul_of_nonpos_left hx.le (sub_nonpos.mpr hq)]

theorem slope_z {y : ℝ} (hy : 0 < y) (hn : y ≠ p.A) :
    slope p y = p.γ-p.β*((1-p.p)*WeakPower.Z s.w (z y))-p.α*Source.M p (z y) := by
  have := s.h.reg.1
  have := s.h.hk.ne'
  rw [slope_eq p hy hn]
  unfold U G r b WeakPower.Z Source.M Source.D
  rw [←s.level,s.z_sub hy]
  unfold z Params.p Shape.c Params.f
  field_simp
  unfold Params.k
  ring

theorem slope_ratio {y : ℝ} (hy : 0 < y) (hn : y ≠ p.A) (hb : z y ≠ s.w.b) :
    slope p y = s.forceSlope (z y) := by
  have := s.z_ne hy hn
  have := sub_pos.mpr ((z_mem hy).2.trans s.c)
  rw [s.slope_z hy hn]
  unfold WeakPower.Z Source.M forceSlope poleRatio
  unfold WeakPower.Z
  field_simp
  ring

theorem ratio_deriv {x : ℝ} (hx : x ∈ Ioo 0 1) (hn : x ≠ p.p) (hb : x ≠ s.w.b)
    (hd : 0 < Source.D p x) : HasDerivAt s.poleRatio (s.poleRatioD x) x := by
  have ht := sub_pos.mpr (hx.2.trans s.c)
  have hu := sub_pos.mpr hx.2
  have h := hasDerivAt_id x
  have hD : HasDerivAt (Source.D p) (p.q-p.p) x := by
    simpa only [mul_one] using! (h.const_mul (p.q-p.p)).const_add (p.k*p.p)
  have h₁ := ((h.const_sub 1).const_mul (1-p.p)).mul hD
  have h₂ := ((h.const_sub s.w.c).mul (h.sub_const s.w.b)).mul ((h.sub_const p.p).pow 2)
  convert! h₁.div h₂ (show (s.w.c-x)*(x-s.w.b)*(x-p.p)^2 ≠ 0 by
    exact mul_ne_zero (mul_ne_zero ht.ne' (sub_ne_zero.mpr hb)) (pow_ne_zero _ (sub_ne_zero.mpr hn))) using 1
  simp [poleRatioD,poleRatio]
  field_simp
  ring

theorem ratio_neg {x : ℝ} (hx : x ∈ Ioo 0 1) (hq : p.q ≤ p.p) (hd : 0 < Source.D p x)
    (he : x < p.p ∧ x < s.w.b ∨ p.p < x ∧ s.w.b < x) : s.poleRatioD x < 0 := by
  have ht := sub_pos.mpr (hx.2.trans s.c)
  have hu := sub_pos.mpr hx.2
  have hh := mul_pos (mul_pos (sub_pos.mpr s.one) hu) hd
  rcases he with ⟨h,h'⟩|⟨h,h'⟩
  · have hz : s.poleRatio x < 0 := div_neg_of_pos_of_neg hh
      (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ht (sub_neg.mpr h')) (sq_pos_of_neg (sub_neg.mpr h)))
    refine mul_neg_of_neg_of_pos hz ?_
    have hv := sub_pos.mpr h
    have h₁ := one_div_lt_one_div_of_lt hv (sub_lt_sub_right s.one x)
    have h₂ : -(1:ℝ)/(p.p-x) < (p.q-p.p)/Source.D p x := by
      rw [div_lt_div_iff₀ hv hd,Source.D,Params.k]
      linarith only [mul_pos s.pos (sub_pos.mpr s.one)]
    have h₃ := one_div_neg.mpr (sub_neg.mpr h')
    rw [show x-p.p=-(p.p-x) by ring,div_neg]
    simp only [div_eq_mul_inv] at h₁ h₂ h₃ ⊢
    linarith only [h₁,h₂,h₃,inv_pos.mpr ht]
  have hz : 0 < s.poleRatio x := div_pos hh (by positivity)
  refine mul_neg_of_pos_of_neg hz ?_
  have h₁ := one_div_lt_one_div_of_lt hu (sub_lt_sub_right s.c x)
  have h₂ := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hq) hd.le
  have h₃ := one_div_pos.mpr (sub_pos.mpr h')
  rw [neg_div]
  linarith only [h₁,h₂,h₃,show 0 < 2/(x-p.p) by positivity]

theorem log_identity {y : ℝ} (hy : 0 < y) (hn : y ≠ p.A)
    (hb : z y ≠ s.w.b) (hd : 0 < Source.D p (z y)) :
    C2 p y = (slope p y-p.γ)*s.logZ y -
      p.α*(1-p.p)*WeakPower.Z s.w (z y)*s.poleRatioD (z y)/WeakPower.B p y := by
  have hz := z_mem hy
  have hn' := s.z_ne hy hn
  have he : slope p =ᶠ[𝓝 y] s.forceSlope ∘ z := by
    filter_upwards [eventually_gt_nhds hy,eventually_ne_nhds hn,(z_deriv hy).continuousAt.eventually_ne hb]
      with v hv he hne
    exact s.slope_ratio hv he hne
  have hu := (WeakPower.Zd hz hn' hb).const_mul (1-p.p)
  have hv := ((s.ratio_deriv hz hn' hb hd).const_mul p.α).const_add p.β
  have ht := (slope_d p hy hn).unique ((((hu.mul hv).const_sub p.γ).comp y (z_deriv hy)).congr_of_eventuallyEq he)
  have := heightD_ne p hy hn
  rw [s.slope_ratio hy hn hb]
  unfold forceSlope logZ WeakPower.B
  field_simp at ht ⊢
  linarith only [ht]

end FourCycles.Saddle.CommonSource
