module

public import FourCycles.SourceRatioSplit

@[expose] public section

/-! # Strict order at a slope contact before the pole turns (§11.4) -/

noncomputable section
open Set
namespace FourCycles.Saddle.CommonSource
variable {p : Params} (s : CommonSource p)
include s

omit s in
theorem B_left {x : ℝ} (hx : x ∈ Ioo 0 p.A) : WeakPower.B p x < 0 :=
  mul_neg_of_pos_of_neg (sq_pos_of_pos (by linarith [hx.1])) (heightD_left p hx.1 hx.2)
theorem B_right {x : ℝ} (hx : p.A < x) : 0 < WeakPower.B p x :=
  mul_pos (sq_pos_of_pos (by linarith [s.h.reg.1])) (heightD_right p (s.h.reg.1.trans hx) hx)

theorem Z_pos {x : ℝ} (hx : x ∈ Ioo 0 1)
    (he : x < p.p ∧ x < s.w.b ∨ p.p < x ∧ s.w.b < x) : 0 < WeakPower.Z s.w x := by
  rcases he with h|h
  · exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (s.H_pos hx) (sub_neg.mpr h.2)) (sub_neg.mpr h.1)
  exact div_pos (mul_pos (s.H_pos hx) (sub_pos.mpr h.2)) (sub_pos.mpr h.1)

theorem right_zone (ha : p.α < 0) {y : ℝ} (hy : p.A < y)
    (hd : 0 < Source.D p (z y)) (he : slope p y ≤ p.γ) : s.w.b < z y := by
  have hv := s.h.reg.1.trans hy
  have hz := z_mem hv
  have hx := z_order s.h.reg.1 hy
  have hm : 0 < Source.M p (z y) := by
    have := hz.1
    have := sub_pos.mpr hz.2
    have := sub_pos.mpr s.one
    have : 0 < z y-p.p := sub_pos.mpr hx
    unfold Source.M
    positivity
  rw [s.slope_z hv hy.ne'] at he
  have hh : 0 < WeakPower.Z s.w (z y) := pos_of_mul_pos_right
    (show 0 < (p.β*(1-p.p))*WeakPower.Z s.w (z y) by linarith only [he,mul_neg_of_neg_of_pos ha hm])
    (mul_pos s.hβ (sub_pos.mpr s.one)).le
  exact sub_pos.mp (pos_of_mul_pos_right ((div_pos_iff_of_pos_right (sub_pos.mpr hx)).mp hh) (s.H_pos hz).le)

theorem excess (ha : p.α < 0) (hq : p.q ≤ p.p) {x : ℝ} (hx : x ∈ Ioo 0 1)
    (hd : 0 < Source.D p x) (he : x < p.p ∧ x < s.w.b ∨ p.p < x ∧ s.w.b < x) :
    0 < p.α*(1-p.p)*WeakPower.Z s.w x*s.poleRatioD x :=
  mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ha (sub_pos.mpr s.one))
    (s.Z_pos hx he)) (s.ratio_neg hx hq hd he)

theorem c_left (ha : p.α < 0) (hq : p.q ≤ p.p) {x : ℝ} (hx : x ∈ Ioo 0 p.A) (hb : z x < s.w.b) :
    (slope p x-p.γ)*s.logZ x < C2 p x := by
  have hv := z_order hx.1 hx.2
  have hd := s.pole_left hv hq
  rw [s.log_identity hx.1 hx.2.ne hb.ne hd]
  exact lt_sub_iff_add_lt.mpr (add_lt_of_neg_right _
    (div_neg_of_pos_of_neg (s.excess ha hq (z_mem hx.1) hd (.inl ⟨hv,hb⟩)) (B_left hx)))

theorem c_right (ha : p.α < 0) (hq : p.q ≤ p.p) {y : ℝ} (hy : p.A < y)
    (hd : 0 < Source.D p (z y)) (hb : s.w.b < z y) :
    C2 p y < (slope p y-p.γ)*s.logZ y := by
  have hv := s.h.reg.1.trans hy
  rw [s.log_identity hv hy.ne' hb.ne' hd]
  exact sub_lt_self _ (div_pos (s.excess ha hq (z_mem hv) hd (.inr ⟨z_order s.h.reg.1 hy,hb⟩)) (s.B_right hy))

theorem slope_fall (ha : p.α < 0) (hq : p.q ≤ p.p) {y : ℝ} (hy : p.A < y)
    (hw : 0 < W p y) (he : slope p y = p.γ) : C2 p y < 0 := by
  rcases lt_or_ge 0 (p.k*p.A+p.q*y) with h | h
  · have hd : 0 < Source.D p (z y) := by
      rw [s.pole_num (s.h.reg.1.trans hy)]
      have := s.h.reg.1
      have := this.trans hy
      positivity
    have hh := s.c_right ha hq hy hd (s.right_zone ha hy hd he.le)
    rwa [he,sub_self,zero_mul] at hh
  have hn : p.q < 0 := neg_of_mul_neg_left (by linarith only [h,mul_pos s.h.hk s.h.reg.1]) (s.h.reg.1.trans hy).le
  exact s.far_negative hy hn h hw.le he.le

theorem zone_order (ha : p.α < 0) (hq : p.q ≤ p.p) {x y : ℝ} (hx : x ∈ Ioo 0 p.A)
    (hy : p.A < y) (hd : 0 < Source.D p (z y)) (he : slope p y = slope p x) :
    WeakPower.Z s.w (z x) < WeakPower.Z s.w (z y) := by
  have hu := s.h.reg.1.trans hy
  have hM {v : ℝ} (hv : 0 < v) (hD : 0 < Source.D p (z v)) :
      0 < (1-p.p)^2*(z v)^2*(1-z v)*Source.D p (z v) := by
    have := sub_pos.mpr s.one
    have := (z_mem hv).1
    have := sub_pos.mpr (z_mem hv).2
    positivity
  have hl := z_order hx.1 hx.2
  have h₁ : Source.M p (z x) < 0 := div_neg_of_pos_of_neg (hM hx.1 (s.pole_left hl hq))
    (Odd.pow_neg (⟨1,rfl⟩ : Odd (3:ℕ)) (sub_neg.mpr hl))
  have h₂ : 0 < Source.M p (z y) := div_pos (hM hu hd) (pow_pos (sub_pos.mpr (z_order s.h.reg.1 hy)) _)
  rw [s.slope_z hu hy.ne',s.slope_z hx.1 hx.2.ne] at he
  apply (mul_lt_mul_iff_left₀ (mul_pos s.hβ (sub_pos.mpr s.one))).mp
  linarith only [he,mul_pos_of_neg_of_neg ha h₁,mul_neg_of_neg_of_pos ha h₂]

theorem cubic_base (hb : p.p ≤ s.w.b) {x : ℝ} (_hx : x ∈ Ioo 0 1)
    (he : x < p.p ∨ s.w.b < x) : WeakPower.g s.w x ≤ WeakPower.D s.w x := by
  have hh : 1/(x-p.p) ≤ 1/(x-s.w.b) := by
    rcases he with h|h
    · rw [show x-p.p=-(p.p-x) by ring,show x-s.w.b=-(s.w.b-x) by ring,div_neg,div_neg,neg_le_neg_iff]
      exact one_div_le_one_div_of_le (sub_pos.mpr h) (sub_le_sub_right hb _)
    exact one_div_le_one_div_of_le (sub_pos.mpr h) (sub_le_sub_left hb _)
  unfold WeakPower.D WeakPower.r
  linarith only [hh]

theorem near_order (ha : p.α < 0) (hb : p.p ≤ s.w.b) (hp : eta p ≤ p.p)
    {x y ν : ℝ} (hx : x ∈ Ioo 0 p.A) (hy : p.A < y) (hν : ν ∈ Ioo 0 1)
    (hh : ν*height p x < height p y) (hd : 0 < Source.D p (z y)) (he : slope p y = slope p x) :
    ν*C2 p y < C2 p x := by
  have hq : p.q ≤ p.p := by unfold eta at hp;linarith [s.h.hi]
  have hs := s.left_cap hb hx
  have hl : z x < p.p := z_order hx.1 hx.2
  have hr := s.right_zone ha hy hd (he.trans_lt hs).le
  have h₁ := z_mem hx.1
  have h₂ := z_mem (s.h.reg.1.trans hy)
  have hL : s.H (z x) ≤ WeakPower.Z s.w (z x) := by
    apply (le_div_iff_of_neg (sub_neg.mpr hl)).mpr
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hb _) (s.H_pos h₁).le
  have hR : WeakPower.Z s.w (z y) ≤ s.H (z y) := by
    apply (div_le_iff₀ (sub_pos.mpr (hb.trans_lt hr))).mpr
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hb _) (s.H_pos h₂).le
  have hlog := s.log_order hp hx hy hν hh ((hL.trans (s.zone_order ha hq hx hy hd he).le).trans hR)
  have hx' : s.logZ x ≤ s.logH x :=
    div_le_div_of_nonpos_right (s.cubic_base hb h₁ (.inl hl)) (B_left hx).le
  have hy' : s.logH y ≤ s.logZ y :=
    div_le_div_of_nonneg_right (s.cubic_base hb h₂ (.inr hr)) (s.B_right hy).le
  have hg := (hx'.trans_lt hlog).trans_le (mul_le_mul_of_nonneg_left hy' hν.1.le)
  have h₃ := s.c_right ha hq hy hd hr
  rw [he] at h₃
  linarith only [s.c_left ha hq hx (hl.trans_le hb),mul_lt_mul_of_pos_left h₃ hν.1,
    mul_lt_mul_of_neg_left hg (sub_neg.mpr hs)]

end FourCycles.Saddle.CommonSource
