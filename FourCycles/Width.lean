module

public import FourCycles.FlightSlope

@[expose] public section

/-!
# Comparison of widths at a common loss area (§6)

The middle segment may end at a cut. Derivatives and reciprocal
products are only used on the open interval. In the unrestricted
comparison it suffices to test the slope at equal force.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace FourCycles.Width

open Excursion

/-- Crossings of q through zero point up while f is nonnegative.
The sign of f' agrees with their common strict sign. -/
theorem order {f q : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn f (Icc a b))
    (hq : ∀ x ∈ Ioo a b, DifferentiableAt ℝ q x)
    (hup : ∀ x ∈ Ioo a b, 0 ≤ f x → 0 < q x → 0 < deriv f x)
    (hdn : ∀ x ∈ Ioo a b, f x ≤ 0 → q x < 0 → deriv f x < 0)
    (cross : ∀ x ∈ Ioo a b, 0 ≤ f x → q x = 0 → 0 < deriv q x)
    (hi : ∀ x ∈ Ioo a b, ∃ y ∈ Ioo a x, f y < 0) (he : f b ≤ 0) :
    ∀ x ∈ Ioo a b, f x < 0 := by
  have hn (x : ℝ) (hx : x ∈ Ioo a b) : f x ≤ 0 := by
    by_contra! hxp
    obtain ⟨y, hy, hy'⟩ := hi x hx
    have hcy := hc.mono (Icc_subset_Icc_left hy.1.le)
    obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨x, hy.2.le, hx.2.le⟩ hcy
    have hp : 0 < f t := hxp.trans_le (hmax ⟨hy.2.le, hx.2.le⟩)
    have ht' : t ∈ Ioo y b :=
      ⟨ht.1.lt_of_ne (by rintro rfl; exact hy'.not_gt hp),
        ht.2.lt_of_ne (by rintro rfl; exact he.not_gt hp)⟩
    have ht'' : t ∈ Ioo a b := ⟨hy.1.trans ht'.1, ht'.2⟩
    have hz := (hmax.isLocalMax (Icc_mem_nhds ht'.1 ht'.2)).deriv_eq_zero
    have hct := hcy.mono (Icc_subset_Icc_right ht.2)
    let S := Icc y t ∩ f ⁻¹' Iic 0
    have hs : IsCompact S := isCompact_Icc.of_isClosed_subset
      (hct.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
    obtain ⟨r, hr, hlast⟩ := hs.exists_isMaxOn ⟨y, ⟨le_rfl, ht.1⟩, hy'.le⟩ continuousOn_id
    have hrt : r < t := hr.1.2.lt_of_ne (by rintro rfl; exact hp.not_ge hr.2)
    have hr' : r ∈ Ioo a b := ⟨hy.1.trans_le hr.1.1, hrt.trans ht'.2⟩
    have hval (s : ℝ) (hs : s ∈ Ioc r t) : 0 < f s := by
      by_contra! hs'
      exact hs.1.not_ge (hlast ⟨⟨hr.1.1.trans hs.1.le, hs.2⟩, hs'⟩)
    have hf : f r = 0 := by
      rcases (show f r ≤ 0 from hr.2).lt_or_eq with h | h
      · obtain ⟨s, hs, hz⟩ := intermediate_value_Icc hrt.le
          (hct.mono (Icc_subset_Icc_left hr.1.1)) ⟨h.le, hp.le⟩
        have hrs := hs.1.lt_of_ne (by rintro rfl; exact h.ne hz)
        exact ((hval s ⟨hrs, hs.2⟩).ne' hz).elim
      · exact h
    have hqr : 0 ≤ q r := by
      by_contra! h
      have hd := hdn r hr' hf.le h
      have hv := eventually_nhdsWithin_sign_eq_of_deriv_pos
        (show 0 < deriv (-f) r by rw [deriv.neg]; exact neg_pos.mpr hd)
        (show (-f) r = 0 by simp [hf])
      have hl : ∀ᶠ s : ℝ in 𝓝[>] r, s ∈ Ioo r t := Ioo_mem_nhdsGT hrt
      obtain ⟨s, hs, hs'⟩ := (hl.and (hv.filter_mono nhdsWithin_le_nhds)).exists
      rw [sign_pos (sub_pos.mpr hs.1), sign_eq_one_iff] at hs'
      exact (hval s ⟨hs.1, hs.2.le⟩).not_ge (neg_pos.mp hs').le
    have hi' : Icc r t ⊆ Ioo a b := fun s hs =>
      ⟨hr'.1.trans_le hs.1, hs.2.trans_lt ht'.2⟩
    have hq' : 0 < q t := by
      refine upcross hrt (fun s hs => hq s (hi' hs)) (fun s hs => cross s (hi' hs) ?_) hqr
      rcases hs.1.eq_or_lt with e | e
      · rw [← e, hf]
      · exact (hval s ⟨e, hs.2⟩).le
    exact (hup t ht'' hp.le hq').ne' hz
  intro x hx
  rcases (hn x hx).lt_or_eq with h | h
  · exact h
  have hm : IsLocalMax f x := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact (hn y hy).trans_eq h.symm
  have hq₀ : q x = 0 := by
    rcases lt_trichotomy (q x) 0 with hq' | hq' | hq'
    · exact ((hdn x hx h.le hq').ne hm.deriv_eq_zero).elim
    · exact hq'
    · exact ((hup x hx h.ge hq').ne' hm.deriv_eq_zero).elim
  have hv := eventually_nhdsWithin_sign_eq_of_deriv_pos (cross x hx h.ge hq₀) hq₀
  have hs : ∀ᶠ y : ℝ in 𝓝[<] x, a < y ∧ q y < 0 := by
    filter_upwards [Ioo_mem_nhdsLT hx.1, hv.filter_mono nhdsWithin_le_nhds] with y hy hy'
    rw [sign_neg (sub_neg.mpr hy.2), sign_eq_neg_one_iff] at hy'
    exact ⟨hy.1, hy'⟩
  obtain ⟨r, hr, hs⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp hs
  have har := (hs ⟨le_rfl, hr⟩).1
  have hh : StrictAntiOn f (Icc r x) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (hc.mono (Icc_subset_Icc har.le hx.2.le))
    rw [interior_Icc]
    intro t ht
    have hit : t ∈ Ioo a b := ⟨har.trans ht.1, ht.2.trans hx.2⟩
    exact hdn t hit (hn t hit) (hs ⟨ht.1.le, ht.2⟩).2
  exact (hh ⟨le_rfl, hr.le⟩ ⟨hr.le, le_rfl⟩ hr).trans_le (hn r ⟨har, hr.trans hx.2⟩)

/-- Position-independent data on one segment in the area variable. -/
structure Segment (a : ℝ) where
  W : ℝ → ℝ
  Z : ℝ → ℝ
  Q : ℝ → ℝ
  slope : ℝ → ℝ
  α : ℝ → ℝ
  τ : ℝ → ℝ
  Wc : ContinuousOn W (Icc 0 a)
  αc : ContinuousOn α (Icc 0 a)
  τc : ContinuousOn τ (Icc 0 a)
  Wp : ∀ t ∈ Ioo 0 a, 0 < W t
  Zp : ∀ t ∈ Ioo 0 a, 0 < Z t
  Ze : ∀ t ∈ Ioo 0 a, Z t = W t ^ 2 / 4 - (a - t) ^ 2 / W t ^ 2
  Wd : ∀ t ∈ Ioo 0 a, HasDerivAt W (-Q t / Z t) t
  Qd : ∀ t ∈ Ioo 0 a, HasDerivAt Q (slope t / W t) t
  αd : ∀ t ∈ Ioo 0 a, HasDerivAt α (1 / W t) t
  τd : ∀ t ∈ Ioo 0 a, HasDerivAt τ (1 / Z t) t

namespace Segment

variable {a : ℝ} (e i : Segment a)

def duration : ℝ := e.τ a - e.τ 0

theorem Z_lt {t : ℝ} (ht : t ∈ Ioo 0 a) (hw : e.W t < i.W t) : e.Z t < i.Z t := by
  rw [e.Ze t ht, i.Ze t ht]
  have h := pow_lt_pow_left₀ hw (e.Wp t ht).le (by norm_num : 2 ≠ 0)
  have h' : (a - t)^2 / i.W t ^ 2 ≤ (a - t)^2 / e.W t ^ 2 :=
    div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos (e.Wp t ht)) h.le
  linarith

theorem Z_le {t : ℝ} (ht : t ∈ Ioo 0 a) (hw : e.W t ≤ i.W t) : e.Z t ≤ i.Z t := by
  rcases hw.eq_or_lt with he | he
  · rw [e.Ze t ht, i.Ze t ht, he]
  · exact (e.Z_lt i ht he).le

/-- Unrestricted width test. Slopes need only be compared at a
positive force equality and nonnegative width difference. -/
theorem lt_of_slope
    (hQ : ∀ t ∈ Ioo 0 a, 0 < e.Q t)
    (hi : ∀ t ∈ Ioo 0 a, ∃ s ∈ Ioo 0 t, e.W s < i.W s)
    (he : e.W a ≤ i.W a)
    (test : ∀ t ∈ Ioo 0 a, i.W t ≤ e.W t → i.Q t = e.Q t →
      0 < i.slope t ∧ e.slope t < i.slope t) :
    ∀ t ∈ Ioo 0 a, e.W t < i.W t := by
  have hw (t : ℝ) (ht : t ∈ Ioo 0 a) := (e.Wd t ht).sub (i.Wd t ht)
  have hq (t : ℝ) (ht : t ∈ Ioo 0 a) := (i.Qd t ht).sub (e.Qd t ht)
  have H : ∀ t ∈ Ioo 0 a, (e.W - i.W) t < 0 := by
    refine order (e.Wc.sub i.Wc) (fun t ht => (hq t ht).differentiableAt) ?_ ?_ ?_ ?_
      (sub_nonpos.mpr he)
    · intro t ht h h'
      rw [(hw t ht).deriv, neg_div, neg_div]
      have hl := div_le_div_of_nonneg_left (hQ t ht).le (i.Zp t ht)
        (i.Z_le e ht (sub_nonneg.mp h))
      have hr := div_lt_div_of_pos_right (sub_pos.mp h') (i.Zp t ht)
      linarith
    · intro t ht h h'
      rw [(hw t ht).deriv, neg_div, neg_div]
      have hl := div_le_div_of_nonneg_left (hQ t ht).le (e.Zp t ht)
        (e.Z_le i ht (sub_nonpos.mp h))
      have hr := div_lt_div_of_pos_right (sub_neg.mp h') (i.Zp t ht)
      linarith
    · intro t ht h h'
      rw [(hq t ht).deriv, sub_pos]
      obtain ⟨hp, hs⟩ := test t ht (sub_nonneg.mp h) (sub_eq_zero.mp h')
      exact (div_lt_div_of_pos_right hs (e.Wp t ht)).trans_le
        (div_le_div_of_nonneg_left hp.le (i.Wp t ht) (sub_nonneg.mp h))
    · intro t ht
      obtain ⟨s, hs, h⟩ := hi t ht
      exact ⟨s, hs, sub_neg.mpr h⟩
  exact fun t ht => sub_neg.mp (H t ht)

theorem duration_lt (ha : 0 < a) (hw : ∀ t ∈ Ioo 0 a, e.W t < i.W t) :
    i.duration < e.duration := by
  have h : StrictMonoOn (e.τ - i.τ) (Icc 0 a) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (e.τc.sub i.τc)
    rw [interior_Icc]
    intro t ht
    change 0 < deriv (e.τ - i.τ) t
    rw [((e.τd t ht).sub (i.τd t ht)).deriv, sub_pos]
    exact one_div_lt_one_div_of_lt (e.Zp t ht) (e.Z_lt i ht (hw t ht))
  have ht := h ⟨le_rfl, ha.le⟩ ⟨ha.le, le_rfl⟩ ha
  simp only [Pi.sub_apply] at ht
  unfold duration
  linarith

end Segment

end FourCycles.Width
