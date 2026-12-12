module

public import FourCycles.CubicMirrorMoment

@[expose] public section

/-!
# The limiting polynomial scale at turn slope 2/9

Here the ratio of the two odd moments tends to 1/7.
The closure integral is positive if the scale is ≥ 1/16.
A uniform bound of 1/16 is strictly smaller than the
threshold 1/15 for the leading rate difference.
-/

noncomputable section
namespace FourCycles.Cubic.Moment

open Set MeasureTheory
open scoped Interval

variable {q : Data} {x : ℝ}

structure Border (q : Data) : Prop extends q.Closed where
  ylo : 7/50 ≤ q.y
  yhi : q.y ≤ 18/125
  Hlo : 99/100 ≤ q.H
  Hhi : q.H ≤ 101/100
  small : q.b^2 ≤ 1/100000
  upper : q.A ≤ 101/100

namespace Border
variable (h : Border q) (ha : 1/16 ≤ q.A)
include h

theorem scale_bound (hx : x ∈ Icc 0 1) {a : ℝ} (hu : a ≤ q.A) :
    a*(1-x)+(99/100)*x ≤ q.S x ∧ q.S x ≤ 101/100 := by
  have he := sub_nonneg.mpr hx.2
  unfold Data.S
  exact ⟨add_le_add (mul_le_mul_of_nonneg_right hu he) (mul_le_mul_of_nonneg_right h.Hlo hx.1),
    by linarith only [mul_le_mul_of_nonneg_right h.upper he,mul_le_mul_of_nonneg_right h.Hhi hx.1]⟩

include ha in
theorem bounds (hx : x ∈ Icc 0 1) :
    (99/100)*q.S (x^2)^2 ≤ q.D x ∧ q.D x ≤ q.S (x^2)^2 := by
  have h₂ : x^2 ∈ Icc (0:ℝ) 1 := ⟨sq_nonneg x,by nlinarith only [hx.1,hx.2]⟩
  have h₃ : (x^2-q.y)^2 ≤ 1 := by
    have hl : -1 ≤ x^2-q.y := by linarith only [h₂.1,q.middle.2]
    have hu : x^2-q.y ≤ 1 := by linarith only [h₂.2,q.middle.1]
    nlinarith only [hl,hu]
  have hs := (h.scale_bound h₂ ha).1
  have he : 1/16 ≤ q.S (x^2) := by linarith only [hs,h₂.1]
  have hv : q.b^2*x^2*(x^2-q.y)^2 ≤ 1/100000 := by
    calc
      _ ≤ q.b^2*x^2*1 := mul_le_mul_of_nonneg_left h₃ (by positivity)
      _ ≤ q.b^2 := by nlinarith only [mul_le_mul_of_nonneg_left h₂.2 (sq_nonneg q.b)]
      _ ≤ _ := h.small
  unfold Data.D
  exact ⟨by nlinarith only [he,hv],sub_le_self _ (by positivity)⟩

include ha in
theorem negative {k : ℝ} (hk : 0 < k) (hy : q.y^2 ≤ 4*k*(99/100)*q.A*q.S q.y) (hx : x ∈ Icc 0 1) :
    -k ≤ q.j x := by
  have hs : 0 < q.S q.y := by
    have he := (h.scale_bound q.middle ha).1
    linarith only [he,h.ylo]
  have hh : 0 < 4*q.A*q.S q.y := mul_pos (mul_pos (by norm_num) q.pos) hs
  have he : 4*q.A*q.S q.y * (x^2*(q.y-x^2)) ≤ q.y^2*q.S (x^2)^2 := by
    have hg := sq_nonneg (q.A*(q.y-x^2)-x^2*q.S q.y)
    unfold Data.S at hg ⊢
    linarith only [hg]
  rw [Data.j,le_div_iff₀ (h.valid _ hx)]
  apply (mul_le_mul_iff_of_pos_left hh).mp
  have hv := mul_le_mul_of_nonneg_right hy (sq_nonneg (q.S (x^2)))
  have hu := mul_le_mul_of_nonneg_left (h.bounds ha hx).1 (mul_pos hh hk).le
  linarith only [he,hv,hu]

include ha in
theorem small_negative (hx : x ∈ Icc 0 1) : -(9/20) ≤ q.j x := by
  apply h.negative ha (by norm_num) _ hx
  have hy := (h.scale_bound q.middle ha).1
  have hs : 19/100 ≤ q.S q.y := by linarith only [hy,h.ylo]
  have he := mul_le_mul ha hs (by norm_num) q.pos.le
  nlinarith only [he,h.ylo,h.yhi]

include ha in
theorem large_negative (hb : 1/10 ≤ q.A) (hx : x ∈ Icc 0 1) : -(1/4) ≤ q.j x := by
  apply h.negative ha (by norm_num) _ hx
  have hy := (h.scale_bound q.middle hb).1
  have hs : 22/100 ≤ q.S q.y := by linarith only [hy,h.ylo]
  have he := mul_le_mul hb hs (by norm_num) q.pos.le
  nlinarith only [he,h.ylo,h.yhi]

include ha in
theorem positive (hx : x ∈ Icc (2/5) 1) :
    (9/10)*x^2*(x^2-3/20) ≤ q.j x := by
  have hx' : x ∈ Icc 0 1 := ⟨by linarith only [hx.1],hx.2⟩
  have h₂ : x^2 ∈ Icc (0:ℝ) 1 := ⟨sq_nonneg x,by nlinarith only [hx.1,hx.2]⟩
  have h₃ : 0 ≤ x^2*(x^2-3/20) := mul_nonneg h₂.1 (by nlinarith only [hx.1])
  have he := h.scale_bound h₂ ha
  have hd := (h.bounds ha hx').2
  have hd' : (9/10)*q.D x ≤ 1 := by nlinarith only [he.1,he.2,h₂.1,hd]
  rw [Data.j,le_div_iff₀ (h.valid _ hx')]
  linarith only [mul_le_mul_of_nonneg_left h.yhi h₂.1,mul_le_mul_of_nonneg_left hd' h₃,h₂.1]

include ha in
theorem small_positive (hb : q.A ≤ 1/10) (hx : x ∈ Icc (3/5) 1) :
    2/5 ≤ q.j x ∧ (4/5 ≤ x → 3/5 ≤ q.j x) := by
  have hx' : x ∈ Icc 0 1 := ⟨by linarith only [hx.1],hx.2⟩
  have h₂ : x^2 ∈ Icc (0:ℝ) 1 := ⟨sq_nonneg x,by nlinarith only [hx.1,hx.2]⟩
  have he := (h.scale_bound h₂ ha).1
  have hs : 0 ≤ q.S (x^2) := by linarith only [he,h₂.1]
  have hu : q.S (x^2) ≤ 1/10+(91/100)*x^2 := by
    unfold Data.S
    linarith only [mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr h₂.2),mul_le_mul_of_nonneg_right h.Hhi h₂.1]
  have H {k c : ℝ} (hk : 0 ≤ k) (hS : q.S (x^2) ≤ c*x^2) (hy : q.y ≤ (1-k*c^2)*x^2) :
      k ≤ q.j x := by
    have hv := (h.bounds ha hx').2.trans (pow_le_pow_left₀ hs hS 2)
    rw [Data.j,le_div_iff₀ (h.valid _ hx')]
    linarith only [mul_le_mul_of_nonneg_left hv hk,mul_le_mul_of_nonneg_left hy h₂.1]
  constructor
  · exact H (c := 6/5) (by norm_num) (by nlinarith only [hu,hx.1]) (by nlinarith only [h.yhi,hx.1])
  intro hh
  exact H (c := 11/10) (by norm_num) (by nlinarith only [hu,hh]) (by nlinarith only [h.yhi,hh])
end Border


private theorem poly_area : 1/10 < (∫ x in (2/5:ℝ)..1, (9/10)*x^2*(x^2-3/20)) := by
  let f := fun x : ℝ => (9/10)*(x^5/5-x^3/20)
  have hd (x : ℝ) : HasDerivAt f ((9/10)*x^2*(x^2-3/20)) x := by
    apply (((((hasDerivAt_id' x).pow 5).div_const 5).sub
      (((hasDerivAt_id' x).pow 3).div_const 20)).const_mul (9/10)).congr_deriv
    norm_num; ring
  have hc : Continuous (fun x : ℝ => (9/10)*x^2*(x^2-3/20)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable _ _)]
  norm_num [f]

theorem Border.bound (h : Border q) : q.A < 1/16 := by
  by_contra! ha
  let J := fun l u : ℝ => ∫ x in l..u, q.j x
  have hi {l u : ℝ} (hl : 0 ≤ l) (hlu : l ≤ u) (hu : u ≤ 1) :
      IntervalIntegrable q.j volume l u := by
    apply h.toClosed.int.1.mono_set
    simp only [uIcc_of_le hlu,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc hl hu
  have he {l v u : ℝ} (hl : 0 ≤ l) (hlv : l ≤ v) (hvu : v ≤ u) (hu : u ≤ 1) :
      J l v+J v u = J l u :=
    intervalIntegral.integral_add_adjacent_intervals (hi hl hlv (hvu.trans hu)) (hi (hl.trans hlv) hvu hu)
  have hg {c l u : ℝ} (hl : 0 ≤ l) (hlu : l ≤ u) (hu : u ≤ 1)
      (hc : ∀ x ∈ Icc l u, c ≤ q.j x) : (u-l)*c ≤ J l u := by
    have hh := intervalIntegral.integral_mono_on hlu intervalIntegrable_const (hi hl hlu hu) hc
    simpa only [intervalIntegral.integral_const,smul_eq_mul] using hh
  have hz : J 0 (2/5)+J (2/5) 1 = 0 :=
    (he le_rfl (by norm_num) (by norm_num) le_rfl).trans h.zero
  rcases le_total (1/10) q.A with hb|hb
  · have h₁ : (2/5-0)*(-(1/4)) ≤ J 0 (2/5) := hg le_rfl (by norm_num) (by norm_num)
      (fun _ hx => h.large_negative ha hb ⟨hx.1,hx.2.trans (by norm_num)⟩)
    have hc : Continuous (fun x : ℝ => (9/10)*x^2*(x^2-3/20)) := by fun_prop
    have h₂ : 1/10 < J (2/5) 1 := poly_area.trans_le (intervalIntegral.integral_mono_on
      (by norm_num) (hc.intervalIntegrable _ _) (hi (by norm_num) (by norm_num) le_rfl)
        (fun _ hx => h.positive ha hx))
    linarith only [hz,h₁,h₂]
  have h₁ : (2/5-0)*(-(9/20)) ≤ J 0 (2/5) := hg le_rfl (by norm_num) (by norm_num)
    (fun _ hx => h.small_negative ha ⟨hx.1,hx.2.trans (by norm_num)⟩)
  have h₂ : (3/5-2/5)*0 ≤ J (2/5) (3/5) := by
    apply hg (by norm_num) (by norm_num) (by norm_num)
    intro x hx
    have hk : 0 ≤ x^2-3/20 := by nlinarith only [hx.1]
    exact le_trans (by positivity) (h.positive ha ⟨hx.1,hx.2.trans (by norm_num)⟩)
  have h₃ : (4/5-3/5)*(2/5) ≤ J (3/5) (4/5) := hg (by norm_num) (by norm_num) (by norm_num)
    (fun _ hx => (h.small_positive ha hb ⟨hx.1,hx.2.trans (by norm_num)⟩).1)
  have h₄ : (1-4/5)*(3/5) ≤ J (4/5) 1 := hg (by norm_num) (by norm_num) le_rfl
    (fun _ hx => (h.small_positive ha hb ⟨le_trans (by norm_num) hx.1,hx.2⟩).2 hx.1)
  have e₁ : J (2/5) (3/5)+J (3/5) 1 = J (2/5) 1 := he (by norm_num) (by norm_num) (by norm_num) le_rfl
  have e₂ : J (3/5) (4/5)+J (4/5) 1 = J (3/5) 1 := he (by norm_num) (by norm_num) (by norm_num) le_rfl
  linarith only [hz,h₁,h₂,h₃,h₄,e₁,e₂]

end FourCycles.Cubic.Moment
