module

public import FourCycles.PeakRatio

@[expose] public section

/-!
# Comparison of the two heights at equal U (Lemma 5.1)

Rolle's theorem gives an intermediate pair with stationary height
difference. Its side ratios put H(d)/H(a) strictly above one when
p < b. This avoids taking a derivative at the maximum of U.
-/

namespace FourCycles.Saddle.Shape

open Set
noncomputable section
variable {p : Params} (w : Shape p)

def X (y : ℝ) := 1+(w.b-p.p)/(z y-w.b)
def Δ (y : ℝ) := height p y - height p (w.peak.partner y)
def δ (y : ℝ) := w.X y - w.ratio y*w.X (w.peak.partner y)
def rate (y : ℝ) := -w.UD y*(1+p.A)/w.H y

theorem rate_pos (hp : p.saddleRange) {n : ℝ} (s : w.peak.Pair n) : 0 < w.rate n :=
  div_pos (mul_pos (neg_pos.mpr (w.peak.falls n s.right)) (by linarith [hp.1]))
    (w.H_pos (w.B_pos.trans s.right))

theorem speed (hp : p.saddleRange) {y : ℝ} (hy : 0 < y) (hz : z y ≠ w.b) :
    heightD p y = w.rate y * w.X y := by
  have hb := sub_ne_zero.mpr hz
  have hv := (z_mem hy).1.ne'
  have hc := (sub_pos.mpr ((z_mem hy).2.trans_le w.c_ge)).ne'
  have hA := hp.1
  unfold rate H UD X heightD
  field_simp
  unfold z Params.p
  field_simp
  ring

theorem Δd (hp : p.saddleRange) {n : ℝ} (s : w.peak.Pair n) :
    HasDerivAt w.Δ (w.rate n * w.δ n) n := by
  obtain ⟨hl,hu,_⟩ := w.positions s
  have hn := w.B_pos.trans s.right
  have hd := (height_derivative p hp hn).sub ((height_derivative p hp s.left.1).comp n s.dpartner)
  have hD : w.UD (w.peak.partner n) ≠ 0 := (w.peak.rises _ s.left).ne'
  have hu' := (w.H_pos hn).ne'
  have hl' := (w.H_pos s.left.1).ne'
  convert! hd using 1
  change _ = heightD p n - heightD p (w.peak.partner n) * (w.UD n / w.UD (w.peak.partner n))
  rw [w.speed hp hn hu.ne',w.speed hp s.left.1 hl.ne]
  unfold rate δ ratio
  field_simp
  ring

theorem Δcont (hp : p.saddleRange) {n : ℝ} (s : w.peak.Pair n) :
    ContinuousOn w.Δ (Icc w.peak.b n) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | h
  · have he := (height_derivative p hp w.peak.pos).continuousAt
    exact he.continuousWithinAt.sub (he.comp_continuousWithinAt_of_eq (s.cont _ ht) w.peak.partner_b)
  exact (w.Δd hp (s.shrink ⟨h,ht.2⟩)).continuousAt.continuousWithinAt

theorem mean (hp : p.saddleRange) {n : ℝ} (s : w.peak.Pair n) :
    ∃ t ∈ Ioo w.peak.b n, w.δ t * (w.rate t*(n-w.peak.b)) = w.Δ n := by
  obtain ⟨t,ht,h⟩ := exists_hasDerivAt_eq_slope w.Δ (fun x => w.rate x*w.δ x)
    s.right (w.Δcont hp s) (fun x hx => w.Δd hp (s.shrink ⟨hx.1,hx.2.le⟩))
  have h₀ : w.Δ w.peak.b = 0 := by simp [Δ]
  rw [h₀,sub_zero,eq_div_iff (sub_pos.mpr s.right).ne'] at h
  exact ⟨t,ht,by rw [← mul_assoc,mul_comm (w.δ t),h]⟩

theorem X_left {x : ℝ} : w.X x = 1 - (w.b-p.p)/(w.b-z x) := by
  rw [X,show z x-w.b = -(w.b-z x) by ring,div_neg,sub_eq_add_neg (1 : ℝ)]

theorem small (hp : p.saddleRange) {n : ℝ} (s : w.peak.Pair n)
    (hc : 1 < w.c) (hb : 3*w.b ≤ 2*w.c) (hl : w.b ≤ p.p) : w.Δ n < 0 := by
  obtain ⟨t,ht,he⟩ := w.mean hp s
  have r := s.shrink ⟨ht.1,ht.2.le⟩
  have hg := w.ratio_large hc hb r
  obtain ⟨h₁,h₂,_⟩ := w.positions r
  have hr : w.X t ≤ 1 := add_le_of_nonpos_right
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl) (sub_nonneg.mpr h₂.le))
  have hh : 1 ≤ w.X (w.peak.partner t) := le_add_of_nonneg_right
    (div_nonneg_of_nonpos (sub_nonpos.mpr hl) (sub_nonpos.mpr h₁.le))
  have hd : w.δ t < 0 := sub_neg.mpr (hr.trans_lt (hg.trans_le
    (le_mul_of_one_le_right (by linarith) hh)))
  rw [← he]
  exact mul_neg_of_neg_of_pos hd (mul_pos (w.rate_pos hp r) (sub_pos.mpr s.right))

theorem drop (hp : p.saddleRange) {n : ℝ} (s : w.peak.Pair n)
    (hc : 1 < w.c) (hl : p.p < w.b) (heq : w.Δ n = 0) : w.δ n < 0 := by
  obtain ⟨t,ht,he⟩ := w.mean hp s
  have r := s.shrink ⟨ht.1,ht.2.le⟩
  have he' := sub_eq_zero.mp ((mul_eq_zero.mp (he.trans heq)).resolve_right
    (mul_pos (w.rate_pos hp r) (sub_pos.mpr s.right)).ne')
  obtain ⟨h₁,h₂,_⟩ := w.positions r
  have hr : 1 < w.X t := lt_add_of_pos_right _ (div_pos (sub_pos.mpr hl) (sub_pos.mpr h₂))
  have hh : w.X (w.peak.partner t) < 1 :=
    add_lt_of_neg_right _ (div_neg_of_pos_of_neg (sub_pos.mpr hl) (sub_neg.mpr h₁))
  have hn := w.B_pos.trans ht.1
  have hp₀ : 0 < w.ratio t := div_pos (w.H_pos hn) (w.H_pos r.left.1)
  have hg : 1 < w.ratio t := (hr.trans_eq he').trans (mul_lt_of_lt_one_right hp₀ hh)
  have hy := pos_of_mul_pos_right ((zero_lt_one.trans hr).trans_eq he') hp₀.le
  have hR := w.ratio_later hc s ht hg
  have hf : w.X n < w.X t := by
    unfold X
    gcongr
    exact z_order hn ht.2
  have hb : w.X (w.peak.partner t) ≤ w.X (w.peak.partner n) := by
    rw [w.X_left,w.X_left]
    gcongr
    exact (z_order s.left.1 (s.left_lt ht)).le
  exact sub_neg.mpr ((hf.trans_eq he').trans (mul_lt_mul hR hb hy (hp₀.trans hR).le))

theorem slopes (hp : p.saddleRange) {l n : ℝ} (hl : 0 < l) (hlA : l < p.A)
    (hAn : p.A < n) (he : height p l = height p n) (hu : w.U l = w.U n)
    (hc : 1 < w.c) (hb : p.p < w.b) :
    w.UD n / heightD p n < w.UD l / heightD p l := by
  obtain ⟨s,h⟩ := w.peak.pair_of_eq hl (hlA.trans hAn) hu
  have hv := w.drop hp s hc hb (by rw [Δ,h,he,sub_self])
  have hn := hp.1.trans hAn
  have hh := w.Δd hp s
  have hm := (height_derivative p hp hn).sub ((height_derivative p hp s.left.1).comp n s.dpartner)
  have hdiff : w.rate n * w.δ n =
      heightD p n - heightD p l * (w.UD n / w.UD l) := by
    rw [← h]
    exact hh.unique hm
  have hr : 0 < w.UD l := w.peak.rises l (h ▸ s.left)
  have h₁ := heightD_left p hl hlA
  have h₂ := heightD_right p hn hAn
  have hd : heightD p n * w.UD l < heightD p l * w.UD n := by
    apply (lt_div_iff₀ hr).mp
    rw [mul_div_assoc,← sub_neg,← hdiff]
    exact mul_neg_of_pos_of_neg (w.rate_pos hp s) hv
  rw [div_lt_iff₀ h₂,div_mul_eq_mul_div,lt_div_iff_of_neg h₁]
  linarith only [hd]
end
end FourCycles.Saddle.Shape
