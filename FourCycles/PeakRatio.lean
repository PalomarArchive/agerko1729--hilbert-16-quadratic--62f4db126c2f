module

public import FourCycles.PairShape

@[expose] public section

/-!
# The ratio H(d)/H(a) along an equal-value pair (Lemma 5.1)

Only a finite subinterval of the partner curve is needed. Once the
ratio has risen above one, its derivative stays positive.
-/

namespace FourCycles.Saddle.Shape
open Set
noncomputable section
variable {p : Params} (w : Shape p)

def ρ (x : ℝ) := (2*w.c-3*x)/(w.b-x)
def κ (x : ℝ) := ((1-x)/(w.c-x))*((w.P-x)/(w.c-x))

theorem ν_eq (x : ℝ) : w.ν x = w.ρ x * w.κ x := mul_assoc _ _ _

theorem κ_pos {x : ℝ} (hx : x < w.P) : 0 < w.κ x := by
  have hu := hx.trans_le w.P_le
  have hv := hu.trans_le w.c_ge
  unfold κ; positivity

theorem κ_strict {x y : ℝ} (hc : 1 < w.c) (hxy : x < y) (hy : y < w.P) : w.κ y < w.κ x := by
  have hu := hy.trans_le w.P_le
  have hv := hu.trans hc
  have ht (t : ℝ) (hh : t ≤ 1) : (t-y)/(w.c-y) < (t-x)/(w.c-x) := by
    apply (div_lt_div_iff₀ (sub_pos.mpr hv) (sub_pos.mpr (hxy.trans hv))).mpr
    nlinarith only [mul_pos (sub_pos.mpr hxy) (sub_pos.mpr (hh.trans_lt hc))]
  exact mul_lt_mul (ht 1 le_rfl) (ht _ w.P_le).le (by positivity)
    (div_nonneg (sub_nonneg.mpr (hxy.trans hu).le) (sub_nonneg.mpr (hxy.trans hv).le))

theorem ρ_eq {x : ℝ} (hx : x ≠ w.b) :
    w.ρ x = 3 + (2*w.c-3*w.b)/(w.b-x) := by
  have := sub_ne_zero.mpr hx.symm
  unfold ρ; field_simp; ring

theorem dif_pos {n : ℝ} (hc : 1 < w.c) (hb : 3*w.b ≤ 2*w.c) (s : w.peak.Pair n) :
    0 < w.dif n := by
  obtain ⟨hl,hu,hr⟩ := w.positions s
  have h₁ : 3 ≤ w.ρ (z (w.peak.partner n)) := by
    rw [w.ρ_eq hl.ne]
    exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hl.le))
  have h₂ : w.ρ (z n) ≤ 3 := by
    rw [w.ρ_eq hu.ne']
    exact add_le_of_nonpos_right (div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hb) (by linarith))
  unfold dif
  rw [sub_pos,w.ν_eq,w.ν_eq]
  calc
    _ ≤ 3 * w.κ (z n) := mul_le_mul_of_nonneg_right h₂ (w.κ_pos hr).le
    _ < 3 * w.κ (z (w.peak.partner n)) := mul_lt_mul_of_pos_left (w.κ_strict hc (hl.trans hu) hr) (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_right h₁ (w.κ_pos (hl.trans w.P_gt)).le

theorem ρ_anti {x y : ℝ} (hb : 2*w.c < 3*w.b) (hxy : x < y)
    (hs : y < w.b ∨ w.b < x) : w.ρ y < w.ρ x := by
  have hpos : 0 < (w.b-x)*(w.b-y) := by
    rcases hs with h | h
    · exact mul_pos (by linarith) (by linarith)
    · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have hu := left_ne_zero_of_mul hpos.ne'
  have hv := right_ne_zero_of_mul hpos.ne'
  have he : w.ρ x - w.ρ y = (y-x)*(3*w.b-2*w.c) / ((w.b-x)*(w.b-y)) := by
    unfold ρ; field_simp; ring
  rw [← sub_pos, he]
  exact div_pos (mul_pos (sub_pos.mpr hxy) (sub_pos.mpr hb)) hpos

theorem dif_later {n t : ℝ} (hc : 1 < w.c) (s : w.peak.Pair n) (ht : t ∈ Ioo w.peak.b n)
    (hh : 0 < w.dif t) : 0 < w.dif n := by
  rcases le_or_gt (3*w.b) (2*w.c) with hb | hb
  · exact w.dif_pos hc hb s
  have u := s.shrink ⟨ht.1,ht.2.le⟩
  obtain ⟨al,au,ar⟩ := w.positions s
  obtain ⟨bl,bu,br⟩ := w.positions u
  have hl := z_order s.left.1 (s.left_lt ht)
  have hr := z_order (w.B_pos.trans ht.1) ht.2
  have h₁ := w.ρ_anti hb hl (.inl bl)
  have h₂ := w.ρ_anti hb hr (.inr bu)
  have hs : 0 < w.ρ (z n) := div_pos_of_neg_of_neg (by linarith) (by linarith)
  unfold dif at hh ⊢
  rw [sub_pos,w.ν_eq,w.ν_eq] at hh ⊢
  have hleft : 0 < w.ρ (z (w.peak.partner t)) := pos_of_mul_pos_left
    ((mul_pos (hs.trans h₂) (w.κ_pos br)).trans hh) (w.κ_pos (bl.trans w.P_gt)).le
  exact (mul_lt_mul h₂ (w.κ_strict hc hr ar).le (w.κ_pos ar) (hs.trans h₂).le).trans
    (hh.trans (mul_lt_mul h₁ (w.κ_strict hc hl (bl.trans w.P_gt)).le
      (w.κ_pos (bl.trans w.P_gt)) (hleft.trans h₁).le))

theorem slope {n t : ℝ} (s : w.peak.Pair n) (hl : w.peak.b ≤ t) (hr : t < n) :
    ∃ u ∈ Ioo t n, w.dif u * w.factor u * (n-t) = w.ratio n - w.ratio t := by
  obtain ⟨u,hu,h⟩ := exists_hasDerivAt_eq_slope w.ratio (fun x => w.factor x * w.dif x)
    hr ((w.ratio_cont s).mono (Icc_subset_Icc_left hl))
    (fun x hx => w.ratio_deriv (s.shrink ⟨hl.trans_lt hx.1,hx.2.le⟩))
  rw [eq_div_iff (sub_pos.mpr hr).ne'] at h
  exact ⟨u,hu,by rw [mul_comm (w.dif u),h]⟩

theorem ratio_large {n : ℝ} (hc : 1 < w.c) (hb : 3*w.b ≤ 2*w.c) (s : w.peak.Pair n) :
    1 < w.ratio n := by
  obtain ⟨u,hu,h⟩ := w.slope s le_rfl s.right
  have r := s.shrink ⟨hu.1,hu.2.le⟩
  rw [w.ratio_b] at h
  exact sub_pos.mp ((mul_pos (mul_pos (w.dif_pos hc hb r) (w.factor_pos r))
    (sub_pos.mpr s.right)).trans_eq h)

theorem ratio_later {n t : ℝ} (hc : 1 < w.c) (s : w.peak.Pair n) (ht : t ∈ Ioo w.peak.b n)
    (hr : 1 < w.ratio t) : w.ratio t < w.ratio n := by
  obtain ⟨x,hx,he⟩ := w.slope (s.shrink ⟨ht.1,ht.2.le⟩) le_rfl ht.1
  rw [w.ratio_b, mul_assoc] at he
  have hx₀ := w.factor_pos (s.shrink ⟨hx.1,(hx.2.trans ht.2).le⟩)
  have hx' := pos_of_mul_pos_left ((sub_pos.mpr hr).trans_eq he.symm)
    (mul_nonneg hx₀.le (sub_nonneg.mpr ht.1.le))
  obtain ⟨u,hu,h⟩ := w.slope s ht.1.le ht.2
  have r := s.shrink ⟨ht.1.trans hu.1,hu.2.le⟩
  have hd := w.dif_later hc r ⟨hx.1,hx.2.trans hu.1⟩ hx'
  exact sub_pos.mp ((mul_pos (mul_pos hd (w.factor_pos r)) (sub_pos.mpr ht.2)).trans_eq h)

end
end FourCycles.Saddle.Shape
