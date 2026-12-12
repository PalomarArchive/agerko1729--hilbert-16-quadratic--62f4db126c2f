module

public import FourCycles.DefiniteGeneric
public import FourCycles.DoublePositive

@[expose] public section

/-!
# Passing to the larger saddle for a negative secondary residue

A positive pair of damping roots is excluded by the two-root
upper-nest theorem. At opposite roots the trace sign reverses.
A negative original second residue puts the new negative root
strictly between the old ones in divergence-line coordinates.
-/

open Set
namespace FourCycles.Definite
noncomputable section
open Oblique
variable {p : Params}

theorem source_iff {m : Plane} (hp : p.saddleRange) (hy : 0 < m.2)
    (hn : 4 ≤ (p.field.hyperbolicNest m).encard) :
    (0 < p.field.trace m ↔ p.α < 0) ∧ (p.field.trace m < 0 ↔ 0 < p.α) := by
  rcases Params.sign_of_upper_mark hp hy (Perko.Chart.strong_mark hn) with ⟨ht,ha⟩ | ⟨ht,ha⟩ | ⟨ht,ha⟩ <;>
    constructor <;> constructor <;> intro h <;> linarith

namespace Direction
variable (d : Direction p) (w : d.v.Roots)

theorem angular :
    0 < 1+4*w.params.k*w.params.C := by
  have h := d.k
  have hb : d.v.B ≠ 0 := d.tilt
  have he : (1+4*w.params.k*w.params.C)*d.v.B^2 = p.k^2 := by
    change (1+4*(1-d.v.q)*(d.v.C/d.v.B^2))*d.v.B^2 = p.k^2
    field_simp
    rw [d.B_eq]
    change _ + 4 * _ * (p.q * (p.q * d.v.q - 1)) = _
    unfold Params.k
    ring
  exact pos_of_mul_pos_left (he.symm ▸ sq_pos_of_pos h) (sq_nonneg _)

theorem stability (hp : p.saddleRange) (hq : d.v.q ≠ 1) (hf : p.field.upperFour) :
    (d.v.B < 0 → (0 < p.α ↔ w.params.α < 0) ∧ (p.α < 0 ↔ 0 < w.params.α)) ∧
    (0 < d.v.B → (0 < p.α ↔ 0 < w.params.α) ∧ (p.α < 0 ↔ w.params.α < 0)) := by
  obtain ⟨m,hy,_,hn⟩ := hf
  let a := d.change.map m
  have ha := d.upper ((disk_marks p.field).subset_good (Perko.Chart.strong_mark hn)) hy
  have hh : 0 < (w.change.map a).2 := by rw [w.ordinate]; exact div_pos ha w.hs
  have h₄ := (d.many m hn).trans (w.change.hyperbolic_le a (w.matrix.linear.contDiff.add contDiff_const))
  have h := source_iff hp hy hn
  have h' := source_iff (d.opposite_reg w hq) hh h₄
  rw [w.trace,d.trace] at h'
  constructor
  · intro hb
    have hb' := mul_neg_of_neg_of_pos hb w.hs
    rw [lt_div_iff_of_neg hb',div_lt_iff_of_neg hb',zero_mul] at h'
    exact ⟨h.2.symm.trans h'.1,h.1.symm.trans h'.2⟩
  · intro hb
    have hb' := mul_pos hb w.hs
    rw [lt_div_iff₀ hb',div_lt_iff₀ hb',zero_mul] at h'
    exact ⟨h.2.symm.trans h'.2,h.1.symm.trans h'.1⟩

theorem signs (hN : d.N < 0) (hb : p.β < 0)
    (hs : p.α < 0 ∨ w.params.α < 0) : 0 < w.params.β := by
  obtain ⟨k,hk,hi,ho⟩ := d.opposite_values w
  have ht := d.opposite_zero w
  have hxy := d.X_mono ((neg_neg_of_pos w.hs).trans w.hr)
  have ha := d.A
  have hl : d.X (-w.s) < p.A ∧ -1 < d.X w.r := by
    rcases hs with hs | hs
    · have he := d.opposite_poly w p.A
      have hp : 0 < d.N*((p.A-d.X (-w.s))*(p.A-d.X w.r)) := by
        unfold divpoly at he
        linarith only [he,mul_neg_of_neg_of_pos hs (show 0 < p.A+1 by linarith)]
      rcases mul_neg_iff.mp (neg_of_mul_pos_right hp hN.le) with h | h
      · exact ⟨by linarith [h.1],by linarith [h.2]⟩
      · linarith [h.1,h.2]
    have hp := (d.positive ht.2 w.hr.ne').mp (by linarith only [hi,mul_neg_of_pos_of_neg hk hs])
    exact ⟨hxy.trans hp.2,hp.1⟩
  have hr : -1 < d.X (-w.s) := by
    have he := d.opposite_poly w (-1)
    unfold divpoly at he
    by_contra! hn
    have hv := mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hN.le (sub_nonneg.mpr hn))
      (sub_neg.mpr hl.2).le
    linarith only [he,hv,mul_neg_of_neg_of_pos hb (show 0 < 1+p.A by linarith)]
  apply pos_of_mul_pos_right _ hk.le
  rw [ho]
  exact (d.positive ht.1 (neg_ne_zero.mpr w.hs.ne')).mpr ⟨hr,hl.1⟩

end Direction

theorem larger_rep (hp : p.saddleRange) (hq : 0 < p.q) (hk : 0 < p.k)
    (hθ : p.θ < 0) (hb : 0 < p.β) (hf : p.field.upperFour) :
    ∃ b : Positive.Profile, Positive.Represents p b ∧ (0 < b.d → ¬ b.criterion) := by
  obtain ⟨m,hy,_,hn⟩ := hf
  have r := Saddle.regular_nest hp hy
  obtain ⟨Γ,hΓ⟩ := Perko.Chart.strong_mark hn
  obtain ⟨g⟩ := r.flight _ hΓ
  obtain ⟨x,hx,he⟩ := (Positive.Flights.of_saddle g).root hq (sub_pos.mp hk) hp.1
  have hz : Positive.correction p 0 < 0 := by
    apply neg_of_mul_neg_right (a := x+1) _ (by linarith)
    unfold Positive.correction at he ⊢
    linarith only [he,mul_neg_of_neg_of_pos hθ (mul_pos hx (show 0 < 1+x by linarith)),
      mul_pos (mul_pos hx hb) (show 0 < 1+p.A by linarith [hp.1])]
  obtain ⟨b,hb⟩ := One.represented hp.1 hq hk hθ hz
  refine ⟨b,hb,fun h₁ h₂ => ?_⟩
  have hu := (Positive.Side.of_regular r).unique_of_criterion hb h₁ h₂
  have ht := (hn.trans (p.field.hyperbolic_count m)).trans (encard_le_one_iff_subsingleton.mpr hu)
  norm_num at ht

/-- Reduction of either trace sign with negative second residue. -/
theorem Small.negative_residue (h : Small p) (hd : h.larger.regular) (hf : p.field.upperFour)
    (hb : p.β < 0) :
    ∃ z : Params, ∃ b : Positive.Profile, Positive.Represents z b ∧
      0 < 1+4*z.k*z.C ∧ z.field.upperFour ∧ (b.d < 0 ∨ (0 < b.d ∧ ¬ b.criterion)) := by
  let d := h.larger
  have hi : d.v.q < p.q := h.direction_low.2.1
  have ht : d.v.B < 0 := h.direction_low.2.2
  have hq := hi.trans h.qlt
  rcases d.classify hd hf with ⟨⟨w⟩⟩ | ⟨⟨w⟩⟩
  swap
  · exact (w.params.positive_not_upperFour (d.double_reg w hq.ne) d.index hq (w.upperFour (d.four hf))).elim
  have hr := d.opposite_reg w hq.ne
  have hf' := w.upperFour (d.four hf)
  have hk : 0 < w.params.k := sub_pos.mpr hq
  have hθ : w.params.θ < 0 := by
    apply neg_of_mul_neg_right _ hk.le
    change (1-d.v.q)*w.params.θ < 0
    rw [d.opposite_θ w hq.ne]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hi) d.wpos)
      (mul_pos (sq_pos_of_pos d.Ppos) (sq_pos_of_ne_zero d.tilt))
  have hN := lt_of_le_of_ne (not_lt.mp (fun hn => ht.not_gt (d.Nsign.mp hn))) d.Nnz
  have hα : p.α < 0 ∨ w.params.α < 0 := by
    rcases Params.upper_cases h.range hf with ⟨ha,_⟩ | ha
    · exact .inr (((d.stability w h.range hq.ne hf).1 ht).1.mp ha)
    exact .inl ha
  obtain ⟨b,hs,hcrit⟩ := larger_rep hr d.index hk hθ (d.signs w hN hb hα) hf'
  have hn : b.d ≠ 0 := by
    intro ho
    have hg := hs.shift_eq
    rw [ho,mul_zero,zero_mul] at hg
    have hz := (mul_eq_zero.mp hg).resolve_left (add_pos zero_lt_one hr.1).ne'
    rcases Params.upper_cases hr hf' with ⟨ha,_⟩ | ha <;> linarith
  exact ⟨w.params,b,hs,d.angular w,hf',(lt_or_gt_of_ne hn).imp_right (fun ht => ⟨ht,hcrit ht⟩)⟩

end
end FourCycles.Definite
