module

public import FourCycles.ParabolicReference

@[expose] public section

/-!
# Order of the two excursions

The logarithmic derivatives of the conjugated velocities
are controlled by their distances to the two turns. This
orders the reversed and direct heights on the entire flight.
-/

namespace FourCycles.Quarter.Parabolic.Dirichlet

open Set Filter
open scoped Topology ContDiff

noncomputable section

variable {B C D L R s t : ℝ}

namespace Exc
variable (e : Exc t D B)

theorem positive (hs : s ∈ Ioo 0 t) : 0 < e.a s := by
  rcases le_total s e.h with hl|hr
  · have hh := gain hs.1 (a := e.a)
      (fun i hi => (e.x _ ⟨hi.1,hi.2.trans hs.2.le⟩).continuousAt.continuousWithinAt)
      (fun i hi => by
        rw [(e.x _ ⟨hi.1.le,(hi.2.trans hs.2).le⟩).deriv]
        exact e.rise _ ⟨hi.1.le,hi.2.trans_le hl⟩)
    rwa [e.end0] at hh
  have hh := gain hs.2 (a := -e.a)
    (fun i hi => (e.x _ ⟨hs.1.le.trans hi.1,hi.2⟩).neg.continuousAt.continuousWithinAt)
    (fun i hi => by
      rw [(e.x _ ⟨(hs.1.trans hi.1).le,hi.2.le⟩).neg.deriv]
      exact neg_pos.mpr (e.drop _ ⟨hr.trans_lt hi.1,hi.2.le⟩))
  simpa only [Pi.neg_apply,e.end1,neg_lt_neg_iff] using hh

def conj (d s : ℝ) := d*Real.exp (D*s)*e.v s
def conjD (d s : ℝ) := d*Real.exp (D*s)*(e.c s+D*e.v s)

theorem first (d : ℝ) (hs : s ∈ Icc 0 t) : HasDerivAt (e.conj d) (e.conjD d s) s := by
  convert! (((((hasDerivAt_id' s).const_mul D).exp).const_mul d).mul (e.z _ hs)) using 1
  unfold conjD
  ring

theorem second (d : ℝ) (hs : s ∈ Icc 0 t) :
    ∃ q ∈ Icc 0 (B^2), HasDerivAt (e.conjD d) (q*e.conj d s) s := by
  obtain ⟨q,hq,hd⟩ := e.law _ hs
  refine ⟨q,hq,?_⟩
  convert! (((((hasDerivAt_id' s).const_mul D).exp).const_mul d).mul
    (hd.add ((e.z _ hs).const_mul D))) using 1
  simp only [conj,Pi.add_apply]
  ring

theorem potential (d : ℝ) (hl : 0≤L) (hr : R≤t)
    (hn : ∀ x ∈ Ioo L R, 0≤e.conj d x) : Potential L R (e.conj d) (e.conjD d) B := by
  have hv := Icc_subset_Icc hl hr
  refine ⟨fun _ hx => e.first d (hv hx),?_,?_,e.Bpos⟩
  · intro x hx
    obtain ⟨_,_,hd⟩ := e.second d (hv hx)
    exact hd.differentiableAt
  intro x hx
  obtain ⟨_,hq,hd⟩ := e.second d (hv (Ioo_subset_Icc_self hx))
  rw [hd.deriv]
  exact ⟨hn _ hx,mul_nonneg hq.1 (hn _ hx),mul_le_mul_of_nonneg_right hq.2 (hn _ hx)⟩

theorem growth (d : ℝ) (hv : e.v s≠0) :
    e.conjD d s=(e.c s/e.v s+D)*e.conj d s := by
  unfold conjD conj
  field_simp

theorem early (hs : s ∈ Ico 0 e.h) :
    -(1/(e.h-s))-B ≤ e.c s/e.v s+D ∧ e.c s/e.v s+D ≤ -(1/(e.h-s)) := by
  have hn (i : ℝ) (hi : i ∈ Ico 0 e.h) : 0 < e.conj 1 i :=
    mul_pos (mul_pos zero_lt_one (Real.exp_pos _)) (e.rise _ hi)
  have hp := e.potential 1 le_rfl e.inside.2.le (fun i hi => (hn _ ⟨hi.1.le,hi.2⟩).le)
  obtain ⟨ha,hb⟩ := hp.left (by simp [conj,e.turn]) (Ico_subset_Icc_self hs)
  rw [e.growth 1 (e.rise _ hs).ne',←mul_assoc] at ha hb
  have hi := le_of_mul_le_mul_right hb (hn _ hs)
  have hh : 1 ≤ -(e.h-s)*(e.c s/e.v s+D) :=
    le_of_mul_le_mul_right (by rwa [one_mul]) (hn _ hs)
  have hq := sub_pos.mpr hs.2
  have hj := one_div_mul_cancel hq.ne'
  constructor <;> apply le_of_mul_le_mul_right _ hq <;> nlinarith only [hi,hh,hj]

theorem later (hs : s ∈ Ioc e.h t) :
    1/(s-e.h) ≤ e.c s/e.v s+D ∧ e.c s/e.v s+D ≤ 1/(s-e.h)+B := by
  have hn (i : ℝ) (hi : i ∈ Ioc e.h t) : 0 < e.conj (-1) i :=
    mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by norm_num) (Real.exp_pos _)) (e.drop _ hi)
  have hp := e.potential (-1) e.inside.1.le le_rfl (fun i hi => (hn _ ⟨hi.1,hi.2.le⟩).le)
  obtain ⟨ha,hb⟩ := hp.right (by simp [conj,e.turn]) (Ioc_subset_Icc_self hs)
  rw [e.growth (-1) (e.drop _ hs).ne,←mul_assoc] at ha hb
  have hi := le_of_mul_le_mul_right hb (hn _ hs)
  have hh : 1 ≤ (s-e.h)*(e.c s/e.v s+D) :=
    le_of_mul_le_mul_right (by rwa [one_mul]) (hn _ hs)
  have hq := sub_pos.mpr hs.1
  have hj := one_div_mul_cancel hq.ne'
  constructor <;> apply le_of_mul_le_mul_right _ hq <;> nlinarith only [hi,hh,hj]

end Exc

structure Reversed (e : Exc t (1/2) B) (f : Exc t (-1/2) C) : Prop where
  early : e.h<f.h
  small : B<1
  minor : C<1

namespace Reversed
variable {e : Exc t (1/2) B} {f : Exc t (-1/2) C} (h : Reversed e f)
include h

theorem slope (hs : s ∈ Icc 0 t) (hp : s<e.h ∨ f.h<s) :
    0 < f.v s/e.v s ∧ e.c s/e.v s < f.c s/f.v s := by
  rcases hp with ha|ha
  · have he : s ∈ Ico 0 e.h := ⟨hs.1,ha⟩
    have hf : s ∈ Ico 0 f.h := ⟨hs.1,ha.trans h.early⟩
    have hh := one_div_le_one_div_of_le (sub_pos.mpr ha) (sub_le_sub_right h.early.le s)
    exact ⟨div_pos (f.rise _ hf) (e.rise _ he),by linarith only [(e.early he).2,(f.early hf).1,hh,h.minor]⟩
  have he : s ∈ Ioc e.h t := ⟨h.early.trans ha,hs.2⟩
  have hf : s ∈ Ioc f.h t := ⟨ha,hs.2⟩
  have hh := one_div_le_one_div_of_le (sub_pos.mpr ha) (sub_le_sub_left h.early.le s)
  exact ⟨div_pos_of_neg_of_neg (f.drop _ hf) (e.drop _ he),
    by linarith only [(e.later he).2,(f.later hf).1,hh,h.small]⟩

theorem gap (hs : s ∈ Icc 0 t) (hp : s<e.h ∨ f.h<s) :
    HasDerivAt (fun i => f.v i/e.v i*e.a i-f.a i)
      ((f.v s/e.v s)*(f.c s/f.v s-e.c s/e.v s)*e.a s) s := by
  have hv := (h.slope hs hp).1
  have he : e.v s≠0 := by intro he; simp only [he,div_zero,lt_self_iff_false] at hv
  have hf : f.v s≠0 := by intro he; simp only [he,zero_div,lt_self_iff_false] at hv
  convert! ((((f.z _ hs).div (e.z _ hs) he).mul (e.x _ hs)).sub (f.x _ hs)) using 1
  simp only [Pi.div_apply]
  field_simp
  ring

theorem climb (hl : 0≤L) (hr : R≤t) (hi : L<R) (hp : R<e.h ∨ f.h<L) :
    f.v L/e.v L*e.a L-f.a L < f.v R/e.v R*e.a R-f.a R := by
  have hv := Icc_subset_Icc hl hr
  have hw (x : ℝ) (hx : x ∈ Icc L R) : x<e.h ∨ f.h<x :=
    hp.imp (hx.2.trans_lt ·) (·.trans_le hx.1)
  refine gain hi (fun x hx => (h.gap (hv hx) (hw x hx)).continuousAt.continuousWithinAt) ?_
  intro x hx
  have hy := Ioo_subset_Icc_self hx
  rw [(h.gap (hv hy) (hw _ hy)).deriv]
  obtain ⟨ha,hb⟩ := h.slope (hv hy) (hw _ hy)
  exact mul_pos (mul_pos ha (sub_pos.mpr hb)) (e.positive ⟨hl.trans_lt hx.1,hx.2.trans_le hr⟩)

theorem wronskian (hs : s ∈ Ioo 0 t) : 0 < f.v s*e.a s-f.a s*e.v s := by
  rcases lt_or_ge s e.h with ha|ha
  · have hi := h.climb le_rfl hs.2.le hs.1 (.inl ha)
    have hv := e.rise _ ⟨hs.1.le,ha⟩
    simp only [e.end0,f.end0,mul_zero,sub_zero,sub_pos,div_mul_eq_mul_div,lt_div_iff₀ hv] at hi
    exact sub_pos.mpr hi
  rcases lt_or_ge f.h s with hb|hb
  · have hi := h.climb hs.1.le le_rfl hs.2 (.inr hb)
    have hv := e.drop _ ⟨h.early.trans hb,hs.2.le⟩
    simp only [e.end1,f.end1,mul_zero,sub_zero,sub_neg,div_mul_eq_mul_div,div_lt_iff_of_neg hv] at hi
    exact sub_pos.mpr hi
  rcases ha.eq_or_lt with rfl|ha
  · rw [e.turn,mul_zero,sub_zero]
    exact mul_pos (f.rise _ ⟨hs.1.le,h.early⟩) (e.positive hs)
  have hh : 0≤f.v s := by
    rcases hb.eq_or_lt with rfl|hi
    · rw [f.turn]
    exact (f.rise _ ⟨hs.1.le,hi⟩).le
  exact sub_pos.mpr ((mul_neg_of_pos_of_neg (f.positive hs) (e.drop _ ⟨ha,hs.2.le⟩)).trans_le
    (mul_nonneg hh (e.positive hs).le))

theorem ordered : StrictMonoOn (f.a/e.a) (Ioo 0 t) := by
  have hd (s : ℝ) (hs : s ∈ Ioo 0 t) :=
    (f.x s (Ioo_subset_Icc_self hs)).div (e.x s (Ioo_subset_Icc_self hs)) (e.positive hs).ne'
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun _ hx => (hd _ hx).continuousAt.continuousWithinAt) ?_
  rw [interior_Ioo]
  intro x hx
  rw [(hd _ hx).deriv]
  exact div_pos (h.wronskian hx) (sq_pos_of_pos (e.positive hx))

end Reversed

theorem Good.reversed {u : Data} (h : Good u) (a : Ref) (hb : 0≤B) (hq : deficit u≤B^2) (hh : B<1) :
    Reversed (h.flight hb hq) (reverse a h.Tpos) :=
  ⟨(turn_early h.1.1).trans (late a h.Tpos),hh,a.small.trans (by norm_num)⟩

end
end FourCycles.Quarter.Parabolic.Dirichlet
