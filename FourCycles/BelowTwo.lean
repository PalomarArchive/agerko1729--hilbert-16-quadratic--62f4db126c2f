module

public import FourCycles.BelowPath
public import FourCycles.JoinedBend

@[expose] public section

/-! # At most two cycles below the two roots (§6.3) -/

open Set Filter
open scoped Topology ContDiff
namespace FourCycles.DoubleParams.Below
noncomputable section
open Shooting
variable {p : DoubleParams}

namespace Selection
variable (z : Selection p) (t : Transition p) (hj : J p < 0) (hc : 3/2 < δ p)
include hj hc

theorem path : InverseStrip (left p).a t.ef t.iE t.iH 1 z.w.A z.l z.r := by
  have hI := fun (s : ℝ) (hs : s ∈ Icc 0 1) (E : ℝ) (hE : E ∈ Icc z.l z.r) => t.interior z hj hc hs hE
  have hs := z.w.stage_strip hj hc t
  refine ⟨hs,zero_le_one,fun _ hx => z.w.drag hx,fun s hu E he => (hI s hu E he).smoothE,
    fun s hu E he => (hI s hu E he).smoothH,?_,?_,?_,?_,?_⟩
  · intro s hu E he
    obtain ⟨h,hh,w,hi⟩ := (hI s hu E he).splice
    exact (w.v.pos (left_mem_Ico.mpr w.pos)).trans_eq w.v.first
  · intro E he
    rw [t.ef_zero,(hI 0 (left_mem_Icc.mpr zero_le_one) E he).initialH]
    exact z.starts he
  · intro s hu E he X v hv u
    obtain ⟨j,hj',⟨i⟩⟩ := (hI s (Ico_subset_Icc_self hu) E he).frontH
    exact z.w.turn_comparison t hj hc hu.2.le u.d hv i (v.output.trans hj'.symm)
  · intro s hu E he v hv u
    have hf := hI s (Ico_subset_Icc_self hu) E he
    obtain ⟨j,hj',⟨i⟩⟩ := hf.frontH
    obtain ⟨n,hn,⟨o⟩⟩ := hf.frontE
    exact z.w.kernel_comparison t hj hc hu.2.le u.d hv i (v.output.trans hj'.symm) o hn.symm
  intro s hu E he v hv hd
  have hf := hI s hu E he
  obtain ⟨h,hh,w,hi⟩ := hf.splice
  exact (z.w.stage_landscape hj hc t hu).joined_bend w hi hh (min_le_left _ _) v hv
    (fun x hx => ((hs.smooth s hu).of_le hv x hx).2.comp x (contDiffAt_const.prodMk contDiffAt_id))
    (hf.smoothE.comp E (contDiffAt_const.prodMk contDiffAt_id))
    (hf.smoothH.comp E (contDiffAt_const.prodMk contDiffAt_id)) hd

theorem terminal_gap : ¬FourCycles.Strip.gap (inverseGap (left p).a t.ef t.iE t.iH) z.l z.r 1 := by
  have h₁ : (1:ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have hI := fun (E : ℝ) (hE : E ∈ Icc z.l z.r) => t.interior z hj hc h₁ hE
  have hm (E : ℝ) (hE : E ∈ Icc z.l z.r) : ContDiffAt ℝ ω (t.iE 1) E :=
    (hI E hE).smoothE.comp E (contDiffAt_const.prodMk contDiffAt_id)
  have hn (E : ℝ) (hE : E ∈ Icc z.l z.r) : ContDiffAt ℝ ω (t.iH 1) E :=
    (hI E hE).smoothH.comp E (contDiffAt_const.prodMk contDiffAt_id)
  have hd (E : ℝ) (hE : E ∈ Icc z.l z.r) : 0 < deriv (t.iE 1) E := by
    obtain ⟨h,hh,w,hi⟩ := (hI E hE).splice
    exact (w.u.dp (left_mem_Icc.mpr w.pos.le)).trans_eq w.u.jets.1
  have he (E : ℝ) (hE : E ∈ Icc z.l z.r) (hu : t.iH 1 E = t.iE 1 E) :
      deriv (t.iE 1) E < deriv (t.iH 1) E := by
    obtain ⟨h,hh,w,hi⟩ := (hI E hE).splice
    exact w.equal_speeds hu.symm
  let g := boostedGap (left p).a (t.ef 1) (t.iE 1) (t.iH 1)
  have hb (k : ℝ) (hk : 0 ≤ k) (E : ℝ) (hE : E ∈ Icc z.l z.r)
      (v : Swing (left p).a (boost (left p).a (t.ef 1) k) (t.iE 1 E) (t.iH 1 E)) (hv : v.h ≤ z.w.A)
      (hD : deriv (g k) E = 0) : 0 < deriv (deriv (g k)) E := by
    obtain ⟨h,hh,w,hi⟩ := (hI E hE).splice
    have hs := ((z.w.end_strip hj hc t k).smooth k (right_mem_Icc.mpr hk)).of_le hv
    exact (z.w.end_landscape hj hc t hk).joined_bend w hi hh (min_le_left _ _) v hv
      (fun x hx => (hs x hx).2.comp x (contDiffAt_const.prodMk contDiffAt_id)) (hm E hE) (hn E hE) hD
  intro hg
  have hg' : FourCycles.Strip.gap g z.l z.r 0 := by
    simpa only [FourCycles.Strip.gap,g,boostedGap,inverseGap,boost_zero] using hg
  exact inverse_no_gap (fun _ hx => z.w.drag hx) (fun R _ => z.w.end_strip hj hc t R)
    (fun _ hE => ⟨_,(z.path t hj hc).along h₁ hE⟩) hm hn hd he hb hg'

end Selection

theorem negative_count (hp : p.regular) (hq : 1 < p.q) (hL : 0 < p.L) (hV : 0 < p.V) (hj : J p < 0)
    {m : Plane} (hm : 0 < m.2) (hl : m.2 < 1) : ¬ 3 ≤ (p.field.nest m).encard := by
  intro h
  obtain ⟨z⟩ := selected hp hq hL hV hm hl h
  have hc := z.w.alternative.resolve_left hj.not_ge
  obtain ⟨t⟩ := z.w.s.transition hj hc z.w.g z.w.mark
  have hu := z.path t hj hc
  exact z.terminal_gap t hj hc (hu.persist (z.initial_gap t hj hc hu))

theorem count (hp : p.regular) (hq : 1 < p.q) (hL : 0 < p.L) (hV : 0 < p.V)
    {m : Plane} (hm : 0 < m.2) (hl : m.2 < 1) : ¬ 3 ≤ (p.field.nest m).encard := by
  rcases lt_or_ge (J p) 0 with hj|hj
  · exact negative_count hp hq hL hV hj hm hl
  exact nonnegative_count hp hq hL hV hj hm hl

end
end FourCycles.DoubleParams.Below
