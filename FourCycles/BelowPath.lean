module

public import FourCycles.BelowSplice
public import FourCycles.BelowStages
public import FourCycles.BelowKernel
public import FourCycles.InverseBoost

@[expose] public section

/-! # The prescribed landing energy in the negative-J deformation (§6.3) -/

open Set Filter
open scoped Topology ContDiff
namespace FourCycles.DoubleParams.Below
noncomputable section
open Shooting
variable {p : DoubleParams} {s E : ℝ}

namespace Selection
variable (z : Selection p)

theorem starts (hE : E ∈ Icc z.l z.r) :
    ∃ X, ∃ v : Swing (left p).a (left p).b X (output (right p).a (right p).b E), v.h ≤ z.w.A := by
  have hl := (z.middle.1.trans z.middle.2).le
  have h : ContinuousOn (output (left p).a (left p).b) (Icc z.l z.r) := by
    intro x hx
    obtain ⟨v,hv⟩ := z.e x hx
    have he := v.regular (fun _ h => (z.w.cf (Icc_subset_Icc_right hv h)).1)
      (fun _ h => (z.w.cf (Icc_subset_Icc_right hv h)).2)
    exact he.1.continuousAt.continuousWithinAt
  have hh : output (right p).a (right p).b E ∈ Icc (output (left p).a (left p).b z.l)
      (output (left p).a (left p).b z.r) := by
    rw [z.match_l,z.match_r]
    let v := (z.i _ hE).choose
    exact ⟨v.order (z.i _ (left_mem_Icc.mpr hl)).choose hE.1,
      (z.i _ (right_mem_Icc.mpr hl)).choose.order v hE.2⟩
  obtain ⟨X,hX,hy⟩ := intermediate_value_Icc hl h hh
  rw [←hy]
  exact ⟨X,z.e X hX⟩

variable (t : Transition p) (hj : J p < 0) (hc : 3/2 < δ p)
include hj hc

theorem initial_gap (hh : InverseStrip (left p).a t.ef t.iE t.iH 1 z.w.A z.l z.r) :
    FourCycles.Strip.gap (inverseGap (left p).a t.ef t.iE t.iH) z.l z.r 0 := by
  have hl := (z.middle.1.trans z.middle.2).le
  have hm (x : ℝ) (hx : x ∈ Icc z.l z.r)
      (h : output (left p).a (left p).b x = output (right p).a (right p).b x) :
      inverseGap (left p).a t.ef t.iE t.iH 0 x = 0 := by
    have hI := t.interior z hj hc (left_mem_Icc.mpr zero_le_one) hx
    unfold inverseGap
    rw [t.ef_zero,hI.initialE,hI.initialH,←h,(z.e _ hx).choose.flip.output,sub_self]
  exact three_gap hh.regular ⟨le_rfl,zero_le_one⟩ z.middle
    (hm _ (left_mem_Icc.mpr hl) z.match_l).le (hm _ (right_mem_Icc.mpr hl) z.match_r).le
    (hm _ (Ioo_subset_Icc_self z.middle) z.match_y)

end Selection
end
end FourCycles.DoubleParams.Below
