module

public import FourCycles.LargerCount
public import FourCycles.StableNodeReturn
public import FourCycles.SourceConclusion
public import FourCycles.SourceFour
public import FourCycles.MiddleCount
public import FourCycles.BelowTwo
public import FourCycles.DoubleCount
public import FourCycles.HighReduction
public import FourCycles.LargeShift
public import FourCycles.LargeNegative
public import FourCycles.DistributionProof

@[expose] public section

/-! # Exhaustion of the single-nest cases in §§7–11 -/

namespace FourCycles

theorem below_sink_test : Definite.Below := by
  intro p hp hq hL _ hV a ha hm hn
  exact DoubleParams.Below.count hp hq hL hV ha hm
    ((show (3:ℕ∞) ≤ 4 by norm_num).trans (hn.trans (p.field.hyperbolic_count a)))

theorem opposite_one_excluded (p : Params) (hr : p.reduced) (hg : 1+4*p.k*p.C<0)
    (hf : p.field.upperFour) : False := by
  obtain ⟨a,hy,ht,hn⟩ := hf
  have hh : ¬ (p.field.nest a).Subsingleton := by
    intro h
    have he := (hn.trans (p.field.hyperbolic_count a)).trans (Set.encard_le_one_iff_subsingleton.mpr h)
    norm_num at he
  have hr' := Params.reduced_range hr
  obtain ⟨b,hb,hc,hd⟩ := One.opposite_domain hr' hg (Saddle.regular_nest hr' hy) hh
  have hf : p.field.upperFour := ⟨a,hy,ht,hn⟩
  rcases Params.upper_cases hr' hf with ⟨hα,_⟩|hα
  · have hA := hb.A ▸ b.A_pos
    have hh' := mul_pos (add_pos zero_lt_one hA) hα
    rw [hb.shift_eq] at hh'
    have hd' := neg_of_mul_pos_right (pos_of_mul_pos_left hh' (add_pos hA b.S_pos).le)
      (neg_nonpos.mpr b.u_pos.le)
    exact One.attracting hb hd' hf
  exact Source.no_four hr' hg hα hf

theorem negative_index_excluded (p : Params) (hr : p.reduced) (ht : 0 < p.θ)
    (hn : p.q < 0) (hf : p.field.upperFour) : False := by
  rcases Params.upper_cases (Params.reduced_range hr) hf with ⟨hα,h₄⟩ | hα
  · have hs : Saddle.NegativeSink p :=
      ⟨Params.reduced_range hr,by linarith [hr.2.1],hn,hα,ht.le⟩
    exact negative_sink hs h₄
  exact negative_source large_sink_test p hr ht hn hα hf

theorem indefinite_reduction (p : Params) (hr : p.reduced) (hq : 0 < p.q)
    (hC : 0 < p.C) (hf : p.field.upperFour) : ∃ v : Params, v.admissible ∧ 0 < v.C ∧ v.four := by
  have hi : p.indefinite := ⟨hr.1,hC,hq,hr.2.2.2.1⟩
  rcases Params.upper_cases (Params.reduced_range hr) hf with ⟨_,h₄⟩ | hα
  · exact ⟨p,indefinite_sink hi h₄,hC,h₄⟩
  rcases le_or_gt (1/3) p.q with ht|ht
  · exact (Params.high_source_no_four below_sink_test hi hα ht hf).elim
  obtain ⟨q,he,hv,hα,h₄⟩ := (Params.low_positive hi ht).to_sink hα hf
  exact ⟨q,⟨hv.reg.1,⟨he.symm ▸ hq,hv.hi,hv.C.ne',hv.θ⟩,hα⟩,hv.C,h₄⟩

theorem opposite_reduction (p : Params) (hr : p.reduced)
    (hf : p.field.upperFour) : ∃ v : Params, v.admissible ∧ v.four := by
  rcases hr.2.2.2.2.2 with hg | ht
  · exact (opposite_one_excluded p hr hg hf).elim
  rcases lt_or_gt_of_ne hr.2.2.1 with hn | hq
  · exact (negative_index_excluded p hr ht hn hf).elim
  rcases lt_or_gt_of_ne hr.2.2.2.2.1 with hn | hC
  · exact Definite.positive One.larger_sink middle_sink below_sink_test p hr ht hq hn hf
  obtain ⟨v,hv,_,h₄⟩ := indefinite_reduction p hr hq hC hf
  exact ⟨v,hv,h₄⟩

theorem reduction : Reduction := by
  intro F a h
  rcases root_charts h with ⟨p,hr,hf⟩ | ⟨p,hr,hf⟩
  · obtain ⟨v,hv,h₄⟩ := opposite_reduction p hr hf
    exact Retention.normal_persistence.avoid_exception v hv h₄
  exact (p.reduced_not_upperFour hr hf).elim

/-- An equivalent form of the entire upper bound, including the equality case. -/
theorem bound_iff_root_charts : ProposedBound ↔
    (∀ p : Params, p.reduced → ¬ p.field.upperFour) ∧
    (∀ p : DoubleParams, p.reduced → ¬ p.field.upperFour) := by
  constructor
  · intro h
    have hn (F : Field) : ¬ F.upperFour := by
      rintro ⟨a,_,ht,hf⟩
      exact (h F).1.no_strongFour ⟨a,ht,hf⟩
    exact ⟨fun p _ => hn p.field,fun p _ => hn p.field⟩
  rintro ⟨hl,hr⟩ F
  have h : NestBound F := by
    intro a
    have hs : ¬ 4 ≤ (F.nest a).encard := by
      intro hc
      rcases root_charts hc with ⟨p,hp,hf⟩ | ⟨p,hp,hf⟩
      · exact hl p hp hf
      · exact hr p hp hf
    apply (ENat.lt_add_one_iff (by simp : (3:ℕ∞) ≠ ⊤)).mp
    simpa only [show (3:ℕ∞)+1=4 from rfl] using lt_of_not_ge hs
  obtain ⟨hp,he,_⟩ := plane_count (disk_marks F) (good_two F) (two_nest_distribution F) h
  exact ⟨h,hp,he⟩

end FourCycles
