module

public import FourCycles.RootCharts

@[expose] public section

/-! # Sign of the residue at the positive damping root (§10) -/

namespace FourCycles.Params
open Set Saddle
noncomputable section
variable {p : Params} {a : Plane}

theorem nullcline_of_mark (hy : 0 < a.2) (he : p.field.eval a = 0) :
    a = (p.xNull a.2,a.2) := by
  refine Prod.ext ?_ rfl
  have hh := congrArg Prod.snd he
  rw [p.field_eval] at hh
  change a.1 * a.2 + p.A/(1+2*p.q) = 0 at hh
  change a.1 = p.xNull a.2
  rw [p.xNull_eq,eq_div_iff hy.ne']
  simp only [t,div_eq_mul_inv] at *
  linarith

theorem mark_trace (hp : p.saddleRange) (hy : 0 < a.2) (he : p.field.eval a = 0) :
    p.field.trace a = p.h a.2 := by
  conv_lhs => rw [nullcline_of_mark hy he]
  exact p.trace_nullcline hy.ne' hp.2.2.2

theorem sign_of_upper_mark (hp : p.saddleRange) (hy : 0 < a.2) (ha : a ∈ p.field.marks) :
    (p.field.trace a < 0 ∧ 0 < p.α) ∨
    (p.field.trace a = 0 ∧ p.α = 0) ∨
    (0 < p.field.trace a ∧ p.α < 0) := by
  obtain ⟨Γ,hΓ⟩ := ha
  obtain ⟨L,hr,⟨d⟩⟩ := arcs_of_nest hp hy hΓ
  have hs : Surrounds (range L.z) a := hr.symm ▸ hΓ.2.2
  obtain ⟨S⟩ := hor.nonempty_span L (hor_T p)
  have h : (L.z S.a).2 < p.A ∧ p.A < (L.z S.b).2 := by
    have hl := S.lo d.a
    have hu := S.hi d.b
    simp only [Perko.Chart.height] at hl hu
    exact ⟨hl.trans_lt d.straddle.1, d.straddle.2.trans_le hu⟩
  obtain ⟨hl,hu⟩ := restoring_signs L hp.2.2.2 d.pos S a hs hΓ.2.1
  rw [mark_trace hp hy hΓ.2.1]
  rcases lt_trichotomy a.2 p.A with hn | he | hv
  · exact .inl ⟨div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hn) (by linarith)) hy,
      div_pos (neg_pos.mpr (hu _ ⟨hn,h.2.le⟩)) (by linarith [hp.1])⟩
  · have hr : p.R a.2 = 0 := by
      have hz := hΓ.2.1
      rw [nullcline_of_mark hy hz, p.field_nullcline hy.ne'] at hz
      exact congrArg Prod.fst hz
    exact .inr (.inl ⟨by simp [Params.h,he],by simp [α,← he,hr]⟩)
  exact .inr (.inr ⟨div_pos (mul_pos (sub_pos.mpr hv) (by linarith)) hy,
    div_neg_of_neg_of_pos (neg_neg_of_pos (hl _ ⟨h.1.le,hv⟩)) (by linarith [hp.1])⟩)

theorem hyperbolic_upper (hp : p.saddleRange) (hy : 0 < a.2) :
    p.field.hyperbolicNest a = p.field.cyclesIn a upperHalfPlane := by
  refine Subset.antisymm ?_ (fun _ h => h.1)
  intro Γ h
  obtain ⟨L,rfl,⟨d⟩⟩ := arcs_of_nest hp hy h.1
  exact ⟨h,fun _ ⟨t,ht⟩ => ht ▸ d.pos t⟩

theorem upper_cases (hp : p.saddleRange) (hf : p.field.upperFour) :
    (0 < p.α ∧ p.four) ∨ p.α < 0 := by
  obtain ⟨a,hy,ht,h₄⟩ := hf
  have ha := Perko.Chart.strong_mark h₄
  rcases sign_of_upper_mark hp hy ha with ⟨hn,hα⟩ | ⟨he,_⟩ | ⟨_,hα⟩
  · rw [hyperbolic_upper hp hy] at h₄
    exact .inl ⟨hα,a,hy,⟨(disk_marks p.field).subset_good ha,hn⟩,h₄⟩
  · exact (ht he).elim
  exact .inr hα

/-- The residue inequality of Lemma 10.8 applies to both signs of
trace. Two distinct cycles suffice. -/
theorem theta_lt_beta (hp : p.indefinite) (hy : 0 < a.2)
    (hn : 2 ≤ (p.field.nest a).encard) : p.θ < p.β := by
  have he := regular_nest (p.saddleRange_of_cases (.inl hp)) hy
  rcases le_or_gt p.α 0 with hα | hα
  · have hm := he.matched (encard_pos.mp (lt_of_lt_of_le (by norm_num) hn))
    exact (Saddle.source_test p hp hα hm).1
  by_contra! hh
  have h := hn.trans (encard_le_one_iff_subsingleton.mpr (he.unique hp hα hh))
  norm_num at h

theorem indefinite_four_beta (hp : p.indefinite) (hf : p.field.upperFour) : p.θ < p.β := by
  obtain ⟨a,hy,_,h₄⟩ := hf
  exact theta_lt_beta hp hy (le_trans (by norm_num) (h₄.trans (p.field.hyperbolic_count a)))

end
end FourCycles.Params
