module

public import FourCycles.ResponseOrder
public import FourCycles.Singular

@[expose] public section

/-! # The first duration variation as a function of partial duration -/

namespace FourCycles.Response.Order
open Set Filter
open scoped Topology
noncomputable section

structure Varying (r : ℝ) extends Curve r where
  T : ℝ → ℝ
  Tcont : ContinuousOn T (Ioc 0 r)
  Td : ∀ t ∈ Ioo 0 r, HasDerivAt T (T t/(2*z t)-B t (z t)) t
  Tlim : Tendsto (fun t => (T t-2/3*t^2)/t^3) (𝓝[>] 0) (𝓝 0)
  zexp : ∃ w : ℝ → ℝ, ContinuousOn w (Icc 0 r) ∧ ∀ t ∈ Ioc 0 r, z t = t/6+t^3*w t

variable {r b : ℝ}

theorem Varying.regular (p : Varying r) (hb : b ≤ r) :
    Singular.HasRegularPart 3 (fun t => 1/(2*p.z t)) b := by
  obtain ⟨w,hc,hw⟩ := p.zexp
  exact Singular.first_regular_part (Singular.second_regular_part
    (hc.mono (Icc_subset_Icc_right hb)) (fun t ht => hw t ⟨ht.1,ht.2.trans hb⟩)
    (fun t ht => (p.zmem t ⟨ht.1,ht.2.trans hb⟩).1))

/-- The initial residue-three condition can be imposed as a little-o limit. -/
theorem growth {a Y : ℝ → ℝ} (hr : 0 < r) (hc : ContinuousOn Y (Ioc 0 r))
    (hi : Tendsto (fun t => Y t/t^3) (𝓝[>] 0) (𝓝 0)) (ha : Singular.HasRegularPart 3 a r)
    (hd : ∀ t ∈ Ioo 0 r, ∃ d, HasDerivAt Y d t ∧ a t*Y t ≤ d) :
    Singular.Growth 3 a Y r := by
  obtain ⟨v,hv,he⟩ := ha
  obtain ⟨K,hK⟩ := isCompact_Icc.bddAbove_image hv
  let f := Function.update (fun t => Y t/t^3) 0 0
  have hf : ContinuousOn f (Icc 0 r) :=
    extend (hc.div (continuousOn_id.pow 3) (fun _ ht => pow_ne_zero _ ht.1.ne')) hi
  have hfy (t : ℝ) (ht : 0 < t) : f t = Y t/t^3 := Function.update_of_ne ht.ne' _ _
  have hh (b : ℝ) (hb : b ∈ Ioo 0 r) : 0 ≤ Y b := by
    have hw : inward 0 b K f f := by
      intro t ht hn _
      have ht' : t ∈ Ioo 0 r := ⟨ht.1,ht.2.trans_lt hb.2⟩
      obtain ⟨d,dy,hy⟩ := hd t ht'
      have h₀ := ht.1
      have hg : HasDerivAt f ((d-3/t*Y t)/t^3) t := by
        have hs := dy.div ((hasDerivAt_id t).pow 3) (pow_ne_zero 3 ht.1.ne')
        apply (hs.congr_of_eventuallyEq (Filter.Eventually.mono
          (eventually_gt_nhds ht.1) (fun s hs => hfy s hs))).congr_deriv
        dsimp; field_simp
      refine ⟨_,hg,?_⟩
      have h := hK (mem_image_of_mem v (Ioo_subset_Icc_self ht'))
      apply (mul_le_mul_of_nonpos_right h hn.le).trans
      rw [hfy t h₀,← mul_div_assoc,div_le_div_iff_of_pos_right (pow_pos h₀ 3)]
      rw [he t ht'] at hy
      push_cast at hy
      linarith only [hy]
    have hc' := hf.mono (Icc_subset_Icc_right hb.2.le)
    have h₀ : 0 ≤ f 0 := by simp [f]
    have hn := (pair_nonneg hb.1.le hc' hc' h₀ h₀ hw hw).1
    rw [hfy b hb.1,le_div_iff₀ (pow_pos hb.1 _),zero_mul] at hn
    exact hn
  refine ⟨hc,⟨0,?_⟩,?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hr] with t ht
    simpa only [neg_zero,zero_mul] using hh t ht
  intro l u hl _ hu
  refine ⟨∅,fun t ht _ => ?_⟩
  obtain ⟨d,hd',h⟩ := hd t ⟨hl.trans ht.1,ht.2.trans hu⟩
  exact ⟨hd'.differentiableAt,hd'.deriv.symm ▸ h⟩

end
end FourCycles.Response.Order
