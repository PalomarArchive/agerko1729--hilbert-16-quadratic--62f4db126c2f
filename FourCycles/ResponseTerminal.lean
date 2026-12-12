module

public import FourCycles.ResponseForward

@[expose] public section

/-!
# Strict comparison through a section with singular force (§§3.2 and 3.5)

The new scalar coordinate x has velocity H(z)+a. Bounding only the
negative derivative of H with respect to x allows σ to diverge at r.
-/

namespace FourCycles.Response.Order
open Real Set Filter
open scoped Topology
noncomputable section

variable {r b t l c : ℝ}

theorem persist {f : ℝ → ℝ} (hl : l ≤ b) (hf : ContinuousOn f (Icc l b))
    (hp : 0 < f l) (hd : ∀ t ∈ Ioo l b, ∃ d, HasDerivAt f d t ∧ -c*f t ≤ d) : 0 < f b := by
  let g := fun x => exp (c*x)*f x
  have hg : ContinuousOn g (Icc l b) :=
    (continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hf
  have hh (t : ℝ) (ht : t ∈ Ioo l b) : DifferentiableAt ℝ g t ∧ 0 ≤ deriv g t := by
    obtain ⟨d,hd₁,hd₂⟩ := hd t ht
    have he : HasDerivAt g (exp (c*t)*(d+c*f t)) t := by
      convert! (((hasDerivAt_id t).const_mul c).exp.mul hd₁) using 1
      dsimp; ring
    exact ⟨he.differentiableAt,he.deriv.symm ▸ mul_nonneg (exp_pos _).le (by linarith)⟩
  have hm : MonotoneOn g (Icc l b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hg
    · rw [interior_Icc]; exact fun t ht => (hh t ht).1.differentiableWithinAt
    rw [interior_Icc]; exact fun t ht => (hh t ht).2
  exact pos_of_mul_pos_right ((mul_pos (exp_pos _) hp).trans_le
    (hm (left_mem_Icc.mpr hl) (right_mem_Icc.mpr hl) hl)) (exp_pos _).le

theorem feedback {p q : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1)
    (hc : 0 < c) (hcp : c ≤ p) (hpq : p ≤ q) :
    -(1/c)*(X q-X p) ≤ H q-H p := by
  let f := fun t => H t+(1/c)*X t
  have hh (z : ℝ) (hz : z ∈ Icc p q) : z ∈ Ioo (0:ℝ) 1 :=
    ⟨hp.1.trans_le hz.1,hz.2.trans_lt hq.2⟩
  have hd (z : ℝ) (hz : z ∈ Icc p q) : HasDerivAt f (Hz z+(1/c)*Xz z) z :=
    (Hd (hh z hz).1).add ((Xd (hh z hz)).const_mul _)
  have hm : MonotoneOn f (Icc p q) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hd z (interior_subset hz)).differentiableAt.differentiableWithinAt)
    intro z hz'
    have hz := interior_subset hz'
    have hv := hh z hz
    have h₀ := hv.1
    have h₁ : 0 < 1-z^2 := by nlinarith [hv.2]
    have he : 1/(4*z^2) ≤ (1/c)*Xz z := by
      rw [Xz,one_div_mul_one_div]
      apply one_div_le_one_div_of_le (by positivity)
      linarith only [mul_nonneg (sub_nonneg.mpr (hcp.trans hz.1)) h₀.le,
        show 0 ≤ c*z^3 by positivity,sq_nonneg z]
    rw [(hd z hz).deriv,Hz]
    linarith [(u_bounds hv).1]
  have ht := hm (left_mem_Icc.mpr hpq) (right_mem_Icc.mpr hpq) hpq
  dsimp [f] at ht
  linarith

namespace Curve
variable (p q : Curve r)

theorem xcont : ContinuousOn p.x (Ioc 0 r) :=
  ContinuousOn.comp (fun _ h => (Xd h).continuousAt.continuousWithinAt) p.zcont p.zmem

theorem terminal_le (hl : 0 ≤ l) (hb : b ∈ Ioc l r)
    (h : ∀ t ∈ Ioo l b, p.z t ≤ q.z t) : p.z b ≤ q.z b := by
  obtain ⟨s,h₁,h₂⟩ := exists_between hb.1
  have he := closure_Ioo h₂.ne
  have hs : closure (Ioo s b) ⊆ Ioc 0 r := by
    rw [he]; exact fun _ ht => ⟨(hl.trans_lt h₁).trans_le ht.1,ht.2.trans hb.2⟩
  exact le_on_closure (fun t (ht : t ∈ Ioo s b) => h t ⟨h₁.trans ht.1,ht.2⟩)
    (p.zcont.mono hs) (q.zcont.mono hs) (he.symm ▸ right_mem_Icc.mpr h₂.le)

theorem terminal_lt (hl : 0 < l) (hb : b ∈ Icc l r) (h₀ : p.z l < q.z l)
    (h : ∀ t ∈ Ioo l b, p.Below q t) : p.z b < q.z b := by
  have hs : Icc l b ⊆ Ioc 0 r := fun t ht => ⟨hl.trans_le ht.1,ht.2.trans hb.2⟩
  obtain ⟨s,hsm,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hb.1) (p.zcont.mono hs)
  have hl' := hs (left_mem_Icc.mpr hb.1)
  have ht' := hs (right_mem_Icc.mpr hb.1)
  apply (Xmono.lt_iff_lt (p.zmem b ht') (q.zmem b ht')).mp
  apply sub_pos.mp
  apply persist (c := 1/p.z s) hb.1 ((q.xcont.mono hs).sub (p.xcont.mono hs))
    (sub_pos.mpr (Xmono (p.zmem l hl') (q.zmem l hl') h₀))
  intro t ht
  have ht₀ := hs (Ioo_subset_Icc_self ht)
  have hu : t ∈ Ioo 0 r := ⟨ht₀.1,ht.2.trans_le hb.2⟩
  refine ⟨_,(q.xd hu).sub (p.xd hu),?_⟩
  have hh := feedback (p.zmem t ht₀) (q.zmem t ht₀) (p.zmem s (hs hsm)).1
    (hm (Ioo_subset_Icc_self ht)) (h t ht).1
  change -(1/p.z s)*(X (q.z t)-X (p.z t)) ≤ _
  linarith [(h t ht).2]

end Curve
end
end FourCycles.Response.Order
