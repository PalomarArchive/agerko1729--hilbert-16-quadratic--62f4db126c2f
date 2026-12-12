module

public import FourCycles.StableSmooth
public import FourCycles.StableAux

@[expose] public section

/-! # Removing the pole from the small-ratio force -/

namespace FourCycles.One.Stable.Power
open Set
noncomputable section
set_option maxHeartbeats 1600000

variable {p : Params} {l n r b c x : ℝ}

namespace Range
variable (w : Range p b c)
include w

theorem force (hx : 0 < x) (ha : x ≠ p.A) :
    Saddle.W p x = Ω p x+p.α*Saddle.pole p x :=
  Saddle.force_regular p w.H.1 w.k.ne' w.q.ne' (by linarith [w.q]) w.H.2.2.2 hx ha

theorem gamma : p.γ ∈ Ioo 0 (1/4) := by rw [←Positive.gamma_eq];exact Positive.gamma_bounds w.q

theorem beyond (hx : index p ≤ x) : Saddle.F p x < 0 := by
  have hq := w.q
  have hA := w.H.1
  have hk := w.k
  have h₀ := w.pos.trans_le hx
  have h₁ : 1/(p.q*x) ≤ 1/p.k :=
    one_div_le_one_div_of_le hk (by rw [←w.qindex];gcongr)
  have h₂ := div_lt_div_of_pos_right (show 1-p.A<1 by linarith) (mul_pos hq h₀)
  have h₃ : 0 < p.A/((1+p.q)*x^2) := by positivity
  apply mul_neg_of_pos_of_neg (Saddle.S_pos p h₀)
  unfold Saddle.K;rw [neg_div];linarith only [h₁,h₂,h₃]

theorem base_bound (hs : p.A ≤ b) (hx : x ∈ Ioo 0 p.A) :
    Ω p x < p.γ*Saddle.height p x + Ω p p.A := by
  let f := fun t => Ω p t-p.γ*Saddle.height p t
  have hm : StrictMonoOn f (Ioc 0 p.A) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc _ _) (fun _ ht =>
      ((w.smooth_cont ht.1).continuousAt.sub
        ((Saddle.height_derivative p w.H ht.1).continuousAt.const_mul _)).continuousWithinAt)
    rw [interior_Ioc]
    intro t ht
    have hh := ((w.smooth_deriv ht.1 ht.2.ne).sub
      ((Saddle.height_derivative p w.H ht.1).const_mul p.γ)).deriv
    change deriv f t = _ at hh
    have hz := positive_left ht (ht.2.trans_le hs) (ht.2.trans w.ac)
    change 0 < deriv f t
    linarith only [hh,mul_neg_of_pos_of_neg (mul_pos w.cfpos hz) (Saddle.heightD_left p ht.1 ht.2)]
  have hh := hm (Ioo_subset_Ioc_self hx) ⟨w.H.1,le_rfl⟩ hx.2
  unfold f at hh
  rw [Saddle.height_zero] at hh
  linarith only [hh]

theorem force_positive (hf : 0 < Ω p p.A) (hx : p.A < x) : 0 < Ω p x := by
  have h₀ := w.H.1.trans hx
  rcases le_total b x with hb|hb
  · have hβ : 0 < p.β := by
      have := w.pos
      have := w.bpos
      have := w.bpos.trans w.bc
      rw [w.beta,w.roots,add_sub_cancel_left]
      exact mul_pos (neg_pos.mpr w.theta) (by positivity)
    have ht := w.beyond (w.bot.le.trans hb)
    unfold Ω
    have hJ : 0 < Saddle.J p x := div_pos (Saddle.S_pos p h₀) (by linarith)
    exact add_pos (sub_pos.mpr ((mul_neg_of_neg_of_pos w.theta (Saddle.S_pos p h₀)).trans
      (mul_pos_of_neg_of_neg (neg_neg_of_pos w.gamma.1) ht))) (mul_pos hβ hJ)
  have hm : StrictMonoOn (Ω p) (Icc p.A b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => (w.smooth_cont (w.H.1.trans_le ht.1)).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro t ht
    have h₁ := w.H.1.trans ht.1
    have hz : ζ p.A b c t < 0 := mul_neg_of_pos_of_neg (by positivity)
      (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr ht.2) (sub_pos.mpr (ht.2.trans w.bc)))
        (sub_pos.mpr ht.1))
    rw [(w.smooth_deriv h₁ ht.1.ne').deriv]
    exact mul_pos (sub_pos.mpr ((mul_neg_of_pos_of_neg w.cfpos hz).trans w.gamma.1))
      (Saddle.heightD_right p h₁ ht.1)
  exact hf.trans (hm (left_mem_Icc.mpr (hx.le.trans hb)) ⟨hx.le,hb⟩ hx)

theorem section_positive (a : Saddle.Waves p l n r) (hl : l ∈ Ioo 0 p.A)
    (ha : 0 ≤ p.α) (hs : p.A ≤ b) : 0 < Ω p p.A := by
  obtain ⟨t,ht,hw⟩ := a.e.above_affine a.rpos
  obtain ⟨h₁,h₂,h₃,_⟩ := Saddle.left_spec p w.H hl.1 hl.2 (a.he ▸ Ioo_subset_Ioc_self ht)
  have hlow := hl.1.trans_le h₁
  have hh := w.base_bound hs ⟨hlow,h₂⟩
  rw [h₃] at hh
  rw [a.we,Function.comp_apply,w.force hlow h₂.ne] at hw
  have hneg := div_neg_of_pos_of_neg (Saddle.S_pos p hlow) (sub_neg.mpr h₂)
  change Saddle.pole p _ < 0 at hneg
  linarith only [hh,hw,mul_nonpos_of_nonneg_of_nonpos ha hneg.le,
    mul_lt_mul_of_pos_right w.gamma.2 ht.1]

theorem earlier (a : Saddle.Waves p l n r) (hl : l ∈ Ioo 0 p.A) (hr : p.A < n)
    (ha : 0 < p.α) (hs : p.A ≤ b) {z ν : ℝ} (h : a.e.Last a.i z ν) :
    ∃ t ∈ Ioo z r, ζ p.A b c (Saddle.left p (a.e.U t)) < ζ p.A b c (Saddle.right p (a.i.U t)) := by
  let f := Ω p ∘ Saddle.left p
  let g := Ω p ∘ Saddle.right p
  have hf := w.section_positive a hl ha.le hs
  have h₁ (t : ℝ) (ht : t ∈ Ioc 0 (a.e.U 0)) :
      HasDerivAt f (p.γ-cf p*ζ p.A b c (Saddle.left p t)) t ∧ a.e.W t < f t := by
    obtain ⟨hA,hB,_,hd⟩ := Saddle.left_spec p w.H hl.1 hl.2 (a.he ▸ ht)
    have hp := hl.1.trans_le hA
    constructor
    · have hv := (w.smooth_deriv hp hB.ne).comp _ hd
      simpa only [mul_assoc,mul_inv_cancel₀ (Saddle.heightD_left p hp hB).ne,mul_one] using hv
    rw [a.we,Function.comp_apply,w.force hp hB.ne]
    exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg ha
      (div_neg_of_pos_of_neg (Saddle.S_pos p hp) (sub_neg.mpr hB)))
  have h₂ (t : ℝ) (ht : t ∈ Ioc 0 (a.i.U 0)) :
      HasDerivAt g (p.γ-cf p*ζ p.A b c (Saddle.right p t)) t ∧ 0 ≤ g t ∧ g t < a.i.W t := by
    obtain ⟨hA,_,_,hd⟩ := Saddle.right_spec p w.H hr (a.hi ▸ ht)
    have hp := w.H.1.trans hA
    refine ⟨?_,(w.force_positive hf hA).le,?_⟩
    · have hv := (w.smooth_deriv hp hA.ne').comp _ hd
      simpa only [mul_assoc,mul_inv_cancel₀ (Saddle.heightD_right p hp hA).ne',mul_one] using hv
    rw [a.wi,Function.comp_apply,w.force hp hA.ne']
    exact lt_add_of_pos_right _ (mul_pos ha (div_pos (Saddle.S_pos p hp) (sub_pos.mpr hA)))
  have hf' : ContinuousOn f (Icc 0 (a.e.U 0)) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl|ht'
    · rw [a.he]
      apply ContinuousAt.comp_continuousWithinAt _ ((Saddle.left_cont p w.H hl.1 hl.2) _ (a.he ▸ ht))
      rw [Saddle.left_zero p w.H]
      exact (w.smooth_cont w.H.1).continuousAt
    exact (h₁ _ ⟨ht',ht.2⟩).1.continuousAt.continuousWithinAt
  have hg' : ContinuousOn g (Icc 0 (a.i.U 0)) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl|ht'
    · rw [a.hi]
      apply ContinuousAt.comp_continuousWithinAt _ ((Saddle.right_cont p w.H hr) _ (a.hi ▸ ht))
      rw [Saddle.right_zero p w.H]
      exact (w.smooth_cont w.H.1).continuousAt
    exact (h₂ _ ⟨ht',ht.2⟩).1.continuousAt.continuousWithinAt
  have he : f 0 = g 0 := by simp [f,g,Saddle.left_zero p w.H,Saddle.right_zero p w.H]
  obtain ⟨t,ht,hq⟩ := h.regular_sample hf' hg'
    (fun t ht => ⟨(h₁ _ (Ioo_subset_Ioc_self ht)).1.differentiableAt,(h₁ _ (Ioo_subset_Ioc_self ht)).2⟩)
    (fun t ht => ⟨(h₂ _ (Ioo_subset_Ioc_self ht)).1.differentiableAt,(h₂ _ (Ioo_subset_Ioc_self ht)).2⟩) he
  have ht' : t ∈ Ioo 0 r := ⟨h.mem.1.trans ht.1,ht.2⟩
  rw [(h₁ _ (Ioo_subset_Ioc_self (a.e.Umem ht'))).1.deriv,
    (h₂ _ (Ioo_subset_Ioc_self (a.i.Umem ht'))).1.deriv,sub_lt_sub_iff_left] at hq
  exact ⟨t,ht,lt_of_mul_lt_mul_left hq w.cfpos.le⟩

end Range

end
end FourCycles.One.Stable.Power
