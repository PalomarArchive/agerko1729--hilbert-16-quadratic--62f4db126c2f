module

public import FourCycles.SaddleHeight

@[expose] public section

/-!
# Equal-value pairs through a maximum (Lemma 5.1)

Use the right endpoint as a parameter. This only requires the inverse
on the increasing side of the tested pair. No derivative at the
maximum itself enters the argument.
-/

namespace FourCycles
open Set Filter
open scoped Topology
noncomputable section

structure Peak where
  b : ℝ
  pos : 0 < b
  U : ℝ → ℝ
  D : ℝ → ℝ
  smooth : ∀ y, 0 < y → HasStrictDerivAt U (D y) y
  rises : ∀ y ∈ Ioo 0 b, 0 < D y
  falls : ∀ y ∈ Ioi b, D y < 0

namespace Peak
variable (v : Peak)

theorem inc : StrictMonoOn v.U (Ioc 0 v.b) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
    (fun y hy => (v.smooth y hy.1).hasDerivAt.continuousAt.continuousWithinAt)
  rw [interior_Ioc]
  intro y hy
  rw [(v.smooth y hy.1).hasDerivAt.deriv]; exact v.rises y hy

theorem dec : StrictAntiOn v.U (Ici v.b) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
    (fun y hy => (v.smooth y (v.pos.trans_le hy)).hasDerivAt.continuousAt.continuousWithinAt)
  rw [interior_Ici]
  intro y hy
  rw [(v.smooth y (v.pos.trans hy)).hasDerivAt.deriv]; exact v.falls y hy

theorem straddle {l n : ℝ} (hl : 0 < l) (hln : l < n) (heq : v.U l = v.U n) :
    l < v.b ∧ v.b < n := by
  constructor
  · by_contra! h
    exact (v.dec h (h.trans hln.le) hln).ne heq.symm
  by_contra! h
  exact (v.inc ⟨hl,hln.le.trans h⟩ ⟨hl.trans hln,h⟩ hln).ne heq

def partner := Function.invFunOn v.U (Ioc 0 v.b) ∘ v.U

theorem partner_eq {l n : ℝ} (hl : l ∈ Ioc 0 v.b) (heq : v.U l = v.U n) :
    v.partner n = l := by
  unfold partner Function.comp
  rw [← heq]
  exact v.inc.injOn.leftInvOn_invFunOn hl

@[simp] theorem partner_b : v.partner v.b = v.b := v.partner_eq ⟨v.pos,le_rfl⟩ rfl

structure Pair (v : Peak) (n : ℝ) : Prop where
  left : v.partner n ∈ Ioo 0 v.b
  right : v.b < n
  eqn : v.U (v.partner n) = v.U n

theorem pair_of_eq {l n : ℝ} (hl : 0 < l) (hln : l < n) (heq : v.U l = v.U n) :
    v.Pair n ∧ v.partner n = l := by
  obtain ⟨hm,hn⟩ := v.straddle hl hln heq
  have ht := v.partner_eq ⟨hl,hm.le⟩ heq
  exact ⟨⟨by rw [ht];exact ⟨hl,hm⟩,hn,by rwa [ht]⟩,ht⟩

variable {v} {n : ℝ} (h : v.Pair n)
include h

theorem Pair.shrink {t : ℝ} (ht : t ∈ Ioc v.b n) : v.Pair t := by
  have hc : ContinuousOn v.U (Icc (v.partner n) v.b) :=
    fun y hy => (v.smooth y (h.left.1.trans_le hy.1)).hasDerivAt.continuousAt.continuousWithinAt
  have he : v.U t ∈ Icc (v.U (v.partner n)) (v.U v.b) := by
    rw [h.eqn]
    exact ⟨v.dec.antitoneOn ht.1.le h.right.le ht.2,(v.dec (by simp) ht.1.le ht.1).le⟩
  obtain ⟨x,hx,hU⟩ := intermediate_value_Icc h.left.2.le hc he
  exact (v.pair_of_eq (h.left.1.trans_le hx.1) (hx.2.trans_lt ht.1) hU).1

theorem Pair.left_lt {t : ℝ} (ht : t ∈ Ioo v.b n) : v.partner n < v.partner t := by
  have s := h.shrink ⟨ht.1,ht.2.le⟩
  apply (v.inc.lt_iff_lt ⟨h.left.1,h.left.2.le⟩ ⟨s.left.1,s.left.2.le⟩).mp
  rw [h.eqn,s.eqn]
  exact v.dec ht.1.le h.right.le ht.2

theorem Pair.dpartner : HasDerivAt v.partner (v.D n / v.D (v.partner n)) n := by
  have h₁ := v.smooth (v.partner n) h.left.1
  have h₂ : HasDerivAt (Function.invFunOn v.U (Ioc 0 v.b)) (v.D (v.partner n))⁻¹ (v.U n) := by
    rw [← h.eqn]
    apply (h₁.to_local_left_inverse (v.rises _ h.left).ne' ?_).hasDerivAt
    filter_upwards [Ioo_mem_nhds h.left.1 h.left.2] with y hy
    exact v.inc.injOn.leftInvOn_invFunOn ⟨hy.1,hy.2.le⟩
  rw [div_eq_inv_mul]
  exact h₂.comp n (v.smooth n (v.pos.trans h.right)).hasDerivAt

theorem Pair.cont : ContinuousOn v.partner (Icc v.b n) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | he
  · rw [ContinuousWithinAt,partner_b]
    apply tendsto_order.mpr
    constructor
    · intro a ha
      obtain ⟨w,hw,hw'⟩ := exists_between (max_lt v.pos ha)
      have hw₀ := (le_max_left 0 a).trans_lt hw
      have he := v.inc ⟨hw₀,hw'.le⟩ ⟨v.pos,le_rfl⟩ hw'
      have hu := (v.smooth v.b v.pos).hasDerivAt.continuousAt.eventually (eventually_gt_nhds he)
      filter_upwards [self_mem_nhdsWithin,hu.filter_mono nhdsWithin_le_nhds] with x hx hu
      rcases eq_or_lt_of_le hx.1 with rfl | hl
      · simpa using ha
      have s := h.shrink ⟨hl,hx.2⟩
      refine ((le_max_right 0 a).trans_lt hw).trans ?_
      apply (v.inc.lt_iff_lt ⟨hw₀,hw'.le⟩ ⟨s.left.1,s.left.2.le⟩).mp
      rwa [s.eqn]
    · intro a ha
      filter_upwards [self_mem_nhdsWithin] with x hx
      rcases eq_or_lt_of_le hx.1 with rfl | hl
      · simpa using ha
      exact (h.shrink ⟨hl,hx.2⟩).left.2.trans ha
  exact (h.shrink ⟨he,ht.2⟩).dpartner.continuousAt.continuousWithinAt

end Peak
end
end FourCycles
