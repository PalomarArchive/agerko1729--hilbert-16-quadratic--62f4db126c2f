module

public import Mathlib.LinearAlgebra.AffineSpace.Ordered
public import FourCycles.Isolation

@[expose] public section

/-! # Inward flow on a finite intersection of inequalities -/

namespace FourCycles.Rotation
open Set Filter
open scoped Topology

theorem guards_inward (F : Field) {ι : Type*} [Finite ι] (g v : ι → Plane → ℝ)
    (hg : ∀ i, Continuous (g i))
    (hv : ∀ i {z : ℝ → Plane} {t}, HasDerivAt z (F.eval (z t)) t →
      HasDerivAt (fun u => g i (z u)) (v i (z t)) t)
    (hi : ∀ i y, (∀ j, 0 ≤ g j y) → g i y = 0 → 0 < v i y) :
    Inward F {y | ∀ j, 0 ≤ g j y} := by
  let K := {y | ∀ j, 0 ≤ g j y}
  have hK : IsClosed K := by
    simp only [K, ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (hg i)
  intro z a b hode ha
  have hc : ContinuousOn z (Icc a b) := fun t ht => (hode t ht).continuousAt.continuousWithinAt
  have hclosed : IsClosed (z ⁻¹' K ∩ Icc a b) := by
    rw [inter_comm]
    exact hc.preimage_isClosed_of_isClosed isClosed_Icc hK
  have hstay : Icc a b ⊆ z ⁻¹' K := by
    apply hclosed.Icc_subset_of_forall_mem_nhdsWithin ha
    rintro t ⟨hkt, ht⟩
    have hnext (i) : ∀ᶠ u in 𝓝[>] t, 0 ≤ g i (z u) := by
      have hd := hv i (hode t (Ico_subset_Icc_self ht))
      rcases (hkt i).eq_or_lt with he | hp
      · have hl := hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE t)
        filter_upwards [hl.eventually (eventually_gt_nhds (hi i _ hkt he.symm)),
          self_mem_nhdsWithin] with u hu hu'
        exact (pos_of_slope_pos hu' hu he.symm).le
      · exact ((hd.continuousAt.eventually_const_lt hp).filter_mono nhdsWithin_le_nhds).mono
          fun _ h => h.le
    exact eventually_all.mpr hnext
  intro t ht
  have hk := hstay (Ioc_subset_Icc_self ht)
  have hpos (i) : 0 < g i (z t) := by
    rcases (hk i).eq_or_lt with he | hp
    · have hd := hv i (hode t (Ioc_subset_Icc_self ht))
      have hl := hd.tendsto_slope.mono_left (nhdsLT_le_nhdsNE t)
      have hn : ∀ᶠ u in 𝓝[<] t, False := by
        filter_upwards [hl.eventually (eventually_gt_nhds (hi i _ hk he.symm)),
          Ioo_mem_nhdsLT ht.1] with u hu hu'
        exact (neg_of_slope_pos hu'.2 hu he.symm).not_ge
          (hstay ⟨hu'.1.le,hu'.2.le.trans ht.2⟩ i)
      exact hn.exists.elim (fun _ h => h.elim)
    · exact hp
  apply mem_interior_iff_mem_nhds.mpr
  exact eventually_all.mpr fun i =>
    ((hg i).continuousAt.eventually_const_lt (hpos i)).mono fun _ h => h.le

end FourCycles.Rotation
