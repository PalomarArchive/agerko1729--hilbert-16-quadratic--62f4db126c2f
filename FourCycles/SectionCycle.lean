module

public import FourCycles.AnalyticRay
public import FourCycles.Isolation

@[expose] public section

/-! # Existence of a limit cycle from a compact strictly trapping region -/

namespace FourCycles.Rotation
open Set

theorem cycle_of_section {F : Field} {K : Set Plane} (hK : IsCompact K)
    (ht : Turns F K) (hin : Inward F K) (h0 : F.eval 0 = 0)
    {l h : ℝ} (hl : 0 < l) (hlh : l < h)
    (hsec : ∀ z ∈ K, z ∈ ray → z.1 ∈ Icc l h) (hk : ∀ r ∈ Icc l h, (r,0) ∈ K) :
    ∃ Γ ∈ F.cycles, Γ ⊆ interior K := by
  have H (r : ℝ) : ∃ u : ℝ, r ∈ Icc l h → u ∈ Ioo l h ∧ F.FirstHit ray (r,0) (u,0) := by
    by_cases hr : r ∈ Icc l h
    · obtain ⟨v,⟨_,hvr⟩,hret⟩ := ht.first_hit hK hin.traps (hk r hr) ⟨hl.trans_le hr.1,rfl⟩
      have ho : v ∈ interior K := by
        obtain ⟨T,hT,z,hz,hz',hd,_⟩ := hret
        rw [← hz']
        exact hin hd (hz.symm ▸ hk r hr) T ⟨hT,le_rfl⟩
      have he : (v.1,0) = v := Prod.ext rfl hvr.2.symm
      let O := Ioi (0:ℝ) ∩ (fun r : ℝ => (r,0)) ⁻¹' interior K
      have hO : IsOpen O := isOpen_Ioi.inter
        (isOpen_interior.preimage (continuous_id.prodMk continuous_const))
      have hOsub : O ⊆ Icc l h := fun y hy =>
        hsec (y,0) (interior_subset hy.2) ⟨hy.1,rfl⟩
      have hv : v.1 ∈ O := ⟨hvr.1,show (v.1,0) ∈ interior K by rwa [he]⟩
      have hp := interior_maximal hOsub hO hv
      rw [interior_Icc] at hp
      exact ⟨v.1,fun _ => ⟨hp,by rwa [he]⟩⟩
    · exact ⟨0,fun hx => (hr hx).elim⟩
  choose f hf using H
  have hret := fun r hr => (hf r hr).2
  obtain ⟨hc,ha⟩ := analytic_hit hl h0 (fun r hr => Ioo_subset_Icc_self (hf r hr).1)
    hret (fun r hr => ht.transverse (hk r hr) ⟨hl.trans_le hr.1,rfl⟩)
  exact annulus_cycle hK ht hin hl hlh hsec hk (fun r hr => (hf r hr).1) hret hc ha

end FourCycles.Rotation
