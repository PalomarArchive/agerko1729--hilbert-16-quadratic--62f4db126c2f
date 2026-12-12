module

public import FourCycles.ImplicitStrip

@[expose] public section

/-! # Four equal fitted values force a gap at the endpoint -/
namespace FourCycles.Flight.Implicit
open Set Filter
open scoped Topology
noncomputable section

theorem four {f : Joint} {s : Family} {l b d r : ℝ}
    (h₁ : l<b) (h₂ : b<d) (h₃ : d<r)
    (hv : ∀ t ∈ Icc 0 1, ∀ x ∈ Icc l r, Trial f s (t,x))
    (h : ∀ t ∈ Icc 0 1, ∀ x ∈ Icc l r, let k := fun y => f ((t,y),s (t,x))
      deriv k x=0 → iteratedDeriv 2 k x=0 → 0 < iteratedDeriv 3 k x)
    (ho : ∀ t ∈ Ico 0 1, ∀ x ∈ Icc l r, gap f s t x=0 → deriv (fun u => gap f s u x) t < 0)
    (he : ∀ x ∈ ({l,b,d,r} : Set ℝ), s (0,x) = 0) : Strip.gap (gap f s) l r 1 := by
  have hs := regular hv h
  apply hs.persist (hs.opens fun t ht x hx he => .inr (.inr (ho t ht x hx he))) zero_le_one
  have h₀ : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have zero {a c : ℝ} (ha : l ≤ a) (hac : a < c) (hc : c ≤ r) (hu : s (0,a) = s (0,c)) :
      ∃ x ∈ Ioo a c, gap f s 0 x=0 := by
    have hm : Icc a c ⊆ Icc l r := Icc_subset_Icc ha hc
    obtain ⟨x,hx,he'⟩ := exists_deriv_eq_zero (f := fun y => s (0,y)) hac
      (fun y hy => (hv 0 h₀ y (hm hy)).row.continuousAt.continuousWithinAt) hu
    have hg := (hv 0 h₀ x (hm (Ioo_subset_Icc_self hx))).ratio
    rw [he',zero_mul,add_zero] at hg
    exact ⟨x,hx,hg⟩
  have hl := he l (by simp)
  have hb := he b (by simp)
  have hd := he d (by simp)
  have hr := he r (by simp)
  obtain ⟨x,hx,fx⟩ := zero le_rfl h₁ (h₂.trans h₃).le (hl.trans hb.symm)
  obtain ⟨y,hy,fy⟩ := zero h₁.le h₂ h₃.le (hb.trans hd.symm)
  obtain ⟨z,hz,fz⟩ := zero (h₁.trans h₂).le h₃ le_rfl (hd.trans hr.symm)
  have hm : y ∈ Icc l r := ⟨(h₁.trans hy.1).le,(hy.2.trans h₃).le⟩
  by_contra hn
  have hmax : IsLocalMax (gap f s 0) y := by
    filter_upwards [Ioo_mem_nhds (hx.2.trans hy.1) (hy.2.trans hz.1)] with t ht
    rw [fy]
    exact le_of_not_gt fun hp => hn ⟨x,t,z,hx.1.le,ht.1,ht.2,hz.2.le,fx.le,hp,fz.le⟩
  have hpos := (hs.curvature 0 h₀ y hm fy hmax.deriv_eq_zero).2
  have hi := isLocalMin_of_deriv_deriv_pos hpos hmax.deriv_eq_zero (hs.row h₀ hm)
  have ht : gap f s 0 =ᶠ[𝓝 y] fun _ => gap f s 0 y := by
    filter_upwards [hmax,hi] with t ht ht'
    exact le_antisymm ht ht'
  rw [ht.deriv.deriv_eq] at hpos
  simp at hpos

end
end FourCycles.Flight.Implicit
