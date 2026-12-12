module

public import FourCycles.ThreeOpen
public import FourCycles.RegularBand

@[expose] public section

/-!
# Counting hyperbolic cycles by simple radial returns

The first outer cycle supplies the disk of return arcs
needed to count an additional small cycle.
-/

namespace FourCycles.Confinement

open Set

noncomputable section

variable {F : Field} {a : Plane}

theorem simple_rays_count (hs : a∈F.good) (hp : F.T (1,0)=0) {S : Set ℝ}
    (h : ∀ x∈S, HasRay F a x ∧ SimpleRoot (delta F a) x) :
    S.encard ≤ (F.hyperbolicNest a).encard := by
  classical
  have hex (x : ℝ) : ∃ Γ : Orbit, x∈S → Γ∈F.hyperbolicNest a ∧ Γ∩markRay a={launch a x} := by
    by_cases hx : x∈S
    · obtain ⟨hr,h₀,h₁⟩ := h x hx
      obtain ⟨Γ,he,hp'⟩ := hr.orbit hs.1 (sub_eq_zero.mp h₀)
      have hm : launch a x ∈ Γ∩markRay a := he.symm ▸ mem_singleton _
      have hi := periodic_inside hp'.periodic hs hp hm.1
      rw [delta_eq hr hs.1,sub_ne_zero] at h₁
      have ht : F.hyperbolic Γ := ⟨_,_,hp',h₁⟩
      exact ⟨Γ,fun _ => ⟨⟨⟨hyperbolic_cycle ht,hs.1,hi⟩,ht⟩,he⟩⟩
    exact ⟨∅,fun h => (hx h).elim⟩
  choose Γ hΓ using hex
  apply Set.encard_le_encard_of_injOn (f := Γ) (fun x hx => (hΓ x hx).1)
  intro x hx y hy he
  have hh := (hΓ x hx).2
  rw [he,(hΓ y hy).2] at hh
  exact launch_injective a (singleton_injective hh.symm)

theorem generic_four {L R : ℝ} (hs : a∈F.good) (hp : F.T (1,0)=0) (hL : 0<L)
    (hr : ∀ x∈Icc L R, HasRay F a x)
    (hl : (∀ x∈Ioo 0 L, HasRay F a x) → ∃ x∈Ioo 0 L, SimpleRoot (delta F a) x)
    (h : SimpleThree (delta F a) L R) : 4≤(F.hyperbolicNest a).encard := by
  obtain ⟨y,z,w,hy,hyz,hzw,hw,sy,sz,sw⟩ := h
  have hyR := (hyz.trans hzw).trans hw
  have hY := hr y ⟨hy.le,hyR.le⟩
  obtain ⟨Γ,hΓ,hp'⟩ := hY.orbit hs.1 (sub_eq_zero.mp sy.1)
  have hm : launch a y ∈ Γ ∩ markRay a := hΓ.symm ▸ mem_singleton _
  have hd := disk_return hp'.periodic (periodic_inside hp'.periodic hs hp hm.1)
    hs.1 hp (hL.trans hy) hm.1
  obtain ⟨x,hx,sx⟩ := hl (fun r hr => hd r ⟨hr.1,(hr.2.trans hy).le⟩)
  have hxy := hx.2.trans hy
  have hn : ({x,y,z,w} : Set ℝ).encard=4 := Set.encard_eq_four.mpr
    ⟨x,y,z,w,hxy.ne,(hxy.trans hyz).ne,((hxy.trans hyz).trans hzw).ne,
      hyz.ne,(hyz.trans hzw).ne,hzw.ne,rfl⟩
  rw [←hn]
  apply simple_rays_count hs hp
  intro t ht
  simp only [mem_insert_iff,mem_singleton_iff] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact ⟨hd _ ⟨hx.1,hxy.le⟩,sx⟩
  · exact ⟨hY,sy⟩
  · exact ⟨hr _ ⟨(hy.trans hyz).le,(hzw.trans hw).le⟩,sz⟩
  · exact ⟨hr _ ⟨((hy.trans hyz).trans hzw).le,hw.le⟩,sw⟩

end
end FourCycles.Confinement
