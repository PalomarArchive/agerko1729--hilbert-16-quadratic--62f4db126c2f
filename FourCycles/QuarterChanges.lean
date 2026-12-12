module

public import FourCycles.QuarterFlight
public import FourCycles.JacobiPair

@[expose] public section

/-!
# The imbalance switch of a paired contact

The lower exterior slope yields a quarter barrier. If
the two asymmetries were ordered throughout the interval,
the first responses would be strictly ordered at its end.
The component comparison locates the unique switch.
-/

namespace FourCycles

open Set Filter Response.Order
open scoped Topology

noncomputable section

namespace Response.Order.Profile

variable {r : ℝ} {p q : Profile r}

theorem Test.both (h : Test p q) (hr : 0<r) (ht : q.T r=p.T r) :
    (∃ x ∈ Ioo 0 r, p.z x < q.z x) ∧ (∃ y ∈ Ioo 0 r, q.z y < p.z y) := by
  have hb := below h.low
  have ha := hb.barrier p.toVarying
  have hp : ∃ x ∈ Ioo 0 r, p.z x < q.z x := by
    by_contra! hu
    have hd : q.toVarying.Barrier := by
      intro t hT
      have hv := Ioo_subset_Ioc_self hT
      have he := q.toVarying.above_star hv (fun s hs => (hu s ⟨hs.1,hs.2.trans hT.2⟩).trans
        (hb.z_le p.toVarying ⟨hs.1,(hs.2.trans hT.2).le⟩))
      exact (q.toVarying.of_above_star hv he).mono (fun _ hx =>
        ⟨(q.zmem t hv).1.trans_le hx.1,hx.2⟩)
    have hz : EqOn q.z p.z (Ioo 0 r) := by
      intro t hT
      refine (hu _ hT).antisymm ?_
      by_contra! hn
      exact ht.le.not_gt ((Varying.Barrier.compare q.toVarying p.toVarying hd
        ⟨hr,le_rfl⟩ hu).2 ⟨t,hT,hn⟩)
    let t := r/2
    have hv : t ∈ Ioo 0 r := ⟨half_pos hr,half_lt_self hr⟩
    have he := (Varying.Barrier.compare q.toVarying p.toVarying hd
      (Ioo_subset_Ioc_self hv) (fun s hs => hu s ⟨hs.1,hs.2.trans hv.2⟩)).1
    have hh := h.direction hv hv.2 (hz hv) he
    have hE : q.z =ᶠ[𝓝 t] p.z := Filter.Eventually.mono (isOpen_Ioo.mem_nhds hv) (fun _ hx => hz hx)
    rw [hE.deriv_eq] at hh
    exact hh.false
  refine ⟨hp,?_⟩
  by_contra! hu
  exact ht.ge.not_gt ((Varying.Barrier.compare p.toVarying q.toVarying ha ⟨hr,le_rfl⟩ hu).2 hp)

theorem Test.changes (h : Test p q) (hr : 0<r) (hz : q.z r=p.z r) (ht : q.T r=p.T r) :
    ∃ u∈Ioo 0 r, (∀ s∈Ioo 0 u, p.z s<q.z s) ∧
      (∀ s∈Ioo u r, q.z s≤p.z s) ∧ ∃ s∈Ioo u r, q.z s<p.z s := by
  obtain ⟨⟨x,hx,hx'⟩,⟨y,hy,hy'⟩⟩ := h.both hr ht
  let S := {x∈Ioo 0 r | p.z x<q.z x}
  have hxS : x∈S := ⟨hx,hx'⟩
  have hm : y∈upperBounds S := by
    intro t hv
    by_contra! ha
    exact hy'.not_gt (h.earlier hy.1 ha hv.1.2 le_rfl le_rfl hz.le hv.2)
  have hv := csSup_le ⟨x,hxS⟩ hm
  have hh := hx.1.trans_le (le_csSup ⟨y,hm⟩ hxS)
  refine ⟨sSup S,⟨hh,hv.trans_lt hy.2⟩,?_,?_,?_⟩
  · intro t hT
    obtain ⟨z,hzS,he⟩ := exists_lt_of_lt_csSup ⟨x,hxS⟩ hT.2
    exact h.earlier hT.1 he hzS.1.2 le_rfl le_rfl hz.le hzS.2
  · intro s hs
    by_contra! hn
    exact hs.1.not_ge (le_csSup ⟨y,hm⟩ (show s∈S from ⟨⟨hh.trans hs.1,hs.2⟩,hn⟩))
  have hnear := (q.zd _ hy).continuousAt.eventually_lt (p.zd _ hy).continuousAt hy'
  obtain ⟨s,hs,hs'⟩ := ((show ∀ᶠ s in 𝓝[>] y, s∈Ioo y r from Ioo_mem_nhdsGT hy.2).and
    (hnear.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨s,⟨hv.trans_lt hs.1,hs.2⟩,hs'⟩

end Response.Order.Profile

namespace Quarter

variable {Mi Me ti te : ℝ → ℝ} {E a b : ℝ} {c : Perko.Chart} {s₁ s₂ : Response.Side c}
    (d : s₁.Data Mi ti E a) (w : s₂.Data Me te E b) {I : d.v.Folding} {O : w.v.Folding}

theorem changes (f : Forces I O) (h₀ : Mi E=Me E)
    (h₁ : ti E=te E) (h₂ : deriv ti E=deriv te E) : Jacobi.Motion.Changes d.v w.v := by
  let p := Profile.data w O rfl
  let q := Profile.data d I h₁.symm
  have hp : p.U 0=O.H w.v.h := congrArg O.H w.v.Xstop
  have hq : q.U 0=I.H d.v.h := congrArg I.H d.v.Xstop
  have h := Models.terminal d.v w.v h₀ h₁ h₂
  rw [h₁] at h
  have hz : q.z (te E)=p.z (te E) := congrArg (fun u : Data => u.2.1) h
  have hT : q.T (te E)=p.T (te E) := congrArg (fun u : Data => u.2.2) h
  have hu : ∀ x ∈ p.row, p.S x < f.μ := by rw [Profile.row,hp]; exact f.upper
  have ho : p.Outer := by
    constructor
    · exact fun _ hx => ((hu _ hx).trans f.range.2).le
    · rw [Profile.row,hp]; exact f.increase
    · rw [Profile.row,hp]; exact f.concave
  have hi : q.Inner f.K f.θ := by
    constructor
    · rw [hq]; exact f.placement
    · exact f.decrease
    · rw [hq]; exact f.convex
  have hg := guide q p w.v.duration_pos f.range.1 f.range.2.le hz hu f.lower f.clip
  exact (Profile.pair_test ho hi hg).changes w.v.duration_pos hz hT

end Quarter

end
end FourCycles
