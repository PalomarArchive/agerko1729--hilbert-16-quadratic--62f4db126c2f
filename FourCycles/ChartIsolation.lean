module

public import FourCycles.StraightSection
public import FourCycles.Isolation

@[expose] public section

/-!
# Isolation of a periodic orbit at a simple transverse return

Nearby periodic orbits contained in an open tube must hit the
section. A compact set of intersections preserved by a monotone
return contains a fixed point, so uniqueness of that fixed point
isolates the periodic orbit in the plane.
-/

namespace FourCycles.Retention

open Set Filter
open scoped Topology

noncomputable section

variable {F : Field} {B : Chart} {r d l u : ℝ} {Γ : Orbit}

private lemma crossing {T : ℝ} {z : ℝ → Plane} (hT : 0 < T)
    (hz : ∀ t ∈ Icc 0 T, HasDerivAt z (F.eval (z t)) t)
    (he : z T = B.point r) (hr : r ∈ Ioo l u)
    (hn : wedge (F.eval (B.point r)) B.dir ≠ 0) :
    ∀ᶠ x in 𝓝 (z 0), ∀ Γ' : Orbit, F.PeriodicOrbit Γ' → x ∈ Γ' →
      (Γ' ∩ B.point '' Ioo l u).Nonempty := by
  obtain ⟨ψ,U,hU,δ,hδ,heq,hd⟩ := F.analytic_flow hT.le hz
  have ht : T ∈ Ioo 0 (T+δ) := ⟨hT,lt_add_of_pos_right _ hδ⟩
  obtain ⟨ha,hs⟩ := (hd _ (mem_of_mem_nhds hU)).2 T ⟨by linarith, ht.2⟩
  have hx : ψ (z 0,T) = B.point r := (heq _ ⟨hT.le,le_rfl⟩).trans he
  let f := B.height ∘ ψ
  have hf : ContDiffAt ℝ 1 f (z 0,T) :=
    (B.smooth_height.of_le le_top).contDiffAt.comp _ ha.contDiffAt
  have hv : fderiv ℝ f (z 0,T) (0,1) ≠ 0 := by
    have h := (hf.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt T
      ((hasDerivAt_const T (z 0)).prodMk (hasDerivAt_id T))
    rw [h.unique (B.heightD hs),hx]
    exact hn
  have hi : ((fderiv ℝ f (z 0,T)).comp (ContinuousLinearMap.inr ℝ Plane ℝ)).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hv),?_⟩
    ext
    simp
  let τ := hf.implicitFunction one_ne_zero hi
  have hτ : τ (z 0) = T := hf.implicitFunction_apply_self one_ne_zero hi
  have cτ : ContinuousAt τ (z 0) := (hf.contDiffAt_implicitFunction one_ne_zero hi).continuousAt
  have hc : ContinuousAt (fun x => B.coord (ψ (x,τ x))) (z 0) :=
    B.smooth_coord.continuous.continuousAt.comp (ha.continuousAt.comp_of_eq
      (continuousAt_id.prodMk cτ) (by simp [hτ]))
  have hb : B.coord (ψ (z 0,τ (z 0))) ∈ Ioo l u := by rwa [hτ,hx,B.coord_point]
  filter_upwards [hU,hf.eventually_apply_implicitFunction one_ne_zero hi,
    cτ.preimage_mem_nhds (isOpen_Ioo.mem_nhds (show τ (z 0) ∈ Ioo 0 (T+δ) by rwa [hτ])),
    hc.preimage_mem_nhds (isOpen_Ioo.mem_nhds hb)] with x hxu hfe htime hc Γ' hΓ' hx'
  obtain ⟨v,hv,_,_,rfl⟩ := hΓ'
  obtain ⟨s,hxs⟩ := hx'
  change 0 < τ x ∧ τ x < T + δ at htime
  have has (u : ℝ) (hu : u ∈ Icc 0 (τ x)) : HasDerivAt (fun t => ψ (x,t)) (F.eval (ψ (x,u))) u :=
    ((hd x hxu).2 u ⟨by linarith [hu.1],hu.2.trans_lt htime.2⟩).2
  have hh := Field.segment_unique has (fun t _ => hv.shift s t) (by simp [(hd x hxu).1,hxs])
  have hy : B.height (ψ (x,τ x)) = 0 := by
    change B.height (ψ (x,τ x)) = B.height (ψ (z 0,T)) at hfe
    simpa [hx] using hfe
  exact ⟨ψ (x,τ x),⟨τ x+s,(hh ⟨htime.1.le,le_rfl⟩).symm⟩,_,hc,B.point_coord hy⟩

/-- Any periodic orbit meeting this open neighborhood also meets the short section. -/
theorem crossing_open (hΓ : F.PeriodicOrbit Γ) (hx : B.point r ∈ Γ)
    (hr : r ∈ Ioo l u) (hn : wedge (F.eval (B.point r)) B.dir ≠ 0) :
    ∃ U : Set Plane, IsOpen U ∧ Γ ⊆ U ∧ ∀ Γ' : Orbit, F.PeriodicOrbit Γ' → (Γ' ∩ U).Nonempty →
      (Γ' ∩ B.point '' Ioo l u).Nonempty := by
  let U := {x | ∀ Γ' : Orbit, F.PeriodicOrbit Γ' → x ∈ Γ' →
    (Γ' ∩ B.point '' Ioo l u).Nonempty}
  refine ⟨interior U,isOpen_interior,?_,?_⟩
  · obtain ⟨z,hz,_,⟨T,hT,hp⟩,rfl⟩ := hΓ
    rintro _ ⟨s,rfl⟩
    rw [← hp.image_Ioc hT s] at hx
    obtain ⟨t,ht,hy⟩ := hx
    have he : z (t-s+s) = B.point r := by simpa using hy
    have hc := crossing (sub_pos.mpr ht.1) (fun x _ => hz.shift s x) he hr hn
    rw [mem_interior_iff_mem_nhds]
    simpa only [zero_add] using! hc
  · rintro Γ' hp ⟨x,hx,hU⟩
    exact interior_subset hU Γ' hp hx

private lemma crossing_tube (hΓ : F.PeriodicOrbit Γ) (hx : B.point r ∈ Γ)
    (hr : r ∈ Ioo l u) (hn : wedge (F.eval (B.point r)) B.dir ≠ 0) :
    ∃ U : Set Plane, IsOpen U ∧ Γ ⊆ U ∧ ∀ Γ' : Orbit, F.PeriodicOrbit Γ' → Γ' ⊆ U →
      (Γ' ∩ B.point '' Ioo l u).Nonempty := by
  obtain ⟨U,ho,hsub,hh⟩ := crossing_open hΓ hx hr hn
  refine ⟨U,ho,hsub,?_⟩
  intro Γ' hp hU
  have hv : Γ'.Nonempty := by obtain ⟨z,_,_,_,rfl⟩ := hp; exact range_nonempty z
  obtain ⟨x,hx⟩ := hv
  exact hh Γ' hp ⟨x,hx,hU hx⟩

theorem simple_isolated {P : ℝ → ℝ}
    (hΓ : F.PeriodicOrbit Γ) (hr : r ∈ Ioo (-d) d) (hm : Γ ∩ B.sectionSet d = {B.point r})
    (hn : wedge (F.eval (B.point r)) B.dir ≠ 0) (hp : P r = r)
    (hc : ContDiffAt ℝ 1 P r) (hpos : 0 < deriv P r) (hs : deriv P r ≠ 1)
    (hh : ∀ᶠ x in 𝓝 r, F.FirstHit (B.sectionSet d) (B.point x) (B.point (P x))) :
    Γ ∈ F.cycles := by
  have hd := ((hc.differentiableAt one_ne_zero).hasDerivAt.sub (hasDerivAt_id r))
  have he := hd.eventually_ne (c := 0) (sub_ne_zero.mpr hs)
  rw [eventually_nhdsWithin_iff] at he
  have hi : ∀ᶠ x in 𝓝 r, P x = x → x = r := by
    filter_upwards [he] with x h hx
    by_contra hn
    exact h hn (sub_eq_zero.mpr hx)
  have hd' := (hc.derivWithin (m := 0) (by simp)).continuousAt.eventually_const_lt hpos
  obtain ⟨a,b,hab,h'⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (((hh.and hi).and hd').and (isOpen_Ioo.mem_nhds hr))
  obtain ⟨l,hl,hlr⟩ := exists_between hab.1
  obtain ⟨u,hru,hu⟩ := exists_between hab.2
  have hj (x : ℝ) (hx : x ∈ Icc l u) := h' ⟨hl.trans_le hx.1,hx.2.trans_lt hu⟩
  have hco : ContinuousOn P (Icc l u) :=
    fun x hx => (differentiableAt_of_deriv_ne_zero (hj x hx).1.2.ne').continuousAt.continuousWithinAt
  have hmono := strictMonoOn_of_deriv_pos (convex_Icc l u) hco
    (fun x hx => (hj x (interior_subset hx)).1.2)
  have hs : ∀ᶠ x in 𝓝 r, P x ∈ Ioo l u :=
    hc.continuousAt.eventually_mem (by rw [hp]; exact Ioo_mem_nhds hlr hru)
  obtain ⟨v,w,hvw,hvw'⟩ := mem_nhds_iff_exists_Ioo_subset.mp hs
  let K := B.point '' (Icc l u \ Ioo v w)
  have hK : IsClosed K := ((isCompact_Icc.diff isOpen_Ioo).image B.smooth_point.continuous).isClosed
  have hsep : Γ ⊆ Kᶜ := by
    rintro _ he ⟨y,⟨hy,hy'⟩,rfl⟩
    have hv : B.point y ∈ Γ ∩ B.sectionSet d := ⟨he,y,(hj _ hy).2,rfl⟩
    rw [hm,mem_singleton_iff] at hv
    exact hy' ((B.injective hv).symm ▸ hvw)
  have hpt : B.point r ∈ Γ := (show B.point r ∈ Γ ∩ B.sectionSet d by simp [hm]).1
  obtain ⟨U,ho,hu,hc⟩ := crossing_tube hΓ hpt ⟨hlr,hru⟩ hn
  refine ⟨hΓ,U ∩ Kᶜ,ho.inter hK.isOpen_compl,subset_inter hu hsep,?_⟩
  intro Γ' hΓ' hU
  let C := Icc l u ∩ B.point ⁻¹' Γ'
  have hcl : IsCompact C := isCompact_Icc.inter_right
    ((Rotation.compact_orbit hΓ').isClosed.preimage B.smooth_point.continuous)
  have hne : C.Nonempty := by
    obtain ⟨_,h₁,y,h₂,rfl⟩ := hc Γ' hΓ' (fun _ hv => (hU hv).1)
    exact ⟨y,Ioo_subset_Icc_self h₂,h₁⟩
  have hmaps : MapsTo P C C := by
    rintro y ⟨hy,hv⟩
    have hd : y ∈ Ioo v w := by
      by_contra hh
      exact (hU hv).2 ⟨y,⟨hy,hh⟩,rfl⟩
    exact ⟨Ioo_subset_Icc_self (hvw' hd), (hj y hy).1.1.1.mem_orbit hΓ' hv⟩
  obtain ⟨y,hy,he⟩ := Rotation.compact_fixed hcl hne hmaps (hco.mono inter_subset_left)
    (hmono.monotoneOn.mono inter_subset_left)
  have eq := (hj y hy.1).1.1.2 he
  subst y
  exact hΓ'.eq_of_mem hΓ hy.2 hpt

end
end FourCycles.Retention
