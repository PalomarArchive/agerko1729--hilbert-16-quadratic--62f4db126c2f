module

public import FourCycles.FirstHit
public import FourCycles.PositiveRay
public import Mathlib.Analysis.Analytic.IsolatedZeros

@[expose] public section

/-!
# An isolated return orbit in a trapping annulus

The square of the return map is increasing even if the orientation of the
section is unspecified. Isolation for the square excludes all other nearby
periodic orbits by compactness of their intersections with the section.
-/

namespace FourCycles.Rotation
open Set Filter
open scoped Topology
noncomputable section

/-- Isolation among fixed points of the *square*. This needs analyticity
only in the open interval. -/
theorem isolated_fixed {l h : ℝ} (hlh : l < h) {f : ℝ → ℝ}
    (hf : MapsTo f (Icc l h) (Ioo l h)) (hc : ContinuousOn f (Icc l h))
    (ha : AnalyticOnNhd ℝ f (Ioo l h)) :
    ∃ x ∈ Ioo l h, f x = x ∧ ∀ᶠ y in 𝓝 x, f (f y) = y → y = x := by
  have hlo := (hf (left_mem_Icc.mpr hlh.le)).1
  have hhi := (hf (right_mem_Icc.mpr hlh.le)).2
  have he : (0:ℝ) ∈ Icc (l - f l) (h - f h) := ⟨by linarith,by linarith⟩
  obtain ⟨x,hx,hx'⟩ := intermediate_value_Icc hlh.le (continuousOn_id.sub hc) he
  have hfix : f x = x := (sub_eq_zero.mp hx').symm
  have hxI : x ∈ Ioo l h := hfix ▸ hf hx
  have hmaps : MapsTo f (Icc l h) (Icc l h) := fun _ hx => Ioo_subset_Icc_self (hf hx)
  have han : AnalyticOnNhd ℝ (f ∘ f) (Ioo l h) :=
    fun y hy => (ha _ (hf (Ioo_subset_Icc_self hy))).comp (ha y hy)
  have hne : ¬ EqOn (f ∘ f) id (Ioo l h) := by
    intro hbad
    have hclosed : IsClosed (Icc l h ∩ {x | f (f x) = x}) := by
      exact ((hc.comp hc hmaps).prodMk continuousOn_id).preimage_isClosed_of_isClosed
        isClosed_Icc (isClosed_eq continuous_fst continuous_snd)
    have hsub : Ioo l h ⊆ Icc l h ∩ {x | f (f x) = x} :=
      fun x hx => ⟨Ioo_subset_Icc_self hx,hbad hx⟩
    have hi := closure_minimal hsub hclosed
    rw [closure_Ioo hlh.ne] at hi
    have hh := (hi (left_mem_Icc.mpr hlh.le)).2
    exact (hf (hmaps (left_mem_Icc.mpr hlh.le))).1.ne' hh
  have hevent : ∀ᶠ y in 𝓝[≠] x, f (f y) ≠ y := by
    by_contra hh
    exact hne (han.eqOn_of_preconnected_of_frequently_eq (fun _ _ => analyticAt_id)
      isPreconnected_Ioo hxI hh)
  refine ⟨x,hxI,hfix,?_⟩
  filter_upwards [eventually_nhdsWithin_iff.mp hevent] with y hy he
  by_contra hn
  exact hy hn he

/-- A compact nonempty forward-invariant set for a continuous increasing
self-map contains a fixed point. Iteration from the minimum moves upward. -/
theorem compact_fixed {C : Set ℝ} (hK : IsCompact C) (hne : C.Nonempty)
    {f : ℝ → ℝ} (hm : MapsTo f C C) (hc : ContinuousOn f C) (hf : MonotoneOn f C) :
    ∃ x ∈ C, f x = x := by
  obtain ⟨x,hx,hmin⟩ := hK.exists_isLeast hne
  have hcp : IsCompact (C ∩ {z | z ≤ f z}) := hK.of_isClosed_subset
    ((continuousOn_id.prodMk hc).preimage_isClosed_of_isClosed hK.isClosed
      (isClosed_le continuous_fst continuous_snd)) inter_subset_left
  obtain ⟨y,⟨hy,hlt⟩,hmax⟩ := hcp.exists_isGreatest ⟨x,hx,hmin (hm hx)⟩
  exact ⟨y,hy,le_antisymm (hmax ⟨hm hy,hf hy (hm hy) hlt⟩) hlt⟩

theorem monotone_square {l h : ℝ} (hlh : l ≤ h) {f : ℝ → ℝ}
    (hf : MapsTo f (Icc l h) (Icc l h)) (hc : ContinuousOn f (Icc l h))
    (hi : InjOn f (Icc l h)) : MonotoneOn (f ∘ f) (Icc l h) := by
  rcases ContinuousOn.strictMonoOn_of_injOn_Icc' hlh hc hi with hp|hn
  · exact fun x hx y hy he => hp.monotoneOn (hf hx) (hf hy) (hp.monotoneOn hx hy he)
  · exact fun x hx y hy he => hn.antitoneOn (hf hy) (hf hx) (hn.antitoneOn hx hy he)

/-- Strict forward trapping away from the initial time. -/
def Inward (F : Field) (K : Set Plane) : Prop :=
  ∀ {z : ℝ → Plane} {a b : ℝ}, F.ArcODE z a b → z a ∈ K →
    ∀ t ∈ Ioc a b, z t ∈ interior K

theorem Inward.traps {F : Field} {K : Set Plane} (h : Inward F K) : F.Traps K := by
  intro z a b hz ha t ht
  rcases ht.1.eq_or_lt with rfl|hlt
  · exact ha
  · exact interior_subset (h hz ha t ⟨hlt,ht.2⟩)

theorem Inward.periodic {F : Field} {K : Set Plane} (h : Inward F K)
    {Γ : Orbit} (hp : F.PeriodicOrbit Γ) {x : Plane} (hx : x ∈ K) (hx' : x ∈ Γ) :
    Γ ⊆ interior K := by
  obtain ⟨z,hz,_,⟨T,hT,hper⟩,rfl⟩ := hp
  obtain ⟨a,rfl⟩ := hx'
  rw [← hper.image_Icc hT (a+1)]
  rintro _ ⟨t,ht,rfl⟩
  exact h (b := t) (fun u _ => hz u) hx t ⟨by linarith [ht.1],le_rfl⟩

theorem compact_orbit {F : Field} {Γ : Orbit} (hp : F.PeriodicOrbit Γ) : IsCompact Γ := by
  obtain ⟨z,hz,hm,⟨T,hT,hper⟩,rfl⟩ := hp
  exact Loop.compact ⟨z,hz,hm,T,hT,hper⟩

theorem orbit_fixed {F : Field} {K : Set Plane} (hK : IsCompact K) (ht : Turns F K)
    {l h : ℝ} (hl : 0 < l) (hlh : l < h)
    (hsec : ∀ z ∈ K, z ∈ ray → z.1 ∈ Icc l h)
    {f : ℝ → ℝ} (hf : MapsTo f (Icc l h) (Icc l h))
    (hret : ∀ r ∈ Icc l h, F.FirstHit ray (r,0) (f r,0))
    (hc : ContinuousOn f (Icc l h))
    {Γ : Orbit} (hp : F.PeriodicOrbit Γ) (hsub : Γ ⊆ K) :
    ∃ x ∈ Icc l h, (x,0) ∈ Γ ∧ f (f x) = x := by
  let C := Icc l h ∩ {x : ℝ | (x,0) ∈ Γ}
  have hcp : IsCompact C := isCompact_Icc.inter_right
    ((compact_orbit hp).isClosed.preimage (continuous_id.prodMk continuous_const))
  have hne : C.Nonempty := by
    obtain ⟨z,hz,hr⟩ := ht.periodic_crosses hK hp hsub
    have he : (z.1,0) = z := Prod.ext rfl hr.2.symm
    exact ⟨z.1,hsec z (hsub hz) hr,show (z.1,0) ∈ Γ from he.symm ▸ hz⟩
  have hm : MapsTo f C C := fun x hx =>
    ⟨hf hx.1, (hret x hx.1).mem_orbit hp hx.2⟩
  have hi : InjOn f (Icc l h) := by
    intro x hx y hy he
    have hr := hret x hx
    rw [he] at hr
    exact congrArg Prod.fst (hr.injective (hret y hy)
      ⟨hl.trans_le hx.1,rfl⟩ ⟨hl.trans_le hy.1,rfl⟩)
  have hmon := monotone_square hlh.le hf hc hi
  obtain ⟨x,hx,hfix⟩ := compact_fixed hcp hne (hm.comp hm)
    ((hc.comp hc hf).mono inter_subset_left) (hmon.mono inter_subset_left)
  exact ⟨x,hx.1,hx.2,hfix⟩

/-- Isolation holds in a neighborhood of the entire orbit as required
by the definition of a limit cycle. -/
theorem annulus_cycle {F : Field} {K : Set Plane} (hK : IsCompact K)
    (ht : Turns F K) (hin : Inward F K)
    {l h : ℝ} (hl : 0 < l) (hlh : l < h)
    (hsec : ∀ z ∈ K, z ∈ ray → z.1 ∈ Icc l h)
    (hk : ∀ r ∈ Icc l h, (r,0) ∈ K)
    {f : ℝ → ℝ} (hf : MapsTo f (Icc l h) (Ioo l h))
    (hret : ∀ r ∈ Icc l h, F.FirstHit ray (r,0) (f r,0))
    (hc : ContinuousOn f (Icc l h)) (ha : AnalyticOnNhd ℝ f (Ioo l h)) :
    ∃ Γ ∈ F.cycles, Γ ⊆ interior K := by
  obtain ⟨x,hx,hfix,hiso⟩ := isolated_fixed hlh hf hc ha
  have hx' := Ioo_subset_Icc_self hx
  have ht' := hret x hx'
  rw [hfix] at ht'
  obtain ⟨Γ,hΓ,hr⟩ := ht'.periodic ⟨hl.trans hx.1,rfl⟩
  have hpt : (x,0) ∈ Γ := (show (x,0) ∈ Γ ∩ ray by rw [hr]; exact mem_singleton _).1
  have hsub := hin.periodic hΓ (hk x hx') hpt
  obtain ⟨U,hU,hopen,hxU⟩ := mem_nhds_iff.mp hiso
  let V := interior K ∩ (closedRayᶜ ∪ Prod.fst ⁻¹' U)
  refine ⟨Γ,⟨hΓ,V,isOpen_interior.inter (isClosed_closedRay.isOpen_compl.union
    (hopen.preimage continuous_fst)),?_,?_⟩,hsub⟩
  · intro z hz
    refine ⟨hsub hz,?_⟩
    by_cases he : z ∈ closedRay
    · have hr' := mem_ray he (ht.ne (interior_subset (hsub hz)))
      have heq : z = (x,0) := mem_singleton_iff.mp (hr ▸ show z ∈ Γ ∩ ray from ⟨hz,hr'⟩)
      exact Or.inr (heq.symm ▸ hxU)
    · exact Or.inl he
  · intro Γ' hp hv
    have hmaps : MapsTo f (Icc l h) (Icc l h) := fun _ hy => Ioo_subset_Icc_self (hf hy)
    obtain ⟨y,hy,hyΓ,hfy⟩ := orbit_fixed hK ht hl hlh hsec hmaps hret hc hp
      (fun z hz => interior_subset (hv hz).1)
    have hyU : y ∈ U := ((hv hyΓ).2).resolve_left (by
      intro he
      exact he ⟨(hl.trans_le hy.1).le,rfl⟩)
    have hxy : y = x := hU hyU hfy
    rw [hxy] at hyΓ
    exact hp.eq_of_mem hΓ hyΓ hpt

end
end FourCycles.Rotation
