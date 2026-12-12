module

public import FourCycles.AnalyticRay
public import FourCycles.Projection
public import FourCycles.SmoothTour

@[expose] public section

/-!
# Straight return section through a periodic orbit

Choose the axis of the section by a positive quarter-turn of the initial
velocity. This gives the same orientation for all the variational tours.
An initial closed segment is shortened to its first return before taking
the section sufficiently short to exclude all other intersections.
-/

namespace FourCycles.Retention

open Filter Set
open scoped Topology

noncomputable section

structure Chart where
  pt : Plane
  vel : Plane
  moving : vel ≠ 0

namespace Chart

variable (B : Chart)

def dir : Plane := (-B.vel.2,B.vel.1)
def point (x : ℝ) := B.pt + x • B.dir
def normSq := B.vel.1 ^ 2 + B.vel.2 ^ 2
def height (z : Plane) := wedge (z - B.pt) B.dir
def coord (z : Plane) := wedge B.vel (z - B.pt) / B.normSq
def sectionSet (d : ℝ) := B.point '' Ioo (-d) d

theorem norm_pos : 0 < B.normSq := by
  have h := B.moving
  unfold normSq
  by_cases hv : B.vel.1 = 0
  · have he : B.vel.2 ≠ 0 := fun hy => h (Prod.ext hv hy)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero he)
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hv) (sq_nonneg _)

theorem normal : wedge B.vel B.dir = B.normSq := by
  unfold wedge dir normSq
  ring

@[simp] theorem point_zero : B.point 0 = B.pt := by simp [point]
@[simp] theorem coord_pt : B.coord B.pt = 0 := by simp [coord,wedge]
@[simp] theorem height_pt : B.height B.pt = 0 := by simp [height,wedge]
@[simp] theorem height_point (x : ℝ) : B.height (B.point x) = 0 := by
  simp [height,point,wedge]
  ring

@[simp] theorem coord_point (x : ℝ) : B.coord (B.point x) = x := by
  rw [coord,div_eq_iff B.norm_pos.ne']
  simp [point,dir,normSq,wedge]
  ring

theorem point_coord {z : Plane} (h : B.height z = 0) : B.point (B.coord z) = z := by
  have hp := B.norm_pos.ne'
  simp only [height,dir,wedge,Prod.fst_sub,Prod.snd_sub] at h
  apply Prod.ext <;> simp [point,coord,wedge,dir] <;> field_simp <;> unfold normSq
  · linear_combination -B.vel.1 * h
  · linear_combination -B.vel.2 * h

theorem injective : Function.Injective B.point := Function.LeftInverse.injective B.coord_point

theorem pointD (x : ℝ) : HasDerivAt B.point B.dir x := by
  simpa only [one_smul,id_eq] using! ((hasDerivAt_id x).smul_const B.dir).const_add B.pt

theorem smooth_point : ContDiff ℝ ⊤ B.point := by unfold point; fun_prop
theorem smooth_coord : ContDiff ℝ ⊤ B.coord := by
  unfold coord wedge
  fun_prop
theorem smooth_height : ContDiff ℝ ⊤ B.height := by unfold height wedge; fun_prop

theorem heightD {f : ℝ → Plane} {v : Plane} {t : ℝ} (hf : HasDerivAt f v t) :
    HasDerivAt (B.height ∘ f) (wedge v B.dir) t := by
  have dx := (hasFDerivAt_fst (𝕜 := ℝ) (p := f t)).comp_hasDerivAt t hf
  have dy := (hasFDerivAt_snd (𝕜 := ℝ) (p := f t)).comp_hasDerivAt t hf
  exact (((dx.sub_const B.pt.1).mul_const B.dir.2).sub
    ((dy.sub_const B.pt.2).mul_const B.dir.1))

private lemma only_hit {z : ℝ → Plane} {t : ℝ} (h : HasDerivAt z B.vel t) :
    ∀ᶠ s in 𝓝 t, ∀ x, z s = B.point x → s = t := by
  have he := (B.heightD h).eventually_ne (c := 0) (B.normal.trans_ne B.norm_pos.ne')
  rw [eventually_nhdsWithin_iff] at he
  filter_upwards [he] with s hs x hx
  by_contra hn
  exact hs hn (by simp [hx])

theorem short_section {z : ℝ → Plane} {T : ℝ} (h₀ : HasDerivAt z B.vel 0)
    (h₁ : HasDerivAt z B.vel T) (hc : ∀ t ∈ Icc 0 T, ContinuousAt z t)
    (hi : ∀ t ∈ Ioo 0 T, z t ≠ B.pt) :
    ∃ d > 0, ∀ t ∈ Ioo 0 T, z t ∉ closure (B.sectionSet d) := by
  have he : ∀ᶠ x in 𝓝 (0 : ℝ), ∀ t ∈ Icc 0 T, z t = B.point x → t = 0 ∨ t = T := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have hfst : ContinuousAt (Prod.fst : Plane → ℝ) (0,t) := continuousAt_fst
    have hsnd : ContinuousAt (Prod.snd : Plane → ℝ) (0,t) := continuousAt_snd
    rcases ht.1.eq_or_lt with rfl | ht₀
    · filter_upwards [hsnd.eventually (B.only_hit h₀)] with v hv h
      exact Or.inl (hv _ h)
    rcases ht.2.lt_or_eq with ht₁ | rfl
    · have hn : z t - B.point 0 ≠ 0 := sub_ne_zero.mpr (by simpa using hi t ⟨ht₀,ht₁⟩)
      have hg := ((hc t ht).comp_of_eq hsnd rfl).sub
        (B.smooth_point.continuous.continuousAt.comp hfst)
      filter_upwards [hg.eventually_ne hn] with p hp hh
      exact (hp (sub_eq_zero.mpr hh)).elim
    · filter_upwards [hsnd.eventually (B.only_hit h₁)] with v hv h
      exact Or.inr (hv _ h)
  obtain ⟨l,u,hmem,hb⟩ := mem_nhds_iff_exists_Ioo_subset.mp he
  obtain ⟨d,hd,hd'⟩ := exists_between (lt_min (neg_pos.mpr hmem.1) hmem.2)
  refine ⟨d,hd,?_⟩
  have hs : closure (B.sectionSet d) ⊆ B.point '' Icc (-d) d :=
    closure_minimal (image_mono Ioo_subset_Icc_self) (isCompact_Icc.image B.smooth_point.continuous).isClosed
  intro t ht hz
  obtain ⟨x,hx,heq⟩ := hs hz
  have hv := hb (show x ∈ Ioo l u from ⟨by linarith [lt_of_lt_of_le hd' (min_le_left _ _),hx.1],
    hx.2.trans_lt (hd'.trans_le (min_le_right _ _))⟩) t (Ioo_subset_Icc_self ht) heq.symm
  exact hv.elim ht.1.ne' ht.2.ne

end Chart

variable {F : Field}

/-- The first positive return to the initial point of a regular loop. -/
theorem first_period (L : Loop F) :
    ∃ T > 0, Function.Periodic L.z T ∧ ∀ t ∈ Ioo 0 T, L.z t ≠ L.z 0 := by
  have hh := (L.ode 0).eventually_ne (c := L.z 0) (L.regular 0)
  obtain ⟨u,hu,hv⟩ := (nhdsGT_basis 0).eventually_iff.mp (hh.filter_mono (nhdsGT_le_nhdsNE 0))
  have hT : L.z L.T = L.z 0 := by simpa using L.per 0
  have hul : u ≤ L.T := le_of_not_gt fun h => hv ⟨L.pos,h⟩ hT
  let S := Icc u L.T ∩ {t | L.z t = L.z 0}
  have hc : IsCompact S := isCompact_Icc.inter_right (isClosed_eq L.continuous continuous_const)
  obtain ⟨T,⟨⟨h₁,h₂⟩,he⟩,hmin⟩ := hc.exists_isLeast ⟨L.T,⟨hul,le_rfl⟩,hT⟩
  have hp : Function.Periodic L.z T := by
    have hh := (L.ode.shift T).unique L.ode (a := 0) (by simpa using he)
    exact fun t => congrFun hh t
  refine ⟨T,hu.trans_le h₁,hp,?_⟩
  intro t ht he
  rcases lt_or_ge t u with hv'|hu'
  · exact hv ⟨ht.1,hv'⟩ he
  · exact ht.2.not_ge (hmin ⟨⟨hu',ht.2.le.trans h₂⟩,he⟩)

/-- Analytic family of first returns on a fixed straight section. -/
structure Section (F : Field) (Γ : Orbit) where
  B : Chart
  vel : B.vel = F.eval B.pt
  d : ℝ
  width : 0 < d
  T : ℝ
  pos : 0 < T
  z : ℝ → Plane
  start : z 0 = B.pt
  stop : z T = B.pt
  image : z '' Icc 0 T = Γ
  avoid : ∀ t ∈ Ioo 0 T, z t ∉ closure (B.sectionSet d)
  flow : Flow.SectionFlow (Flow.coefficients F) z T (B.sectionSet d)

theorem section_of_arc {Γ : Orbit} {z : ℝ → Plane} {T : ℝ} (hT : 0 < T)
    (hz : ∀ t ∈ Icc 0 T, HasDerivAt z (F.eval (z t)) t)
    (hn : F.eval (z 0) ≠ 0) (hstop : z T = z 0) (him : z '' Icc 0 T = Γ)
    (hi : ∀ t ∈ Ioo 0 T, z t ≠ z 0) :
    ∃ h : Section F Γ, h.z = z ∧ h.T = T := by
  let B : Chart := ⟨z 0,F.eval (z 0),hn⟩
  have h₀ : HasDerivAt z B.vel 0 := hz _ ⟨le_rfl,hT.le⟩
  have h₁ : HasDerivAt z B.vel T := by simpa [B,hstop] using hz _ ⟨hT.le,le_rfl⟩
  obtain ⟨d,hd,hno⟩ := B.short_section h₀ h₁ (fun t ht => (hz t ht).continuousAt) hi
  have hu : z 0 ∈ B.sectionSet d := ⟨0,⟨neg_neg_of_pos hd,hd⟩,B.point_zero⟩
  have hb : ∀ᶠ x in 𝓝 (z T), B.height x = 0 → x ∈ B.sectionSet d := by
    rw [hstop,show z 0 = B.pt from rfl]
    have hh : B.coord B.pt ∈ Ioo (-d) d := by simp [hd]
    filter_upwards [B.smooth_coord.continuous.continuousAt.preimage_mem_nhds
      (isOpen_Ioo.mem_nhds hh)] with x hx he
    exact ⟨B.coord x,hx,B.point_coord he⟩
  have hna : fderiv ℝ B.height (z 0) (F.eval (z 0)) ≠ 0 := by
    have hv := (B.smooth_height.differentiable (by simp) (z 0)).hasFDerivAt.comp_hasDerivAt 0 h₀
    rw [hv.unique (B.heightD h₀),B.normal]
    exact B.norm_pos.ne'
  have hh := B.smooth_height
  obtain ⟨ψ⟩ := Flow.analytic_section (c := Flow.coefficients F) (u := B.height)
    hT hz hno hu (hstop.symm ▸ hu)
    (by rintro _ ⟨x,_,rfl⟩; exact B.height_point x) hb
    hh.contDiffAt.analyticAt hh.contDiffAt.analyticAt hna (by rwa [hstop])
  exact ⟨⟨B,rfl,d,hd,T,hT,z,rfl,hstop,him,hno,ψ⟩,rfl,rfl⟩

theorem section_exists {Γ : Orbit} (hΓ : F.PeriodicOrbit Γ) : Nonempty (Section F Γ) := by
  obtain ⟨z,hz,hm,⟨T,hT,hp⟩,rfl⟩ := hΓ
  let L : Loop F := ⟨z,hz,hm,T,hT,hp⟩
  obtain ⟨S,hs,hper,hno⟩ := first_period L
  obtain ⟨h,_⟩ := section_of_arc (Γ := range z) hs (fun t _ => hz t) (L.regular 0)
    (by simpa using hper 0) (by simpa using hper.image_Icc hs 0) hno
  exact ⟨h⟩

end
end FourCycles.Retention
