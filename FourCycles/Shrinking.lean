module

public import FourCycles.SignedReturn
public import FourCycles.SinkBall

@[expose] public section

/-! # Approaching a zero-trace mark forces the whole orbit to shrink -/

namespace FourCycles.Confinement
open Set Filter
open scoped Topology
noncomputable section
variable {F : Field} {a : Plane}

abbrev Seed := (Flow.Data × ℝ) × Plane
def initial (w : Seed) : Flow.Data := (zoomCoeff w.1,w.2)

theorem initial_cont : Continuous initial := (zoom_smooth.continuous.comp continuous_fst).prodMk
  continuous_snd

/-- A scaled trajectory starting near any fixed unit vector meets the
horizontal line within a uniformly bounded time. -/
theorem small_launch_aux (h : ZeroTrace F a) {u : Plane} (hu : u ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w : Seed in 𝓝 (origin F a,u),
      ∀ L : Loop (Flow.field w.1.1.1), (Flow.field w.1.1.1).eval w.1.1.2 = 0 →
        w.1.1.2 + w.1.2 • w.2 ∈ range L.z →
          ∃ r : ℝ, |r| < ε ∧ launch w.1.1.2 r ∈ range L.z := by
  let w₀ := (origin F a,u)
  let T := turnTime F a
  obtain ⟨ψ,U,hU,δ,hδ,heq,hψ⟩ :=
    Flow.analytic_along (Flow.coefficients (zoom F a 0)) h.Tpos.le
      (fun t _ => h.ode u t)
  have he : initial w₀ = (Flow.coefficients (zoom F a 0),spin F a u 0) := by
    simp [w₀,initial,zoomCoeff,origin]
  rw [← he] at hU heq
  let z (w : Seed) (t : ℝ) := ψ (initial w,t)
  have hsub : Icc 0 T ⊆ Ioo (-δ) (T+δ) := fun _ ht =>
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hc (t : ℝ) (ht : t ∈ Icc 0 T) :
      ContinuousAt (fun p : Seed × ℝ => z p.1 p.2) (w₀,t) := by
    exact ((hψ _ (mem_of_mem_nhds hU)).2 t (hsub ht)).1.continuousAt.comp_of_eq
      (((initial_cont.comp continuous_fst).prodMk continuous_snd).continuousAt) rfl
  have he' (t : ℝ) (ht : t ∈ Icc 0 T) : ContinuousAt (fun w => (z w t).2) w₀ :=
    (hc t ht).snd.comp_of_eq (continuousAt_id.prodMk continuousAt_const) rfl
  have hsm : ∀ᶠ w in 𝓝 w₀, ∀ t ∈ Icc 0 T, |w.1.2 * (z w t).1| < ε := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    exact (continuousAt_fst.fst.snd.mul (hc t ht).fst).abs.eventually_lt continuousAt_const
      (by simpa [w₀,origin] using hε)
  obtain ⟨t,ht,s,hs,ht',hs'⟩ := h.bipolar hu
  rw [← heq t ht] at ht'
  rw [← heq s hs] at hs'
  filter_upwards [hsm,initial_cont.continuousAt.eventually hU,
    (he' t ht).eventually_lt continuousAt_const ht',
    continuousAt_const.eventually_lt (he' s hs) hs'] with w hw hu hv hv' L heq hm
  obtain ⟨h₀,hode⟩ := hψ _ hu
  change z w 0 = w.2 at h₀
  have hd : (zoom (Flow.field w.1.1.1) w.1.1.2 w.1.2).ArcODE (z w) 0 T :=
    fun v hv => (hode v (hsub hv)).2
  have hy : ContinuousOn (fun t => (z w t).2) (Icc 0 T) :=
    fun t ht => (hd t ht).continuousAt.snd.continuousWithinAt
  obtain ⟨v,hv,hy⟩ := isPreconnected_Icc.intermediate_value ht hs hy ⟨hv.le,hv'.le⟩
  have ha : (Flow.field w.1.1.1).ArcODE (fun s => w.1.1.2 + w.1.2 • z w s) 0 T :=
    fun x hx => zoom_ode heq (hd x hx)
  refine ⟨w.1.2 * (z w v).1,hw v hv,?_⟩
  rw [show launch w.1.1.2 (w.1.2 * (z w v).1) = w.1.1.2+w.1.2 • z w v by
    ext <;> simp [hy]]
  exact (L.arc_iff ha hv).mpr (by simpa [h₀])

theorem small_launch (h : ZeroTrace F a) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ᶠ d in 𝓝 (Flow.coefficients F,a),
      ∀ L : Loop (Flow.field d.1), (Flow.field d.1).eval d.2 = 0 →
        (∃ x ∈ range L.z, dist x d.2 < δ) →
          ∃ r : ℝ, |r| < ε ∧ launch d.2 r ∈ range L.z := by
  have he : ∀ᶠ w in 𝓝 (origin F a), ∀ u ∈ Metric.sphere (0 : Plane) 1,
      ∀ L : Loop (Flow.field w.1.1), (Flow.field w.1.1).eval w.1.2 = 0 →
        w.1.2 + w.2 • u ∈ range L.z →
          ∃ r : ℝ, |r| < ε ∧ launch w.1.2 r ∈ range L.z := by
    apply (isCompact_sphere 0 1).eventually_forall_of_forall_eventually
    intro u hu
    apply small_launch_aux h _ hε
    rintro rfl
    simp at hu
  obtain ⟨U,hU,V,hV,hh⟩ := mem_nhds_prod_iff.mp he
  obtain ⟨δ,hd,hδ⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨δ,hd,?_⟩
  filter_upwards [hU] with d hdu L heq hn
  obtain ⟨_,⟨t,rfl⟩,ht⟩ := hn
  have hn : L.z t - d.2 ≠ 0 := sub_ne_zero.mpr fun he =>
    L.regular t ((congrArg (Flow.field d.1).eval he).trans heq)
  obtain ⟨u,hu,he⟩ := normalized_vector _ hn
  have hrv : ‖L.z t - d.2‖ ∈ V := hδ (by simpa [dist_eq_norm] using ht)
  apply hh (show (d,‖L.z t - d.2‖) ∈ U ×ˢ V from ⟨hdu,hrv⟩) u hu L heq
  change d.2 + ‖L.z t - d.2‖ • u ∈ range L.z
  rw [← he,show d.2 + (L.z t - d.2) = L.z t by abel]
  exact mem_range_self _

theorem prod_radius {X : Type*} [TopologicalSpace X] {x : X} {p : X × ℝ → Prop}
    (hp : ∀ᶠ w in 𝓝 (x,0), p w) : ∃ ε > (0:ℝ), ∀ᶠ y in 𝓝 x, ∀ r : ℝ, |r| < ε → p (y,r) := by
  obtain ⟨U,hU,V,hV,h⟩ := mem_nhds_prod_iff.mp hp
  obtain ⟨ε,he,hh⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨ε,he,?_⟩
  filter_upwards [hU] with y hy r hr
  exact h (show (y,r) ∈ U ×ˢ V from ⟨hy,hh (by simpa using hr)⟩)

/-- If one point of a marked orbit approaches the limiting weak focus,
the whole orbit shrinks. No estimate on the least period is assumed. -/
theorem shrinks (h : ZeroTrace F a) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ᶠ d in 𝓝 (Flow.coefficients F,a),
      (Flow.field d.1).T (1,0) = 0 → (Flow.field d.1).eval d.2 = 0 →
      ∀ Γ, (Flow.field d.1).PeriodicOrbit Γ → Surrounds Γ d.2 →
        (∃ x ∈ Γ, dist x a < δ) → Γ ⊆ Metric.ball d.2 ε := by
  obtain ⟨H⟩ := h.sectionFlow
  obtain ⟨r,hr,hf⟩ := prod_radius (Signed.orbit H h hε)
  obtain ⟨s,hs,hg⟩ := small_launch h hr
  have hm : ∀ᶠ d : Flow.Data in 𝓝 (Flow.coefficients F,a), dist a d.2 < s/2 :=
    (continuousAt_const.dist continuousAt_snd).eventually_lt continuousAt_const
      (by simpa using half_pos hs)
  refine ⟨s/2,half_pos hs,?_⟩
  filter_upwards [hf,hg,hm] with d hd hd' hd'' hor heq Γ hΓ hi hnear
  obtain ⟨z,hz,hmo,⟨T,hT,hper⟩,he⟩ := hΓ
  let L : Loop (Flow.field d.1) := ⟨z,hz,hmo,T,hT,hper⟩
  have hp : (Flow.field d.1).PeriodicOrbit Γ := ⟨z,hz,hmo,⟨T,hT,hper⟩,he⟩
  obtain ⟨x,hx,hy⟩ := hnear
  obtain ⟨u,hu,hu'⟩ := hd' L heq ⟨x,he.symm ▸ hx,by linarith [dist_triangle x a d.2]⟩
  exact (hd u hu Γ hp hor heq hi (he ▸ hu')).2


end
end FourCycles.Confinement
