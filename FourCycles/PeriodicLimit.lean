module

public import FourCycles.Projection
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.MetricSpace.UniformConvergence

@[expose] public section

/-! # Compactness of fixed-period ODE trajectories -/

namespace FourCycles.Confinement
open Set Filter
open scoped Topology NNReal BoundedContinuousFunction
noncomputable section

theorem periodic_ascoli {f : ℕ → ℝ → Plane} {K : Set Plane}
    (hK : IsCompact K) (hrange : ∀ n t, f n t ∈ K)
    (hper : ∀ n, Function.Periodic (f n) 1) {C : ℝ≥0} (hlip : ∀ n, LipschitzWith C (f n)) :
    ∃ z : ℝ → Plane, ∃ φ : ℕ → ℕ, StrictMono φ ∧ TendstoUniformly (f ∘ φ) z atTop := by
  let I := Icc (0:ℝ) 1
  let F (n : ℕ) : I →ᵇ Plane := BoundedContinuousFunction.mkOfCompact
    ⟨fun t => f n t, (hlip n).continuous.comp continuous_subtype_val⟩
  have hc : IsCompact (closure (range F)) := by
    apply BoundedContinuousFunction.arzela_ascoli K hK (range F)
    · rintro _ x ⟨n,rfl⟩; exact hrange n x
    apply UniformEquicontinuous.equicontinuous
    apply LipschitzWith.uniformEquicontinuous _ C
    rintro ⟨_,n,rfl⟩
    exact fun t u => hlip n t.val u.val
  obtain ⟨g,_,φ,hφ,ht⟩ := hc.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  have hu : TendstoUniformly (fun n (t : I) => f (φ n) t) g atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp ht
  let A (t : ℝ) (n : ℕ) := f n t
  have hA : Function.Periodic A 1 := fun t => funext (fun n => hper n t)
  have H (t : ℝ) : ∃ u : I, ∀ n, f n u = f n t := by
    have hm := mem_range_self (f := A) t
    rw [← hA.image_Icc zero_lt_one 0,zero_add] at hm
    obtain ⟨u,hu,he⟩ := hm
    exact ⟨⟨u,hu⟩,congrFun he⟩
  choose a ha using H
  refine ⟨g ∘ a,φ,hφ,?_⟩
  simpa only [Function.comp_def,ha] using hu.comp a

variable {V : Type*} [MetricSpace V]

/-- Composition with any jointly continuous observable preserves uniform
convergence when coefficients converge and positions remain in a compact set. -/
theorem compose_limit {Z : Type*} [MetricSpace Z]
    {f : ℕ → ℝ → Plane} {z : ℝ → Plane} {K : Set Plane}
    (hK : IsCompact K) (hrange : ∀ n t, f n t ∈ K)
    (ht : TendstoUniformly f z atTop) {v : ℕ → V} {p : V} (hv : Tendsto v atTop (𝓝 p))
    {G : V × Plane → Z} (hG : Continuous G) :
    TendstoUniformly (fun n t => G (v n, f n t)) (fun t => G (p,z t)) atTop := by
  have hk := hv.isCompact_insert_range.prod hK
  have hconst : TendstoUniformly (fun n (_ : ℝ) => v n) (fun _ => p) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hv ε hε] with n hn t
    simpa [dist_comm] using hn
  have hh : TendstoUniformly (fun n t => (v n,f n t)) (fun t => (p,z t)) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp hconst ε hε,
      Metric.tendstoUniformly_iff.mp ht ε hε] with n hn hm t
    exact max_lt (hn t) (hm t)
  have hz (t : ℝ) : z t ∈ K :=
    hK.isClosed.mem_of_tendsto (ht.tendsto_at t) (Eventually.of_forall fun n => hrange n t)
  refine UniformContinuousOn.comp_tendstoUniformly_eventually ?_ ?_
    (hk.uniformContinuousOn_of_continuous hG.continuousOn) hh
  · exact Eventually.of_forall fun n t => ⟨mem_insert_of_mem _ (mem_range_self n),hrange n t⟩
  · exact fun t => ⟨mem_insert _ _,hz t⟩

theorem compact_ode {f : ℕ → ℝ → Plane} {K : Set Plane}
    (hK : IsCompact K) (hrange : ∀ n t, f n t ∈ K)
    (hper : ∀ n, Function.Periodic (f n) 1)
    {v : ℕ → V} {p : V} (hv : Tendsto v atTop (𝓝 p))
    {G : V × Plane → Plane} (hG : Continuous G)
    (hd : ∀ n t, HasDerivAt (f n) (G (v n,f n t)) t) :
    ∃ z : ℝ → Plane, ∃ φ : ℕ → ℕ, StrictMono φ ∧ TendstoUniformly (f ∘ φ) z atTop ∧
      Function.Periodic z 1 ∧ ∀ t, HasDerivAt z (G (p,z t)) t := by
  obtain ⟨B,hB⟩ := ((hv.isCompact_insert_range.prod hK).image hG.nnnorm).bddAbove
  have hlip (n : ℕ) : LipschitzWith B (f n) := by
    apply lipschitzWith_of_nnnorm_deriv_le (fun t => (hd n t).differentiableAt)
    intro t
    rw [(hd n t).deriv]
    exact hB ⟨(v n,f n t),⟨mem_insert_of_mem _ (mem_range_self n),hrange n t⟩,rfl⟩
  obtain ⟨z,φ,hφ,ht⟩ := periodic_ascoli hK hrange hper hlip
  have hv' := hv.comp hφ.tendsto_atTop
  have hder := compose_limit hK (fun n t => hrange (φ n) t) ht hv' hG
  refine ⟨z,φ,hφ,ht,?_,?_⟩
  · intro t
    exact tendsto_nhds_unique (ht.tendsto_at (t+1)) ((ht.tendsto_at t).congr' (
      Eventually.of_forall (fun n => (hper (φ n) t).symm)))
  · exact hasDerivAt_of_tendstoUniformly hder (Eventually.of_forall (fun n t => hd (φ n) t))
      (fun t => ht.tendsto_at t)

end
end FourCycles.Confinement
