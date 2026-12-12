module

public import FourCycles.LyapOrder

@[expose] public section

/-! # Counting periodic orbits near a weak focus by both signed launches -/

namespace FourCycles.Confinement
open Set Filter
open scoped Topology
noncomputable section
variable {F : Field} {a : Plane}

theorem launches {Γ : Orbit} (hp : F.PeriodicOrbit Γ) (h : Surrounds Γ a) :
    ∃ x : Bool → ℝ, x false < 0 ∧ 0 < x true ∧ ∀ i, launch a (x i) ∈ Γ := by
  obtain ⟨z,hz,hm,⟨T,hT,hper⟩,rfl⟩ := hp
  let L : Loop F := ⟨z,hz,hm,T,hT,hper⟩
  obtain ⟨r,hr,hr'⟩ := NestAnnulus.ray_hit L h 1 (by norm_num)
  obtain ⟨l,hl,hl'⟩ := NestAnnulus.ray_hit L h (-1) (by norm_num)
  refine ⟨fun i => if i then r else -l,neg_neg_of_pos hl,hr,?_⟩
  rintro (_|_)
  · simpa using hl'
  · simpa using hr'

theorem launch_dist (a : Plane) (r : ℝ) : dist (launch a r) a = |r| := by
  simp [dist_eq_norm,launch,Prod.norm_def]

/-- The bound counts actual periodic images. Each counted orbit need only
meet the small ball at one point. -/
theorem LyapOrder.count {n : ℕ} (P : LyapOrder F a n) (h : ZeroTrace F a) :
    ∃ ε > (0 : ℝ), ∀ᶠ d in 𝓝 (Flow.coefficients F,a),
      (Flow.field d.1).T (1,0) = 0 → (Flow.field d.1).eval d.2 = 0 →
      ∀ k : ℕ, ∀ Γ : Fin k → Orbit, Function.Injective Γ →
        (∀ i, (Flow.field d.1).PeriodicOrbit (Γ i)) →
        (∀ i, Surrounds (Γ i) d.2) →
        (∀ i, ∃ x ∈ Γ i, dist x a < ε) → 2*k ≤ n := by
  classical
  obtain ⟨H⟩ := h.sectionFlow
  obtain ⟨u,hu,hord⟩ := uniform_count (Signed.gap_analytic H) (P.order h H)
  obtain ⟨v,hv,hret⟩ := prod_radius (Signed.orbit H h zero_lt_one)
  obtain ⟨ε,he,hsmall⟩ := shrinks h (lt_min hu hv)
  refine ⟨ε,he,?_⟩
  filter_upwards [hord,hret,hsmall] with d hd hr hs ht heq k Γ hi hg hm hn
  choose x hneg hpos hx using fun i => launches (hg i) (hm i)
  let f (p : Fin k × Bool) := x p.1 p.2
  have hinj : Function.Injective f := by
    rintro ⟨i,b⟩ ⟨j,c⟩ he
    change x i b = x j c at he
    have eq : i = j := hi ((hg i).eq_of_mem (hg j) (hx i b) (he.symm ▸ hx j c))
    subst j
    cases b <;> cases c <;> first | rfl | linarith [hneg i,hpos i]
  let s := Finset.univ.image f
  have hcard : s.card = 2*k := by
    rw [show s.card = (Finset.univ : Finset (Fin k × Bool)).card from
      Finset.card_image_of_injective _ hinj]
    simp [mul_comm]
  rw [← hcard]
  apply hd
  intro r hm'
  obtain ⟨⟨i,b⟩,_,rfl⟩ := Finset.mem_image.mp hm'
  have he := hs ht heq (Γ i) (hg i) (hm i) (hn i) (hx i b)
  rw [Metric.mem_ball,launch_dist,lt_min_iff] at he
  exact ⟨he.1,(hr _ he.2 (Γ i) (hg i) ht heq (hm i) (hx i b)).1⟩

/-- A fourth ordered orbit cannot approach a weak focus of order
at most three. The order here is that of the scaled displacement. -/
theorem LyapOrder.fourth {n : ℕ} (P : LyapOrder F a n) (h : ZeroTrace F a) (hn : n < 8) :
    ∃ ε > (0 : ℝ), ∀ᶠ d in 𝓝 (Flow.coefficients F,a),
      (Flow.field d.1).T (1,0) = 0 → (Flow.field d.1).eval d.2 = 0 →
      ∀ (Γ : Fin 4 → Orbit) (r : Fin 4 → ℝ), Function.Injective Γ →
        (∀ i, (Flow.field d.1).PeriodicOrbit (Γ i)) →
        (∀ i, Surrounds (Γ i) d.2) → (∀ i, 0 < r i ∧ r i ≤ r 3) →
        (∀ i, launch d.2 (r i) ∈ Γ i) → ∀ z ∈ Γ 3, ε ≤ dist z a := by
  obtain ⟨u,hu,hc⟩ := P.count h
  obtain ⟨ε,he,hh⟩ := shrinks h (half_pos hu)
  have hm : ∀ᶠ d : Flow.Data in 𝓝 (Flow.coefficients F,a), dist d.2 a < u/2 :=
    (continuousAt_snd.dist continuousAt_const).eventually_lt continuousAt_const
      (by simpa using half_pos hu)
  refine ⟨ε,he,?_⟩
  filter_upwards [hc,hh,hm] with d hc hh hm ht heq Γ r hi hg hs hr hm' z hz
  by_contra! hbad
  have h₃ := hh ht heq (Γ 3) (hg 3) (hs 3) ⟨z,hz,hbad⟩ (hm' 3)
  rw [Metric.mem_ball,launch_dist,abs_of_pos (hr 3).1] at h₃
  apply hn.not_ge
  apply hc ht heq 4 Γ hi hg hs
  intro i
  refine ⟨launch d.2 (r i),hm' i,?_⟩
  have hh := dist_triangle (launch d.2 (r i)) d.2 a
  rw [launch_dist,abs_of_pos (hr i).1] at hh
  linarith [(hr i).2]


end
end FourCycles.Confinement
