module

public import FourCycles.WeakFocus
public import FourCycles.NonrepellingLimit

@[expose] public section

/-! # Compactness of the fourth ordered upper orbit (Lemma 5.11)

Only the fourth member must have multiplier at most one.
The other three need only be distinct periodic orbits with smaller
positive horizontal launches at the same marked equilibrium.
-/

namespace FourCycles.Confinement
open Set Filter
open scoped Topology
noncomputable section

structure OrderedFour (p : Params) where
  b : Plane
  pos : b.2 ∈ Ioc 0 p.A
  eqn : p.field.eval b = 0
  Γ : Fin 4 → Orbit
  per : ∀ i, p.field.PeriodicOrbit (Γ i)
  inside : ∀ i, Surrounds (Γ i) b
  x : Fin 4 → ℝ
  xp : ∀ i, 0 < x i
  ordered : StrictMono x
  mem : ∀ i, launch b (x i) ∈ Γ i
  upper : Γ 3 ⊆ upperHalfPlane
  weak : Nonrepelling p.field (Γ 3)

theorem horiz (p : Params) : p.field.T (1,0) = 0 := by simp [p.field_T]

theorem OrderedFour.injective {p : Params} (q : OrderedFour p) : Function.Injective q.Γ := by
  intro i j he
  obtain ⟨z,hz,hm,⟨T,hT,hper⟩,heq⟩ := q.per i
  let L : Loop p.field := ⟨z,hz,hm,T,hT,hper⟩
  exact q.ordered.injective (signed_unique L (horiz p) q.eqn
    (heq.symm ▸ q.inside i) (mul_pos (q.xp i) (q.xp j))
    (heq.symm ▸ q.mem i) ((heq.trans he).symm ▸ q.mem j))

theorem weak_at_limit {p : Params} (hp : Bounds p) {b : Plane}
    (hy : b.2 ∈ Ioc 0 p.A) (he : p.field.eval b = 0) (hd : 0 < p.field.det b)
    (hz : p.α = 0) : b = Focus.mark p ∧ Focus.Weak p := by
  have hpos : 0 < p.A := hy.1.trans_le hy.2
  obtain ⟨_,hb,hR⟩ := equilibrium_form p hp hy.1.le he
  have hRA : p.R p.A = 0 := by
    unfold Params.α at hz
    exact neg_eq_zero.mp ((div_eq_zero_iff.mp hz).resolve_right (by linarith))
  have hy' := (decreasing p hp).injOn hy ⟨hpos,le_rfl⟩ (hR.trans hRA.symm)
  have heq : b = Focus.mark p := by
    rw [hb,hy',Params.xNull_eq,Focus.mark]
    congr 1
    field_simp
  rw [heq] at hd
  exact ⟨heq,by linarith [hp.1.1],by linarith [hp.1.2.1],hpos,hz,
    (mul_pos (by linarith) hp.1.2.2.2).trans_le hp.2.2.2,hd⟩

theorem fourth_hole {p : Params} (hp : Bounds p) {b : Plane}
    (hy : b.2 ∈ Ioc 0 p.A) (he : p.field.eval b = 0) (hd : 0 < p.field.det b)
    (ht : p.field.trace b ≤ 0) (ht' : p.field.trace b = 0 → p.α = 0) :
    ∃ ε > (0:ℝ), ∀ᶠ w in 𝓝 (p.affine,b), ∀ U : OrderedFour (slice p w.1),
      U.b = w.2 → ∀ z ∈ U.Γ 3, ε ≤ dist z b := by
  let f (w : AffineCoeffs × Plane) := (Flow.coefficients (slice p w.1).field,w.2)
  have hf : Tendsto f (𝓝 (p.affine,b)) (𝓝 (Flow.coefficients p.field,b)) :=
    (((slice_cont p).comp continuous_fst).prodMk continuous_snd).continuousAt
  rcases ht.lt_or_eq with h|h
  · obtain ⟨ε,hε,hh⟩ := sink_hole hd h
    refine ⟨ε,hε,?_⟩
    filter_upwards [hf.eventually hh] with w hw U hu
    exact hw (hu ▸ U.eqn) _ (U.per 3)
  · obtain ⟨rfl,hw⟩ := weak_at_limit hp hy he hd (ht' h)
    obtain ⟨n,hn,_,P,_⟩ := hw.rows (p.k_gt hp.1.2.1).ne'
    obtain ⟨ε,hε,hh⟩ := P.fourth hw.zt hn
    refine ⟨ε,hε,?_⟩
    filter_upwards [hf.eventually hh] with w hw U hu
    simp only [f,Flow.field_coefficients,← hu] at hw
    exact hw (horiz _) U.eqn _ _ U.injective U.per U.inside
      (fun i => ⟨U.xp i,U.ordered.monotone (Fin.le_last i)⟩) U.mem

structure FourthLimit (p : Params) (v : ℕ → AffineCoeffs)
    (Q : ∀ n, OrderedFour (slice p (v n))) where
  b : Plane
  pos : b.2 ∈ Ioc 0 p.A
  good : b ∈ p.field.good
  trace : p.field.trace b ≤ 0
  zero : p.field.trace b = 0 ↔ p.α = 0
  marks : Tendsto (fun n => (Q n).b) atTop (𝓝 b)
  U : Loop p.field
  upper : range U.z ⊆ upperHalfPlane
  inside : Surrounds (range U.z) b
  weak : Nonrepelling p.field (range U.z)
  φ : ℕ → ℕ
  mono : StrictMono φ
  L : ∀ n, Loop (slice p (v (φ n))).field
  images : ∀ n, range (L n).z = (Q (φ n)).Γ 3
  periods : Tendsto (fun n => (L n).T) atTop (𝓝 U.T)
  laps : TendstoUniformly (fun n => lap (L n)) (lap U) atTop

theorem fourth_limit {p : Params} (hp : Bounds p) {v : ℕ → AffineCoeffs}
    (hv : Tendsto v atTop (𝓝 p.affine)) (Q : ∀ n, OrderedFour (slice p (v n))) :
    Nonempty (FourthLimit p v Q) := by
  obtain ⟨b,hy,hA,he,hd,ht,ht',_,_⟩ := limiting_mark p hp
  obtain ⟨ε,hε,hh⟩ := fourth_hole hp ⟨hy,hA⟩ he hd ht ht'.mp
  obtain ⟨_,hmark,hR⟩ := equilibrium_form p hp hy.le he
  have hz : Tendsto (fun n => (Q n).b) atTop (𝓝 b) := by
    rw [hmark]
    exact mark_converges p hp hv (fun n => (Q n).eqn) (fun n => (Q n).pos) ⟨hy,hA⟩ hR
  have htail : ∀ᶠ n in atTop, Surrounds ((Q n).Γ 3) b ∧ ∀ z ∈ (Q n).Γ 3, ε ≤ dist z b := by
    filter_upwards [(hv.prodMk_nhds hz).eventually hh,hz.eventually (Metric.ball_mem_nhds b hε)]
      with n hn hdist
    have hb := hn (Q n) rfl
    exact ⟨(shared_disk ((Q n).inside 3) hdist hb).1,hb⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp htail
  let τ (n : ℕ) := n+N
  have hτ : StrictMono τ := fun i j h => Nat.add_lt_add_right h N
  have hnow (n : ℕ) := hN (τ n) (Nat.le_add_left N n)
  obtain ⟨U,φ,L,hφ,himg,hT,hlim,hupper,hsur,hn⟩ :=
    nonrepelling_limit hp hy hA he (hv.comp hτ.tendsto_atTop) (fun n => (Q (τ n)).Γ 3)
      (fun n => (Q (τ n)).upper) (fun n => (Q (τ n)).weak) hε
      (fun n => (hnow n).1) (fun n => (hnow n).2)
  exact ⟨b,⟨hy,hA⟩,enclosed_good hsur he,ht,ht',hz,U,hupper,hsur,hn,
    τ ∘ φ,hτ.comp hφ,fun n => L (φ n),fun n => himg (φ n),hT,hlim⟩


end
end FourCycles.Confinement
