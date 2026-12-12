module

public import FourCycles.SectionTour
public import FourCycles.MarkPersistence

@[expose] public section

/-!
# Following a finite family of periodic orbits

The marked equilibrium continues by the implicit function theorem.
Near the base coefficients the simple zeros on the chosen sections
inject into the single physical nest of the continued mark.
-/

namespace FourCycles.Retention

open Filter Set
open scoped Topology

noncomputable section

variable {F : Field} {a : Plane}

private def eqn (p : Flow.Coeff × Plane) := (Flow.field p.1).eval p.2

private lemma eqn_smooth : ContDiff ℝ 1 eqn := by
  unfold eqn Field.eval Poly.eval Flow.field
  fun_prop

private lemma eqnD (F : Field) (a v : Plane) :
    fderiv ℝ eqn (Flow.coefficients F,a) (0,v) = jac F a v := by
  have hr := ((hasDerivAt_id (0:ℝ)).smul_const v).const_add a
  have hh := (hasDerivAt_const (0:ℝ) (Flow.coefficients F)).prodMk hr
  have hd := (eqn_smooth.differentiable one_ne_zero (Flow.coefficients F,a)).hasFDerivAt
  have he := hd.comp_hasDerivAt_of_eq 0 hh (by simp)
  have hv := he.unique (field_rate F hr)
  simpa only [id_eq,one_smul,zero_smul,add_zero] using hv

private def jacInv (F : Field) (a : Plane) : Plane →L[ℝ] Plane where
  toFun v := ((F.Y.dy a*v.1 - F.X.dy a*v.2)/F.det a,
              (F.X.dx a*v.2 - F.Y.dx a*v.1)/F.det a)
  map_add' u v := by ext <;> simp <;> ring
  map_smul' c v := by ext <;> simp <;> ring
  cont := by fun_prop

private lemma mark_inv (h : F.det a ≠ 0) :
    ((fderiv ℝ eqn (Flow.coefficients F,a)).comp
      (ContinuousLinearMap.inr ℝ Flow.Coeff Plane)).IsInvertible := by
  apply ContinuousLinearMap.IsInvertible.of_inverse (g := jacInv F a)
  · apply ContinuousLinearMap.ext
    intro v
    change fderiv ℝ eqn (Flow.coefficients F,a) (0,(jacInv F a) v) = v
    rw [eqnD]
    ext <;> simp [jac,jacInv] <;> field_simp <;> unfold Field.det <;> ring
  · apply ContinuousLinearMap.ext
    intro v
    change (jacInv F a) (fderiv ℝ eqn (Flow.coefficients F,a) (0,v)) = v
    rw [eqnD]
    ext <;> simp [jac,jacInv] <;> field_simp <;> unfold Field.det <;> ring

structure Continuation (F : Field) (a : Plane) where
  point : Flow.Coeff → Plane
  start : point (Flow.coefficients F) = a
  continuous : ContinuousAt point (Flow.coefficients F)
  U : Set Plane
  openU : IsOpen U
  memU : a ∈ U
  unique : ∀ᶠ c in 𝓝 (Flow.coefficients F), ∀ b ∈ U, (Flow.field c).eval b = 0 ↔ b = point c

theorem continuation (ha : a ∈ F.good) : Nonempty (Continuation F a) := by
  have he : F.det a ≠ 0 := by nlinarith [ha.2,sq_nonneg (F.trace a)]
  have hi := mark_inv he
  have hh := eqn_smooth.contDiffAt (x := (Flow.coefficients F,a))
  let f := hh.implicitFunction one_ne_zero hi
  obtain ⟨V,hV,W,hW,h⟩ := mem_nhds_prod_iff.mp (hh.eventually_apply_eq_iff_implicitFunction one_ne_zero hi)
  refine ⟨⟨f,hh.implicitFunction_apply_self one_ne_zero hi,
    (hh.contDiffAt_implicitFunction one_ne_zero hi).continuousAt,interior W,isOpen_interior,
    mem_interior_iff_mem_nhds.mpr hW,?_⟩⟩
  filter_upwards [hV] with c hc b hb
  have hk := h (show (c,b) ∈ V ×ˢ W from ⟨hc,interior_subset hb⟩)
  change (Flow.field c).eval b = F.eval a ↔ f c = b at hk
  rw [ha.1] at hk
  exact hk.trans eq_comm

theorem enumerate {S : Set Orbit} {n : ℕ} (hn : (n : ℕ∞) ≤ S.encard) :
    ∃ Γ : Fin n → Orbit, Function.Injective Γ ∧ ∀ i, Γ i ∈ S := by
  classical
  obtain ⟨T,hT,he⟩ := exists_subset_encard_eq hn
  letI := (finite_of_encard_le_coe he.le).fintype
  change ENat.card T = (n : ℕ∞) at he
  rw [ENat.card_eq_coe_fintype_card] at he
  let e := (Fintype.equivFinOfCardEq (by exact_mod_cast he : Fintype.card T = n)).symm
  exact ⟨fun i => (e i).1,Subtype.val_injective.comp e.injective,fun i => hT (e i).2⟩

variable {n : ℕ} {Γ : Fin n → Orbit}

private def tube (Γ : Fin n → Orbit) (i : Fin n) : Set Plane :=
  {z | ∀ j, j ≠ i → Metric.infDist z (Γ i) < Metric.infDist z (Γ j)}

private lemma tube_open (Γ : Fin n → Orbit) (i : Fin n) : IsOpen (tube Γ i) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  apply eventually_all.mpr
  intro j
  by_cases h : j = i
  · exact Eventually.of_forall fun _ hn => (hn h).elim
  have he := (Metric.continuous_infDist_pt (Γ i)).continuousAt.eventually_lt
    (Metric.continuous_infDist_pt (Γ j)).continuousAt (hz j h)
  exact he.mono fun _ ht _ => ht

private lemma in_tube (hi : Function.Injective Γ) (hΓ : ∀ i, F.PeriodicOrbit (Γ i)) (i : Fin n) :
    Γ i ⊆ tube Γ i := by
  intro z hz j hn
  rw [Metric.infDist_zero_of_mem hz]
  have he : (Γ j).Nonempty := by
    obtain ⟨v,_,_,_,he⟩ := hΓ j
    rw [← he]
    exact range_nonempty _
  exact ((Rotation.compact_orbit (hΓ j)).isClosed.notMem_iff_infDist_pos he).mp
    fun hj => hn (hi ((hΓ j).eq_of_mem (hΓ i) hj hz))

private lemma same_index {i j : Fin n} {z : Plane} (h₁ : z ∈ tube Γ i) (h₂ : z ∈ tube Γ j) :
    i = j := by
  by_contra h
  exact (h₁ j (Ne.symm h)).asymm (h₂ i h)

private lemma physical {C : Orbit} (h : Section F C) (e : Continuation F a)
    (hc : C ∈ F.nest a) {U : Set Plane} (ho : IsOpen U) (hu : C ⊆ U) :
    ∀ᶠ p in 𝓝 (Section.origin F), h.disp p = 0 →
      deriv (fun x => h.disp (p.1,x)) p.2 ≠ 0 →
      ∃ C' ∈ (Flow.field p.1).hyperbolicNest (e.point p.1),
        C' ⊆ U ∧ C' ∩ h.B.sectionSet h.d = {h.B.point p.2} := by
  obtain ⟨V,hV,hsub,hm⟩ := mark_persistence hc.1.1 hc.2.2 hc.2.1 e.openU e.memU
  have hl : Tendsto Prod.fst (𝓝 (Section.origin F)) (𝓝 (Flow.coefficients F)) :=
    continuousAt_fst.tendsto
  have hv := h.near_cycle (ho.inter hV) (subset_inter hu hsub) (h.cycle_positive hc.1)
  filter_upwards [hv,hl.eventually hm,hl.eventually e.unique] with p hp hm he hz hd
  obtain ⟨C',hc',hh,hu,hs⟩ := hp hz hd
  obtain ⟨b,hb,hs',_⟩ := periodic_orbit_mark hc'.1
  have hn := hm C' (hu.trans inter_subset_right) b hs' hb.1
  have heq := (he b hn).mp hb.1
  subst b
  exact ⟨C',⟨⟨hc',hb.1,hs'⟩,hh⟩,hu.trans inter_subset_left,hs⟩

def Section.mark {C : Orbit} (s : Section F C) (hc : C ∈ F.cycles) (U : Set ℝ)
    (hu : U ∈ 𝓝 (0:ℝ)) : Mark :=
  ⟨fun x => s.disp (Flow.coefficients F,x),0,U,hu,s.disp_origin,s.isolated hc⟩

/-- Labeled simple roots at a fixed coefficient vector. -/
abbrev Root (s : ∀ i, Section F (Γ i)) (U : Fin n → Set ℝ) (c : Flow.Coeff) :=
  {p : Fin n × ℝ // p.2 ∈ U p.1 ∧ (s p.1).disp (c,p.2) = 0 ∧
     deriv (fun x => (s p.1).disp (c,x)) p.2 ≠ 0}

/-- Zero-to-cycle assignment inside a prescribed open set. -/
theorem assignment_in (hi : Function.Injective Γ) (hg : ∀ i, Γ i ∈ F.nest a)
    (s : ∀ i, Section F (Γ i)) (e : Continuation F a)
    {O : Set Plane} (ho : IsOpen O) (hsub : ∀ i, Γ i ⊆ O) :
    ∃ U : Fin n → Set ℝ, (∀ i, U i ∈ 𝓝 (0:ℝ)) ∧
      ∀ᶠ c in 𝓝 (Flow.coefficients F),
        Nonempty (Root s U c ↪ (Flow.field c).cyclesIn (e.point c) O) := by
  classical
  have each (i : Fin n) :
      ∃ W ∈ 𝓝 (0:ℝ), ∀ᶠ c in 𝓝 (Flow.coefficients F), ∀ x ∈ W, (s i).disp (c,x) = 0 →
        deriv (fun y => (s i).disp (c,y)) x ≠ 0 →
        ∃ C ∈ (Flow.field c).hyperbolicNest (e.point c), C ⊆ tube Γ i ∩ O ∧
          C ∩ (s i).B.sectionSet (s i).d = {(s i).B.point x} := by
    have hv := physical (s i) e (hg i) ((tube_open Γ i).inter ho)
      (subset_inter (in_tube hi (fun j => (hg j).1.1) i) (hsub i))
    obtain ⟨V,hV,W,hW,hh⟩ := mem_nhds_prod_iff.mp hv
    refine ⟨W,hW,?_⟩
    filter_upwards [hV] with c hc x hx
    exact hh (show (c,x) ∈ V ×ˢ W from ⟨hc,hx⟩)
  choose U hu hW using each
  refine ⟨U,hu,?_⟩
  filter_upwards [eventually_all.mpr hW] with c ht
  let A := Root s U c
  let N := (Flow.field c).cyclesIn (e.point c) O
  have hw (p : A) : ∃ C : N, (C.1 ⊆ tube Γ p.1.1) ∧
      C.1 ∩ (s p.1.1).B.sectionSet (s p.1.1).d = {(s p.1.1).B.point p.1.2} := by
    obtain ⟨C,hC,hh⟩ := ht p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2
    exact ⟨⟨C,hC,hh.1.trans inter_subset_right⟩,hh.1.trans inter_subset_left,hh.2⟩
  choose f hf hg' using hw
  refine ⟨⟨f,?_⟩⟩
  intro p q he
  have hz : (s p.1.1).B.point p.1.2 ∈ (f p).1 :=
    (show (s p.1.1).B.point p.1.2 ∈ (f p).1 ∩ (s p.1.1).B.sectionSet (s p.1.1).d
      by rw [hg' p]; exact mem_singleton _).1
  have hj := same_index (hf p hz) (hf q (he ▸ hz))
  have hm := hg' p
  rw [he,hj,hg' q,singleton_eq_singleton_iff] at hm
  exact Subtype.ext (Prod.ext hj ((s q.1.1).B.injective hm.symm))

/-- Section neighborhoods can be chosen independently of the coefficient
direction. The resulting assignments are injective even across sections. -/
theorem assignment (hi : Function.Injective Γ) (hg : ∀ i, Γ i ∈ F.nest a)
    (s : ∀ i, Section F (Γ i)) (e : Continuation F a) :
    ∃ (U : Fin n → Set ℝ) (hu : ∀ i, U i ∈ 𝓝 (0:ℝ)),
      ∀ (X : ℝ → Field), X 0 = F → ContinuousAt (fun t => Flow.coefficients (X t)) 0 →
        ∀ᶠ t in 𝓝 (0:ℝ), Nonempty ({p : Fin n × ℝ //
          Simple ((s p.1).mark (hg p.1).1 (U p.1) (hu p.1)) ((s p.1).family X) t p.2} ↪
            (X t).hyperbolicNest (e.point (Flow.coefficients (X t)))) := by
  obtain ⟨U,hu,hA⟩ := assignment_in hi hg s e isOpen_univ (fun _ => subset_univ _)
  refine ⟨U,hu,?_⟩
  intro X hX hc
  have ht : Tendsto (fun t => Flow.coefficients (X t)) (𝓝 (0:ℝ)) (𝓝 (Flow.coefficients F)) := by
    simpa only [hX] using hc.tendsto
  filter_upwards [ht.eventually hA] with t hA
  have hs : (X t).cyclesIn (e.point (Flow.coefficients (X t))) univ ⊆
      (X t).hyperbolicNest (e.point (Flow.coefficients (X t))) := fun _ hc => hc.1
  exact ⟨hA.some.trans (Function.Embedding.subtypeMap (Function.Embedding.refl _) hs)⟩

theorem mark_good {C : Orbit} (hc : C ∈ F.nest a) : a ∈ F.good := by
  obtain ⟨b,hb,_,hu⟩ := periodic_orbit_mark hc.1.1
  exact (hu a hc.2.1 hc.2.2).symm ▸ hb

theorem smooth_data (hn : 0 < n) (hi : Function.Injective Γ) (hg : ∀ i, Γ i ∈ F.nest a)
    {K : Set Plane} (hK : ∀ i, Γ i ⊆ K) : SmoothData F a K n := by
  classical
  let s := fun i => (section_exists (hg i).1.1).some
  obtain ⟨e⟩ := continuation (mark_good (hg ⟨0,hn⟩))
  obtain ⟨U,hu,hU⟩ := assignment hi hg s e
  let M := fun i => (s i).mark (hg i).1 (U i) (hu i)
  refine ⟨M,1,one_ne_zero,?_⟩
  intro A
  let X := perturb F A
  have hx : X 0 = F := perturb_zero F A
  have hc := perturb_smooth F A
  refine ⟨fun i => (s i).family X, fun t => e.point (Flow.coefficients (X t)), ?_, ?_, ?_, ?_⟩
  · simp only [hx,e.start]
  · exact e.continuous.comp_of_eq hc.continuous.continuousAt (congrArg Flow.coefficients hx)
  · intro i
    refine ⟨(s i).analytic_family hx hc, ?_, ?_⟩
    · exact Eventually.of_forall fun y => by
        change (s i).disp (Flow.coefficients (X 0),y) = _
        rw [hx]
        rfl
    · intro _
      obtain ⟨q,hq⟩ := (s i).smooth_tour (hg i).1 (hK i) A
      exact ⟨q,by rwa [one_mul]⟩
  exact (hU X hx hc.continuous.continuousAt).filter_mono nhdsWithin_le_nhds

theorem one_data (hn : 0 < n) (hc : (n : ℕ∞) ≤ (F.nest a).encard) :
    SmoothData F a univ n := by
  obtain ⟨Γ,hi,hg⟩ := enumerate hc
  exact smooth_data hn hi hg fun _ => subset_univ _

theorem pair_data {m : ℕ} {b : Plane} (hab : a ≠ b) (hn : 0 < n) (hm : 0 < m)
    (ha : (n : ℕ∞) ≤ (F.nest a).encard) (hb : (m : ℕ∞) ≤ (F.nest b).encard) :
    ∃ K H, Convex ℝ K ∧ Convex ℝ H ∧ IsCompact K ∧ IsCompact H ∧ Disjoint K H ∧
      SmoothData F a K n ∧ SmoothData F b H m := by
  obtain ⟨Γ,hi,hg⟩ := enumerate ha
  obtain ⟨Λ,hj,hl⟩ := enumerate hb
  obtain ⟨K,H,ck,ch,hk,hh,hd,he,hf⟩ := separated_families hab hn hm Γ Λ hg hl
  exact ⟨K,H,ck,ch,hk,hh,hd,smooth_data hn hi hg he,smooth_data hm hj hl hf⟩

/-- Lemma 2.3 for one occupied nest, along an affine line of fields
with the quadratic part fixed by `quad_fixed`. -/
theorem one_nest_physical (hn : 0 < n) (hc : (n : ℕ∞) ≤ (F.nest a).encard) :
    ∃ (u : Affine) (z : ℝ → Plane), z 0 = a ∧ ContinuousAt z 0 ∧
      ∀ᶠ e in 𝓝[>] (0 : ℝ), (n : ℕ∞) ≤ ((perturb F u e).hyperbolicNest (z e)).encard :=
  retain_one (one_data hn hc).data

/-- Lemma 2.3 for two occupied nests and any positive finite lower counts. -/
theorem two_nests_physical {m : ℕ} {b : Plane} (hab : a ≠ b) (hn : 0 < n) (hm : 0 < m)
    (ha : (n : ℕ∞) ≤ (F.nest a).encard) (hb : (m : ℕ∞) ≤ (F.nest b).encard) :
    ∃ (u : Affine) (z w : ℝ → Plane), z 0 = a ∧ w 0 = b ∧
      ContinuousAt z 0 ∧ ContinuousAt w 0 ∧
      ∀ᶠ e in 𝓝[>] (0 : ℝ), z e ≠ w e ∧
        (n : ℕ∞) ≤ ((perturb F u e).hyperbolicNest (z e)).encard ∧
        (m : ℕ∞) ≤ ((perturb F u e).hyperbolicNest (w e)).encard := by
  obtain ⟨K,H,ck,ch,hk,hh,hd,ha,hb⟩ := pair_data hab hn hm ha hb
  exact retain_two hab ha.data hb.data ck ch hk hh hd

end
end FourCycles.Retention
