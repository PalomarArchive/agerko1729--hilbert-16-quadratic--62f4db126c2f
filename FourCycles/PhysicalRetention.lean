module

public import FourCycles.ContinuedNest
public import FourCycles.HyperbolicSection
public import FourCycles.StrongRetention

@[expose] public section

/-!
# Physical retention and persistence (Lemmas 2.3 and 2.4)

Finite lower counts persist at a hyperbolic family of orbits. The
quadratic coefficients vary in their ordinary Euclidean topology.
The local analytic data and the correspondence with isolated
periodic orbits used here are constructed in the preceding modules.
-/

namespace FourCycles.Retention

open Filter Set
open scoped Topology

noncomputable section

variable {F : Field} {a : Plane} {n : ℕ}

private lemma disp_D {Γ : Orbit} (s : Section F Γ) {c : Flow.Coeff} {x : ℝ}
    (hd : DifferentiableAt ℝ s.disp (c,x)) :
    deriv (fun y => s.disp (c,y)) x = fderiv ℝ s.disp (c,x) (0,1) :=
  (hd.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_const x c).prodMk (hasDerivAt_id x))).deriv

theorem Section.simple_persists {Γ : Orbit} (s : Section F Γ) (hg : F.hyperbolic Γ)
    {U : Set ℝ} (hu : U ∈ 𝓝 (0:ℝ)) :
    ∀ᶠ c in 𝓝 (Flow.coefficients F), ∃ x ∈ U,
      s.disp (c,x) = 0 ∧ deriv (fun y => s.disp (c,y)) x ≠ 0 := by
  let p := Flow.coefficients F
  have ha : ContDiffAt ℝ 1 s.disp (p,0) := s.analytic_disp.contDiffAt
  have hv : fderiv ℝ s.disp (p,0) (0,1) ≠ 0 :=
    (disp_D s (ha.differentiableAt one_ne_zero)).symm.trans_ne (s.disp_simple hg)
  have hi : ((fderiv ℝ s.disp (p,0)).comp (ContinuousLinearMap.inr ℝ Flow.Coeff ℝ)).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hv),?_⟩
    ext
    simp
  let r := ha.implicitFunction one_ne_zero hi
  have h₀ : r p = 0 := ha.implicitFunction_apply_self one_ne_zero hi
  have hc : ContinuousAt r p := (ha.contDiffAt_implicitFunction one_ne_zero hi).continuousAt
  have hm : Tendsto (fun c => (c,r c)) (𝓝 p) (𝓝 (p,0)) := by
    simpa only [h₀,id_eq] using (continuousAt_id.prodMk hc).tendsto
  have hd : ContinuousAt (fun q => fderiv ℝ s.disp q (0,1)) (p,0) :=
    (ha.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  filter_upwards [hc.eventually_mem (h₀.symm ▸ hu),ha.eventually_apply_implicitFunction one_ne_zero hi,
    hm.eventually (ha.eventually (by simp)),hm.eventually (hd.eventually_ne hv)]
    with c hc he hs hv
  exact ⟨r c,hc,he.trans s.disp_origin,(disp_D s (hs.differentiableAt one_ne_zero)).trans_ne hv⟩

/-- Persistence in an arbitrary open region, for all nearby coefficients. -/
theorem persists_in (e : Continuation F a) {O : Set Plane} (ho : IsOpen O)
    (hn : (n : ℕ∞) ≤ (F.cyclesIn a O).encard) :
    ∀ᶠ c in 𝓝 (Flow.coefficients F), (n : ℕ∞) ≤ ((Flow.field c).cyclesIn (e.point c) O).encard := by
  classical
  obtain ⟨Γ,hi,hg⟩ := enumerate hn
  let s := fun i => (section_exists (hg i).1.1.1.1).some
  obtain ⟨U,hu,hv⟩ := assignment_in hi (fun i => (hg i).1.1) s e ho fun i => (hg i).2
  have he (i : Fin n) := (s i).simple_persists (hg i).1.2 (hu i)
  filter_upwards [eventually_all.mpr he,hv] with c hh hmap
  choose r hr hroot hd using hh
  let u : Fin n ↪ Root s U c :=
    ⟨fun i => ⟨(i,r i),hr i,hroot i,hd i⟩,fun i j h => congrArg (fun v => v.1.1) h⟩
  have hv := ENat.card_le_card_of_injective (u.trans hmap.some).injective
  rw [ENat.card_eq_coe_fintype_card (α := Fin n),Fintype.card_fin] at hv
  exact hv

@[simp] theorem cycles_univ (F : Field) (a : Plane) : F.cyclesIn a univ = F.hyperbolicNest a := by
  ext; simp [Field.cyclesIn]

theorem persists (e : Continuation F a) (hn : (n : ℕ∞) ≤ (F.hyperbolicNest a).encard) :
    ∀ᶠ c in 𝓝 (Flow.coefficients F), (n : ℕ∞) ≤ ((Flow.field c).hyperbolicNest (e.point c)).encard := by
  simpa using persists_in (n := n) e isOpen_univ (by simpa using hn)

private lemma hyperbolic_mark (hn : 0 < n) (h : (n : ℕ∞) ≤ (F.hyperbolicNest a).encard) :
    a ∈ F.good := by
  obtain ⟨Γ,_,hg⟩ := enumerate h
  exact mark_good (hg ⟨0,hn⟩).1

theorem counts {X : ℝ → Field} (hX : X 0 = F) (hc : ContinuousAt (fun t => Flow.coefficients (X t)) 0) :
    CountsPersist F X := by
  intro a n hn h
  obtain ⟨e⟩ := continuation (hyperbolic_mark hn h)
  refine ⟨fun t => e.point (Flow.coefficients (X t)),by simp only [hX,e.start],?_,?_⟩
  · exact e.continuous.comp_of_eq hc (congrArg Flow.coefficients hX)
  · have hl : Tendsto (fun t => Flow.coefficients (X t)) (𝓝 0) (𝓝 (Flow.coefficients F)) := by
      simpa only [hX] using hc.tendsto
    exact hl.eventually (persists e h)

theorem affine_persistence : AffinePersistence := by
  intro F a u v n hn hu hv h
  have ha := hyperbolic_mark hn h
  obtain ⟨e⟩ := continuation ha
  have he : affineLine F u v 0 = F := by simp [affineLine,Affine.perturb]
  have hc : Continuous (fun t => Flow.coefficients (affineLine F u v t)) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [Flow.coefficients,affineLine,Affine.perturb] <;> constructor <;> fun_prop
  have hl : Tendsto (fun t => Flow.coefficients (affineLine F u v t)) (𝓝 0) (𝓝 (Flow.coefficients F)) := by
    simpa only [he] using (hc.continuousAt (x := 0)).tendsto
  filter_upwards [hl.eventually (persists e h),hl.eventually e.unique] with t ht he
  have hv := (he a e.memU).mp ((affineLine_fixed F u v t a hu hv).trans ha.1)
  rw [← hv] at ht
  exact ht

theorem square_persistence : SquarePersistence := by
  intro F
  apply counts F.toSquares_zero
  apply continuousAt_pi.mpr
  intro i
  fin_cases i <;> simp [Flow.coefficients,Field.toSquares] <;> fun_prop

theorem quad_persistence : QuadPersistence := by
  intro F U
  apply counts (F.addQuad_zero U)
  apply continuousAt_pi.mpr
  intro i
  fin_cases i <;> simp [Flow.coefficients,Field.addQuad,Poly.addQuad] <;> fun_prop

theorem one_input : OneInput :=
  fun _ _ h => ⟨univ, one_data (n := 4) (by norm_num) h⟩

theorem pair_input : PairInput :=
  fun _ _ _ _ hab hk ha hb => pair_data (n := 2) hab (by norm_num) hk ha hb

/-- Lemma 2.4 retention along the generic line used in the reduction. -/
theorem generic : GenericRetention :=
  genericRetention one_input affine_persistence square_persistence

/-- Lemma 2.3 with strong marks and the quadratic part fixed. -/
theorem pair : PairRetention := pairRetention pair_input affine_persistence

/-- Simultaneous persistence for both perturbations used in Proposition 11.14. -/
theorem persistence : PairPersistence := pairPersistence square_persistence quad_persistence

theorem trace_continuous : Continuous (fun p : Flow.Coeff × Plane => (Flow.field p.1).trace p.2) := by
  dsimp only [Flow.field,Field.trace,Poly.dx,Poly.dy]
  fun_prop

theorem det_continuous : Continuous (fun p : Flow.Coeff × Plane => 4 * (Flow.field p.1).det p.2) := by
  dsimp only [Flow.field,Field.det,Poly.dx,Poly.dy]
  fun_prop

theorem Continuation.sink (e : Continuation F a) (ha : F.attractingFocus a) :
    ∀ᶠ c in 𝓝 (Flow.coefficients F), (Flow.field c).attractingFocus (e.point c) := by
  have hc := e.continuous
  have ht : ContinuousAt (fun c => (Flow.field c).trace (e.point c)) (Flow.coefficients F) := by
    have hv := trace_continuous.continuousAt.comp (continuousAt_id.prodMk hc)
    exact hv
  have hd : ContinuousAt (fun c => 4 * (Flow.field c).det (e.point c)) (Flow.coefficients F) := by
    have hv := det_continuous.continuousAt.comp (continuousAt_id.prodMk hc)
    exact hv
  have hneg := ht.eventually_lt_const (by simpa [e.start] using ha.2)
  have hgood := (ht.pow 2).eventually_lt hd (by simpa [e.start] using ha.1.2)
  have hmem := hc.eventually_mem (e.openU.mem_nhds (e.start.symm ▸ e.memU))
  filter_upwards [hneg,hgood,hmem,e.unique] with c hn hg hm hu
  exact ⟨⟨(hu _ hm).mpr rfl,hg⟩,hn⟩

/-- A `four` field remains `four` when the physical coefficients vary
continuously. The cycles and the marked sink stay in the upper half-plane. -/
theorem normal_four {α : Type*} [TopologicalSpace α] {x : α} {p : α → Params}
    (hp : (p x).four) (hc : ContinuousAt (fun t => Flow.coefficients (p t).field) x) :
    ∀ᶠ t in 𝓝 x, (p t).four := by
  obtain ⟨a,ha,hs,h₄⟩ := hp
  obtain ⟨e⟩ := continuation hs.1
  have ho : IsOpen upperHalfPlane := isOpen_lt continuous_const continuous_snd
  have hh := e.continuous.eventually_mem (ho.mem_nhds (show e.point _ ∈ upperHalfPlane by
    rw [e.start]; exact ha))
  filter_upwards [hc.eventually hh,hc.eventually (e.sink hs),hc.eventually (persists_in (n := 4) e ho h₄)]
    with t ht hs hnum
  exact ⟨_,ht,hs,hnum⟩

theorem normal_persistence : Persistence := by
  constructor
  · intro p _ hp
    apply normal_four (p := p.shiftE) (x := p.e) (by simpa [Params.shiftE] using hp)
    apply continuousAt_pi.mpr
    intro i
    fin_cases i <;> simp [Flow.coefficients,Params.shiftE,Params.field] <;> fun_prop
  · intro p _ hp
    apply normal_four (p := p.shiftC) (x := p.C) (by simpa [Params.shiftC] using hp)
    apply continuousAt_pi.mpr
    intro i
    fin_cases i <;> simp [Flow.coefficients,Params.shiftC,Params.field] <;> fun_prop

theorem eventually_strongFour {X : ℝ → Field} (hf : F.strongFour) (hX : X 0 = F)
    (hc : ContinuousAt (fun t => Flow.coefficients (X t)) 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), (X t).strongFour := by
  obtain ⟨a,ha,hnum⟩ := hf
  obtain ⟨c,h₀,hcont,hh⟩ := counts hX hc a 4 (by norm_num) hnum
  have h := trace_continuous.continuousAt.comp (hc.prodMk hcont)
  have he : ContinuousAt (fun t => (X t).trace (c t)) 0 := h
  filter_upwards [hh,he.eventually_ne (by simpa [hX,h₀] using ha)] with t ht he
  exact ⟨c t,he,ht⟩

end
end FourCycles.Retention
