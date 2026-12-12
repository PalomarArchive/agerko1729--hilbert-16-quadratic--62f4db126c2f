module

public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import FourCycles.Multiplicity

@[expose] public section

/-!
# One-sided splitting of return-map zeros

Lemma 5.14. We prove the splitting alternative using local
implicit functions and the one-dimensional Sard lemma. This avoids
counting all zeros of the perturbed map. Three continuous derivatives
suffice.
-/

open Filter Set MeasureTheory
open scoped Topology

namespace FourCycles.Restoration

noncomputable section

private lemma pairD {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x u : ℝ} {v : E} {f : ℝ → ℝ} {g : ℝ → E}
    (hf : HasDerivAt f u x) (hg : HasDerivAt g v x) :
    HasDerivAt (fun y => (f y, g y)) (u,v) x := by
  simpa using (hf.hasFDerivAt.prodMk hg.hasFDerivAt).hasDerivAt

private lemma eval_two (l : ℝ × ℝ →L[ℝ] ℝ) (u v : ℝ) :
    l (u, v) = u * l (1, 0) + v * l (0, 1) := by
  have e : (u, v) = u • ((1, 0) : ℝ × ℝ) + v • ((0, 1) : ℝ × ℝ) := by ext <;> simp
  rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

private lemma eval_par (l : ℝ × (ℝ × ℝ) →L[ℝ] ℝ) (u v : ℝ) :
    l (0, u, v) = u * l (0, 1, 0) + v * l (0, 0, 1) :=
  eval_two (l.comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))) u v

private lemma inv_of_one (l : ℝ →L[ℝ] ℝ) (hl : l 1 ≠ 0) : l.IsInvertible := by
  have eval (x : ℝ) : l x = x * l 1 := by
    simpa using l.map_smul x 1
  apply ContinuousLinearMap.IsInvertible.of_inverse
    (g := ContinuousLinearMap.toSpanSingleton ℝ ((l 1)⁻¹))
  · ext
    simp [eval ((l 1)⁻¹), hl]
  · ext
    simp [hl]

/-- A local graph in the second variable, with its derivative determined by
the two partial derivatives at the base point. -/
theorem graph {f : ℝ × ℝ → ℝ} {x y : ℝ}
    (hf : ContDiffAt ℝ 1 f (x, y)) (hy : fderiv ℝ f (x,y) (0,1) ≠ 0) :
    ∃ g : ℝ → ℝ, g x = y ∧ ContDiffAt ℝ 1 g x ∧
      (∀ᶠ t in 𝓝 x, f (t, g t) = f (x,y)) ∧
      (∀ᶠ p in 𝓝 (x,y), f p = f (x,y) ↔ g p.1 = p.2) := by
  have I : ((fderiv ℝ f (x,y)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)).IsInvertible :=
    inv_of_one _ hy
  exact ⟨_, hf.implicitFunction_apply_self one_ne_zero I,
    hf.contDiffAt_implicitFunction one_ne_zero I,
    hf.eventually_apply_implicitFunction one_ne_zero I,
    hf.eventually_apply_eq_iff_implicitFunction one_ne_zero I⟩

private lemma graph_deriv {f : ℝ × ℝ → ℝ} {g : ℝ → ℝ} {x y z : ℝ}
    (hf : DifferentiableAt ℝ f (x,y)) (hg : DifferentiableAt ℝ g x)
    (e : g x = y) (ev : ∀ᶠ t in 𝓝 x, f (t, g t) = z)
    (hy : fderiv ℝ f (x,y) (0,1) ≠ 0) :
    deriv g x = -(fderiv ℝ f (x,y) (1,0) / fderiv ℝ f (x,y) (0,1)) := by
  subst y
  have h := hf.hasFDerivAt.comp_hasDerivAt x (pairD (hasDerivAt_id x) hg.hasDerivAt)
  have h' : HasDerivAt (fun t => f (t, g t)) 0 x :=
    (hasDerivAt_const x z).congr_of_eventuallyEq ev
  have h0 := h.unique h'
  rw [eval_two, one_mul] at h0
  rw [← neg_div, eq_div_iff hy]
  linarith

/-- Critical roots for which one can solve in the perturbation parameter. -/
private def singular (f : ℝ × ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | ContDiffAt ℝ 1 f p ∧ f p = 0 ∧
    fderiv ℝ f p (1,0) = 0 ∧ fderiv ℝ f p (0,1) ≠ 0}

private lemma critical_values_null (g : ℝ → ℝ) :
    volume (g '' {x | HasDerivAt g 0 x}) = 0 := by
  apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero
    (f' := fun _ => 0) volume
  · intro x hx
    have h : HasDerivAt g 0 x := hx
    simpa using h.hasFDerivAt.hasFDerivWithinAt (s := {x | HasDerivAt g 0 x})
  · intro x _
    simp [ContinuousLinearMap.det]

private lemma local_sard (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (hp : p ∈ singular f) :
    ∃ U ∈ 𝓝 p, volume (Prod.snd '' (singular f ∩ U)) = 0 := by
  obtain ⟨x, y⟩ := p
  obtain ⟨hf, hz, _, hy⟩ := hp
  obtain ⟨g, _, hg, ev, uniq⟩ := graph hf hy
  have h₁ : ∀ᶠ v : ℝ × ℝ in 𝓝 (x, y), ContDiffAt ℝ 1 g v.1 :=
    continuousAt_fst.eventually (hg.eventually (by simp))
  have h₂ : ∀ᶠ v : ℝ × ℝ in 𝓝 (x, y), ∀ᶠ t in 𝓝 v.1, f (t,g t) = f (x,y) :=
    (show ContinuousAt Prod.fst (x,y) from continuousAt_fst).eventually ev.eventually_nhds
  have hu : ∀ᶠ v in 𝓝 (x,y), v ∈ singular f → v.2 ∈ g '' {x | HasDerivAt g 0 x} := by
    filter_upwards [uniq, h₁, h₂] with v he hgc hv hc
    obtain ⟨hfc, hzc, hxc, hyc⟩ := hc
    have eg := he.mp (hzc.trans hz.symm)
    have hd := hgc.differentiableAt one_ne_zero
    have hh := graph_deriv (hfc.differentiableAt one_ne_zero) hd eg hv hyc
    simp only [hxc, zero_div, neg_zero] at hh
    exact ⟨v.1, hh ▸ hd.hasDerivAt, eg⟩
  refine ⟨_, hu, measure_mono_null ?_ (critical_values_null g)⟩
  rintro _ ⟨v, ⟨hs, h⟩, rfl⟩
  exact h hs

/-- At fixed first parameter, exceptional second parameters form a null set.
No global implicit function is needed. -/
private lemma regular_parameters (f : ℝ × ℝ → ℝ) (b : ℝ) :
    ∃ᶠ c in 𝓝 b, ∀ r, (r,c) ∉ singular f := by
  classical
  let S := singular f
  have aux (p : ℝ × ℝ) :
      ∃ U ∈ 𝓝 p, p ∈ S → volume (Prod.snd '' (S ∩ U)) = 0 := by
    by_cases h : p ∈ S
    · obtain ⟨U,hU,hh⟩ := local_sard f p h
      exact ⟨U, hU, fun _ => hh⟩
    · exact ⟨univ, univ_mem, fun hp => (h hp).elim⟩
  choose U hU hu using aux
  obtain ⟨T, hT, hs, ht⟩ := (HereditarilyLindelofSpace.isLindelof S).elim_nhds_subcover U
    (fun p _ => hU p)
  have H : volume (⋃ i ∈ T, Prod.snd '' (S ∩ U i)) = 0 :=
    (measure_biUnion_null_iff hT).mpr fun i hi => hu i (hs i hi)
  have hev : ∀ᵐ c : ℝ ∂volume, ∀ r, (r,c) ∉ singular f := by
    refine ae_iff.mpr (measure_mono_null ?_ H)
    intro c hc
    change ¬ ∀ r, (r,c) ∉ S at hc
    push Not at hc
    obtain ⟨r,hr⟩ := hc
    obtain ⟨i,hi,hv⟩ := mem_iUnion₂.mp (ht hr)
    exact mem_iUnion₂.mpr ⟨i,hi,(r,c),⟨hr,hv⟩,rfl⟩
  exact mem_closure_iff_frequently.mp (Measure.dense_of_ae hev b)

private abbrev familyB (D : Family) (a : ℝ) (p : ℝ × ℝ) := D (p.1, a, p.2)
private abbrev E := ℝ × (ℝ × ℝ)

private lemma slice_deriv {D : Family} {r : ℝ} {p : ℝ × ℝ}
    (h : DifferentiableAt ℝ D (r, p)) :
    deriv (slice D p) r = fderiv ℝ D (r,p) (1,0,0) :=
  (h.hasFDerivAt.comp_hasDerivAt r (pairD (hasDerivAt_id r) (hasDerivAt_const r p))).deriv

private lemma familyB_deriv {D : Family} {r a b : ℝ} (h : DifferentiableAt ℝ D (r,a,b))
    (u v : ℝ) :
    fderiv ℝ (familyB D a) (r,b) (u,v) = fderiv ℝ D (r,a,b) (u,0,v) := by
  have h₁ := (hasFDerivAt_fst (𝕜 := ℝ) (p := (r,b))).prodMk
    ((hasFDerivAt_const (𝕜 := ℝ) a (r,b)).prodMk hasFDerivAt_snd)
  exact congrArg (fun l : ℝ × ℝ →L[ℝ] ℝ => l (u,v)) (h.hasFDerivAt.comp (r,b) h₁).fderiv

private def Regular (D : Family) (u : E) : Prop :=
  ContDiffAt ℝ 3 D u ∧
  (D u ≠ 0 ∨ fderiv ℝ D u (1,0,0) ≠ 0 ∨ fderiv ℝ D u (0,0,1) ≠ 0)

private lemma regular_near {D : Family} {u : E} (h : Regular D u) :
    ∀ᶠ v in 𝓝 u, Regular D v := by
  have hd (w : E) : ContinuousAt (fun x => fderiv ℝ D x w) u :=
    (h.1.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
  have hf := h.1.eventually (by simp)
  rcases h.2 with hz|hr|hb
  · filter_upwards [hf, h.1.continuousAt.eventually_ne hz] with v hc hv
    exact ⟨hc, Or.inl hv⟩
  · filter_upwards [hf, (hd _).eventually_ne hr] with v hc hv
    exact ⟨hc, Or.inr (Or.inl hv)⟩
  · filter_upwards [hf, (hd _).eventually_ne hb] with v hc hv
    exact ⟨hc, Or.inr (Or.inr hv)⟩

variable {D : Family} {L R : ℝ}

private lemma SplittingData.regular (h : SplittingData D L R) :
    ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), ∀ x ∈ Icc L R, Regular D (x,p) := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro r hr
  have h₀ : Regular D (r,0) := by
    have hf := h.smooth r hr
    refine ⟨hf, ?_⟩
    by_cases hz : slice D 0 r = 0
    swap
    · exact Or.inl hz
    by_cases hd : deriv (slice D 0) r = 0
    swap
    · rw [slice_deriv (hf.differentiableAt (by norm_num))] at hd
      exact Or.inr (Or.inl hd)
    have hv : r ∈ Ioo L R := by
      rcases hr with ⟨hr₁,hr₂⟩
      constructor
      · exact lt_of_le_of_ne hr₁ (by rintro rfl; exact h.left.ne hz)
      · exact lt_of_le_of_ne hr₂ (by rintro rfl; exact h.right hz)
    exact Or.inr (Or.inr (h.pos r ⟨⟨hv,hz⟩,hd⟩).ne')
  exact (continuousAt_snd.prodMk continuousAt_fst).eventually (regular_near h₀)

private lemma regular_root {r a b : ℝ} (hh : Regular D (r,a,b))
    (hs : (r,b) ∉ singular (familyB D a)) (hz : slice D (a,b) r = 0) :
    deriv (slice D (a,b)) r ≠ 0 := by
  have hc := hh.1.differentiableAt (by norm_num)
  rw [slice_deriv hc]
  intro hr
  have hb := (hh.2.resolve_left (not_not_intro hz)).resolve_left (not_not_intro hr)
  have hf : ContDiffAt ℝ 1 (familyB D a) (r,b) :=
    (hh.1.of_le (by norm_num)).comp (r,b)
      (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd))
  exact hs ⟨hf, hz, (familyB_deriv hc 1 0).trans hr, (familyB_deriv hc 0 1).trans_ne hb⟩

/-- Ordered open brackets with opposite endpoint signs. -/
private def Crosses (f : ℝ → ℝ) : ℕ → ℝ → ℝ → Prop
  | 0, l, u => l ≤ u
  | n + 1, l, u => ∃ x y, l ≤ x ∧ x < y ∧ f x * f y < 0 ∧ Crosses f n y u

variable {f : ℝ → ℝ} {l m u x y : ℝ} {n : ℕ}

private lemma Crosses.le (h : Crosses f n l u) : l ≤ u := by
  induction n generalizing l with
  | zero => exact h
  | succ n ih =>
    obtain ⟨_,_,h₁,h₂,_,h₃⟩ := h
    exact le_trans h₁ (h₂.le.trans (ih h₃))

private lemma Crosses.add {k : ℕ} (h : Crosses f n l m) (g : Crosses f k m u) :
    Crosses f (n + k) l u := by
  induction n generalizing l with
  | zero =>
    rw [zero_add]
    cases k with
    | zero => exact le_trans h g
    | succ k =>
      obtain ⟨x,y,hx,hy,hxy,hg⟩ := g
      exact ⟨x,y,le_trans h hx,hy,hxy,hg⟩
  | succ n ih =>
    rw [Nat.succ_add]
    obtain ⟨x,y,hx,hy,hxy,hg⟩ := h
    exact ⟨x,y,hx,hy,hxy,ih hg⟩

private lemma Crosses.persist {p : ℝ × ℝ} (h : Crosses (slice D p) n l u)
    (hc : ∀ x ∈ Icc l u, ContinuousAt D (x,p)) :
    ∀ᶠ v in 𝓝 p, Crosses (slice D v) n l u := by
  induction n generalizing l with
  | zero => exact Eventually.of_forall fun _ => h
  | succ n ih =>
    obtain ⟨x,y,hx,hy,hxy,hg⟩ := h
    have cx : ContinuousAt (fun p => slice D p x) p :=
      (hc x ⟨hx,hy.le.trans hg.le⟩).comp (continuousAt_const.prodMk continuousAt_id)
    have cy : ContinuousAt (fun p => slice D p y) p :=
      (hc y ⟨hx.trans hy.le,hg.le⟩).comp (continuousAt_const.prodMk continuousAt_id)
    have hu := ih hg (fun z hz => hc z ⟨(hx.trans hy.le).trans hz.1,hz.2⟩)
    filter_upwards [(cx.mul cy).eventually_lt_const hxy, hu] with q hsign hq
    exact ⟨x,y,hx,hy,hsign,hq⟩

private lemma Crosses.first (h : Crosses f (n+1) l u) (hc : ContinuousOn f (Icc l u)) :
    ∃ z y, l < z ∧ z < y ∧ f z = 0 ∧ Crosses f n y u := by
  obtain ⟨x,y,hx,hy,hxy,hg⟩ := h
  have cc := hc.mono (Icc_subset_Icc hx hg.le)
  have hz : 0 ∈ f '' Ioo x y := by
    rcases mul_neg_iff.mp hxy with hp|hn
    · exact intermediate_value_Ioo' hy.le cc ⟨hp.2,hp.1⟩
    · exact intermediate_value_Ioo hy.le cc hn
  obtain ⟨z,hz,he⟩ := hz
  exact ⟨z,y,hx.trans_lt hz.1,hz.2,he,hg⟩

private lemma Crosses.simple (h : Crosses f 4 L R) (hc : ContinuousOn f (Icc L R))
    (hs : ∀ r ∈ Ioo L R, f r = 0 → deriv f r ≠ 0) : FourSimple f L R := by
  have cc (a : ℝ) (ha : L ≤ a) := hc.mono (Icc_subset_Icc_left ha)
  obtain ⟨w,l,hw,hl,ew,h₁⟩ := h.first hc
  obtain ⟨x,m,hx,hm,ex,h₂⟩ := h₁.first (cc l (hw.trans hl).le)
  obtain ⟨y,n,hy,hn,ey,h₃⟩ := h₂.first (cc m (by linarith))
  obtain ⟨z,u,hz,hu,ez,h₄⟩ := h₃.first (cc n (by linarith))
  change u ≤ R at h₄
  refine ⟨w,x,y,z,hl.trans hx,hm.trans hy,hn.trans hz,?_⟩
  intro r hr
  have hh : r ∈ Ioo L R ∧ f r = 0 := by
    simp only [mem_insert_iff, mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> exact ⟨⟨by linarith, by linarith⟩, by assumption⟩
  exact ⟨hh.1,hh.2,hs r hh.1 hh.2⟩

private def NearFour (D : Family) (L R : ℝ) : Prop :=
  ∃ᶠ p : ℝ × ℝ in 𝓝 0, 0 ≤ p.1 ∧ Crosses (slice D p) 4 L R

private lemma SplittingData.make_simple (h : SplittingData D L R) (hg : NearFour D L R) :
    ∃ᶠ p : ℝ × ℝ in 𝓝 0, 0 ≤ p.1 ∧ FourSimple (slice D p) L R := by
  apply frequently_iff.mpr
  intro U hU
  have he := (h.regular.and (show ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), p ∈ U from hU)).eventually_nhds
  obtain ⟨⟨a,b⟩,⟨ha,hb⟩,hr⟩ := (hg.and_eventually he).exists
  have hs := hb.persist fun x hx => (hr.self_of_nhds.1 x hx).1.continuousAt
  have hc : ContinuousAt (fun c : ℝ => (a,c)) b := continuousAt_const.prodMk continuousAt_id
  obtain ⟨c,hc,hs,hr,hU'⟩ := ((regular_parameters (familyB D a) b).and_eventually
    (hc.eventually (hs.and hr))).exists
  refine ⟨(a,c),hU',ha,hs.simple ?_ ?_⟩
  · intro x hx
    exact ((hr x hx).1.continuousAt.comp (f := fun z => (z, (a,c)))
      (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  · exact fun x hx hz => regular_root (hr x (Ioo_subset_Icc_self hx)) (hc x) hz

/-- Signs just to the left and right of a zero. -/
private def Up (f : ℝ → ℝ) (x : ℝ) : Prop :=
  (∀ᶠ y in 𝓝[<] x, f y < 0) ∧ (∀ᶠ y in 𝓝[>] x, 0 < f y)

private lemma up_of_pos (hf : 0 < deriv f x) (hz : f x = 0) : Up f x := by
  have he := eventually_nhdsWithin_sign_eq_of_deriv_pos hf hz
  constructor
  · filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hyx
    rw [← sign_eq_neg_one_iff, hy, sign_eq_neg_one_iff, sub_neg]
    exact hyx
  · filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hxy
    rw [← sign_eq_one_iff, hy, sign_eq_one_iff, sub_pos]
    exact hxy

private lemma down_of_neg (hf : deriv f x < 0) (hz : f x = 0) :
    (∀ᶠ y in 𝓝[<] x, 0 < f y) ∧ (∀ᶠ y in 𝓝[>] x, f y < 0) := by
  have hh := up_of_pos (f := -f) (x := x) (by simpa [deriv.neg]) (by simp [hz])
  simpa only [Up, Pi.neg_apply, neg_lt_zero, neg_pos] using hh

private lemma rise {x y : ℝ} (hxy : x < y) (hx : ContinuousAt f x)
    (hy : ContinuousAt f y) (h : ∀ z ∈ Ioo x y, 0 < deriv f z) : f x < f y := by
  have hd : DifferentiableOn ℝ f (Ioo x y) :=
    fun z hz => (differentiableAt_of_deriv_ne_zero (h z hz).ne').differentiableWithinAt
  have hc : ContinuousOn f (Icc x y) := by
    rintro z ⟨hxz, hzy⟩
    rcases hxz.eq_or_lt with rfl|hxz
    · exact hx.continuousWithinAt
    rcases hzy.eq_or_lt with rfl|hzy
    · exact hy.continuousWithinAt
    exact (differentiableAt_of_deriv_ne_zero (h z ⟨hxz,hzy⟩).ne').continuousAt.continuousWithinAt
  obtain ⟨z,hz,he⟩ := exists_deriv_eq_slope f hxy hc hd
  exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hxy)).mp (he ▸ h z hz))

lemma pos_right (hc : ContinuousAt f x) (hz : f x = 0)
    (h : ∀ᶠ y in 𝓝[>] x, 0 < deriv f y) : ∀ᶠ y in 𝓝[>] x, 0 < f y := by
  obtain ⟨a,ha,he⟩ := (nhdsGT_basis x).eventually_iff.mp h
  refine (nhdsGT_basis x).eventually_iff.mpr ⟨a,ha,?_⟩
  intro y hy
  rw [← hz]
  exact rise hy.1 hc (differentiableAt_of_deriv_ne_zero (he hy).ne').continuousAt
    fun z hh => he ⟨hh.1,hh.2.trans hy.2⟩

lemma neg_left (hc : ContinuousAt f x) (hz : f x = 0)
    (h : ∀ᶠ y in 𝓝[<] x, 0 < deriv f y) : ∀ᶠ y in 𝓝[<] x, f y < 0 := by
  obtain ⟨a,ha,he⟩ := (nhdsLT_basis x).eventually_iff.mp h
  refine (nhdsLT_basis x).eventually_iff.mpr ⟨a,ha,?_⟩
  intro y hy
  rw [← hz]
  exact rise hy.2 (differentiableAt_of_deriv_ne_zero (he hy).ne').continuousAt hc
    fun z hh => he ⟨hy.1.trans hh.1,hh.2⟩

lemma min_signs (hc : ContinuousAt f x) (hz : f x = 0) (hd : deriv f x = 0)
    (hp : 0 < deriv (deriv f) x) :
    (∀ᶠ y in 𝓝[<] x, 0 < f y) ∧ (∀ᶠ y in 𝓝[>] x, 0 < f y) := by
  obtain ⟨hl,hu⟩ := up_of_pos hp hd
  refine ⟨?_, pos_right hc hz hu⟩
  have hh := neg_left (f := -f) hc.neg (by simp [hz]) (by simpa only [deriv.neg, neg_pos] using hl)
  simpa only [Pi.neg_apply, neg_lt_zero] using hh

lemma max_signs (hc : ContinuousAt f x) (hz : f x = 0) (hd : deriv f x = 0)
    (hp : deriv (deriv f) x < 0) :
    (∀ᶠ y in 𝓝[<] x, f y < 0) ∧ (∀ᶠ y in 𝓝[>] x, f y < 0) := by
  obtain ⟨hl,hu⟩ := down_of_neg hp hd
  refine ⟨neg_left hc hz hl, ?_⟩
  have hh := pos_right (f := -f) hc.neg (by simp [hz]) (by simpa only [deriv.neg, neg_pos] using hu)
  simpa only [Pi.neg_apply, neg_pos] using hh

private lemma up_triple (hc : ContDiffAt ℝ 3 f x) (ht : Triple f L R x)
    (hp : 0 < iteratedDeriv 3 f x) : Up f x := by
  have h₂ := ht.2
  rw [iteratedDeriv_succ, iteratedDeriv_one] at h₂
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one] at hp
  have hd : ContDiffAt ℝ 2 (deriv f) x := hc.derivWithin (by norm_num)
  obtain ⟨hl,hu⟩ := min_signs hd.continuousAt ht.1.2 h₂ hp
  exact ⟨neg_left hc.continuousAt ht.1.1.2 hl, pos_right hc.continuousAt ht.1.1.2 hu⟩

private lemma choose_left {P : ℝ → Prop} (hx : l < x) (h : ∀ᶠ y in 𝓝[<] x, P y) :
    ∃ y ∈ Ioo l x, P y := by
  have hv : ∀ᶠ y in 𝓝[<] x, y ∈ Ioo l x := (nhdsLT_basis x).mem_of_mem hx
  exact (hv.and h).exists

private lemma choose_right {P : ℝ → Prop} (hx : x < u) (h : ∀ᶠ y in 𝓝[>] x, P y) :
    ∃ y ∈ Ioo x u, P y := by
  have hv : ∀ᶠ y in 𝓝[>] x, y ∈ Ioo x u := (nhdsGT_basis x).mem_of_mem hx
  exact (hv.and h).exists

private lemma crosses_simple (h : ZeroAt f l u x) (hd : deriv f x ≠ 0) :
    Crosses f 1 l u := by
  rcases lt_or_gt_of_ne hd with hn|hp
  · obtain ⟨hl,hu⟩ := down_of_neg hn h.2
    obtain ⟨j,hj,hp⟩ := choose_left h.1.1 hl
    obtain ⟨k,hk,hn⟩ := choose_right h.1.2 hu
    exact ⟨j,k,hj.1.le,hj.2.trans hk.1,mul_neg_of_pos_of_neg hp hn,hk.2.le⟩
  · obtain ⟨hl,hu⟩ := up_of_pos hp h.2
    obtain ⟨j,hj,hn⟩ := choose_left h.1.1 hl
    obtain ⟨k,hk,hp⟩ := choose_right h.1.2 hu
    exact ⟨j,k,hj.1.le,hj.2.trans hk.1,mul_neg_of_neg_of_pos hn hp,hk.2.le⟩

private lemma SplittingData.local_slice (h : SplittingData D L R) (hx : x ∈ Icc L R) :
    ContDiffAt ℝ 3 (slice D 0) x :=
  (h.smooth x hx).comp x (contDiffAt_id.prodMk contDiffAt_const)

abbrev Path := ℝ → ℝ × ℝ

/-- A one-sided parameter path based at the origin. -/
private structure PathData (γ : Path) (a b : ℝ) : Prop where
  base : γ 0 = 0
  rate : HasDerivAt γ (a,b) 0
  side : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ (γ t).1

variable {γ : Path} {a b : ℝ}

private lemma PathData.lim (g : PathData γ a b) : Tendsto γ (𝓝[>] 0) (𝓝 0) :=
  g.base ▸ (g.rate.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

private lemma PathData.restore (g : PathData γ a b)
    (hs : ∀ᶠ t in 𝓝[>] (0 : ℝ), Crosses (slice D (γ t)) 4 L R) : NearFour D L R :=
  g.lim.frequently (g.side.and hs).frequently

private lemma PathData.shift (g : PathData γ a b) (hf : DifferentiableAt ℝ D (x,0)) :
    HasDerivAt (fun t => slice D (γ t) x) (a * Da D x + b * Db D x) 0 := by
  have hz := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 (pairD (hasDerivAt_const 0 x) g.rate)
    (by rw [g.base])
  rw [eval_par] at hz
  exact hz

private lemma PathData.positive (g : PathData γ a b) (h : SplittingData D L R)
    (hx : x ∈ Icc L R) (hp : 0 < slice D 0 x) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < slice D (γ t) x := by
  exact ((g.shift (h.smooth x hx |>.differentiableAt (by norm_num))).continuousAt
    |>.eventually_const_lt (by simpa only [g.base] using hp)).filter_mono nhdsWithin_le_nhds

private lemma PathData.negative (g : PathData γ a b) (h : SplittingData D L R)
    (hx : x ∈ Icc L R) (hp : slice D 0 x < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), slice D (γ t) x < 0 := by
  exact ((g.shift (h.smooth x hx |>.differentiableAt (by norm_num))).continuousAt
    |>.eventually_lt_const (by simpa only [g.base] using hp)).filter_mono nhdsWithin_le_nhds

private lemma PathData.lift_zero (g : PathData γ a b) (h : SplittingData D L R)
    (hx : ZeroAt (slice D 0) L R x) (hp : 0 < a * Da D x + b * Db D x) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < slice D (γ t) x := by
  have hd := (g.shift (h.smooth x (Ioo_subset_Icc_self hx.1) |>.differentiableAt (by norm_num))).deriv
  exact (up_of_pos (hd.symm ▸ hp) (by rw [g.base,hx.2])).2

private lemma PathData.lower_zero (g : PathData γ a b) (h : SplittingData D L R)
    (hx : ZeroAt (slice D 0) L R x) (hp : a * Da D x + b * Db D x < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), slice D (γ t) x < 0 := by
  have hd := (g.shift (h.smooth x (Ioo_subset_Icc_self hx.1) |>.differentiableAt (by norm_num))).deriv
  exact (down_of_neg (hd.symm ▸ hp) (by rw [g.base,hx.2])).2

private lemma PathData.persist (g : PathData γ a b) (h : SplittingData D L R)
    (hl : L ≤ l) (hu : u ≤ R) (hx : Crosses (slice D 0) n l u) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Crosses (slice D (γ t)) n l u :=
  g.lim.eventually (hx.persist fun z hz => (h.smooth z ⟨hl.trans hz.1,hz.2.trans hu⟩).continuousAt)

private lemma line (a b : ℝ) (ha : 0 ≤ a) : PathData (fun t => (a*t,b*t)) a b := by
  refine ⟨by simp, ?_, ?_⟩
  · simpa using pairD ((hasDerivAt_id 0).const_mul a) ((hasDerivAt_id 0).const_mul b)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_nonneg ha ht.le

private lemma par_deriv (hf : DifferentiableAt ℝ D (x,0)) (u v : ℝ) :
    fderiv ℝ (fun p => D (x,p)) 0 (u,v) = fderiv ℝ D (x,0) (0,u,v) := by
  have hh := (hasFDerivAt_const (𝕜 := ℝ) x (0 : ℝ × ℝ)).prodMk (hasFDerivAt_id _)
  exact congrArg (fun l : ℝ × ℝ →L[ℝ] ℝ => l (u,v)) (hf.hasFDerivAt.comp 0 hh).fderiv

private lemma keep_root (h : SplittingData D L R) (hx : Neutral (slice D 0) L R x) :
    ∃ γ : Path, PathData γ 1 (-ratio D x) ∧ ∀ᶠ t in 𝓝 (0 : ℝ), slice D (γ t) x = 0 := by
  have hf := h.smooth x (Ioo_subset_Icc_self hx.1.1)
  have hd := hf.differentiableAt (by norm_num)
  have hc : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => D (x,p)) (0,0) :=
    (hf.of_le (by norm_num)).comp 0 (contDiffAt_const.prodMk contDiffAt_id)
  have he : fderiv ℝ (fun p => D (x,p)) (0,0) (0,1) ≠ 0 :=
    (par_deriv hd 0 1).trans_ne (h.pos x hx).ne'
  obtain ⟨β,hβ,hdβ,ev,_⟩ := graph hc he
  have hdg := hdβ.differentiableAt one_ne_zero
  have hg := graph_deriv (hc.differentiableAt one_ne_zero) hdg hβ ev he
  change deriv β 0 = -(fderiv ℝ (fun p => D (x,p)) 0 (1,0) /
    fderiv ℝ (fun p => D (x,p)) 0 (0,1)) at hg
  rw [par_deriv hd, par_deriv hd] at hg
  refine ⟨fun t => (t,β t), ⟨by simp [hβ], ?_, ?_⟩, ev.mono fun t he => he.trans hx.1.2⟩
  · exact pairD (hasDerivAt_id 0) (hg ▸ hdg.hasDerivAt)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact ht.le

private abbrev Hesse (D : Family) (x : ℝ) := fderiv ℝ (fderiv ℝ D) (x,0)

private lemma mixed (hf : ContDiffAt ℝ 3 D (x,0)) {ψ : ℝ → E} {c : ℝ} {w : E}
    (dψ : HasDerivAt ψ w c) (eψ : ψ c = (x,0)) (v : E) :
    HasDerivAt (fun t => fderiv ℝ D (ψ t) v) (Hesse D x w v) c := by
  have hc : ContDiffAt ℝ 2 (fderiv ℝ D) (x,0) := hf.fderiv_right (by norm_num)
  have hd := (hc.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq c dψ eψ.symm
  simpa only [Function.comp_apply, map_zero, add_zero] using hd.clm_apply (hasDerivAt_const c v)

/-- Along the graph keeping the original radius a root, the section slope
varies at rate `Db * ratio'`. This uses symmetry of the mixed derivatives. -/
private lemma slope_rate (g : PathData γ 1 (-ratio D x)) (hf : ContDiffAt ℝ 3 D (x,0))
    (hb : 0 < Db D x) (hr : deriv (ratio D) x < 0) :
    HasDerivAt (fun t => deriv (slice D (γ t)) x) (Db D x * deriv (ratio D) x) 0 := by
  have hx := pairD (hasDerivAt_id x) (hasDerivAt_const x (0 : ℝ × ℝ))
  have da : HasDerivAt (Da D) (Hesse D x (1,0,0) (0,1,0)) x :=
    mixed hf hx rfl _
  have db : HasDerivAt (Db D) (Hesse D x (1,0,0) (0,0,1)) x :=
    mixed hf hx rfl _
  have he : Da D =ᶠ[𝓝 x] Db D * ratio D := by
    filter_upwards [db.continuousAt.eventually_ne hb.ne'] with y hy
    exact (mul_div_cancel₀ (Da D y) hy).symm
  have de := da.unique ((db.mul (differentiableAt_of_deriv_ne_zero hr.ne).hasDerivAt)
    |>.congr_of_eventuallyEq he)
  have dg := pairD (hasDerivAt_const 0 x) g.rate
  have hd := mixed hf dg (by rw [g.base]) (1,0,0)
  have hs : IsSymmSndFDerivAt ℝ D (x,0) := hf.isSymmSndFDerivAt (by simp; norm_num)
  have hh : Hesse D x (0,1,-ratio D x) (1,0,0) = Db D x * deriv (ratio D) x := by
    rw [show Hesse D x (0,1,-ratio D x) (1,0,0) = Hesse D x (1,0,0) (0,1,-ratio D x)
      from hs _ _, eval_par]
    linarith only [de]
  rw [hh] at hd
  apply hd.congr_of_eventuallyEq
  have hc : Tendsto (fun t => (x,γ t)) (𝓝 0) (𝓝 (x,0)) := by
    simpa only [g.base] using dg.continuousAt.tendsto
  filter_upwards [hc.eventually (hf.eventually (by simp))] with t ht
  exact slice_deriv (ht.differentiableAt (by norm_num))

private lemma open_triple (h : SplittingData D L R) (ht : Triple (slice D 0) L R x)
    (hp : 0 < iteratedDeriv 3 (slice D 0) x) :
    ∃ γ : Path, PathData γ 1 (-ratio D x) ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ),
      slice D (γ t) x = 0 ∧ deriv (slice D (γ t)) x < 0 := by
  obtain ⟨γ, g, he⟩ := keep_root h ht.1
  have hb := h.pos x ht.1
  have hr := h.falling x ht hp
  have hd := slope_rate g (h.smooth x (Ioo_subset_Icc_self ht.1.1.1)) hb hr
  have hn := down_of_neg (hd.deriv.symm ▸ mul_neg_of_pos_of_neg hb hr) (by rw [g.base,ht.1.2])
  exact ⟨γ,g,(he.filter_mono nhdsWithin_le_nhds).and hn.2⟩

private lemma shifted_rate (h : SplittingData D L R) (hx : Neutral (slice D 0) L R x)
    (c : ℝ) : 1 * Da D x + (-c) * Db D x = Db D x * (ratio D x - c) := by
  rw [mul_sub, ratio, mul_div_cancel₀ _ (h.pos x hx).ne']
  ring

private lemma three_brackets (hx : x ∈ Ioo l u) (h₁ : f l < 0) (h₂ : 0 < f u)
    (hz : f x = 0) (hn : deriv f x < 0) : Crosses f 3 l u := by
  obtain ⟨hl,hu⟩ := down_of_neg hn hz
  obtain ⟨j,hj,hp⟩ := choose_left hx.1 hl
  obtain ⟨k,hk,hm⟩ := choose_right hx.2 hu
  exact ⟨l,j,le_rfl,hj.1,mul_neg_of_neg_of_pos h₁ hp,
    j,k,le_rfl,hj.2.trans hk.1,mul_neg_of_pos_of_neg hp hm,
    k,u,le_rfl,hk.2,mul_neg_of_neg_of_pos hm h₂,le_rfl⟩

private lemma Crosses.enlarge (h : Crosses f n l u) (hl : L ≤ l) (hu : u ≤ R) :
    Crosses f n L R := by
  simpa only [zero_add,add_zero] using
    ((show Crosses f 0 L l from hl).add h).add (show Crosses f 0 u R from hu)

/-- Opening an upward triple always suffices if there is even one
other zero. If it is neutral, the strict ordering of the variations
moves it above zero on the inside or below zero on the outside. -/
private lemma triple_other (h : SplittingData D L R)
    (ht : Triple (slice D 0) L R x) (hp : 0 < iteratedDeriv 3 (slice D 0) x)
    (hy : ZeroAt (slice D 0) L R y) (hne : x ≠ y) : NearFour D L R := by
  obtain ⟨γ,g,ev⟩ := open_triple h ht hp
  have hx := ht.1.1.1
  obtain ⟨hl,hu⟩ := up_triple (h.local_slice (Ioo_subset_Icc_self hx)) ht hp
  rcases lt_or_gt_of_ne hne with hxy|hyx
  · obtain ⟨j,hj,hjn⟩ := choose_left hx.1 hl
    obtain ⟨k,hk,hkp⟩ := choose_right hxy hu
    have hjv := g.negative h ⟨hj.1.le,(hj.2.trans hx.2).le⟩ hjn
    have hkv := g.positive h ⟨(hx.1.trans hk.1).le,(hk.2.trans hy.1.2).le⟩ hkp
    have hc : ∀ᶠ t in 𝓝[>] (0 : ℝ), Crosses (slice D (γ t)) 1 k R := by
      by_cases hd : deriv (slice D 0) y = 0
      · have hn : Neutral (slice D 0) L R y := ⟨hy,hd⟩
        have hr := h.order x y ht.1 hn hxy
        have hv := g.lower_zero h hy (by
          rw [shifted_rate h hn]
          exact mul_neg_of_pos_of_neg (h.pos y hn) (sub_neg.mpr hr))
        filter_upwards [hkv,hv] with t hk' hy'
        exact ⟨k,y,le_rfl,hk.2,mul_neg_of_pos_of_neg hk' hy',hy.1.2.le⟩
      · exact g.persist h (hx.1.trans hk.1).le le_rfl
          (crosses_simple ⟨⟨hk.2,hy.1.2⟩,hy.2⟩ hd)
    apply g.restore
    filter_upwards [hjv,hkv,ev,hc] with t hv₁ hv₂ he hc
    have h₃ := three_brackets ⟨hj.2,hk.1⟩ hv₁ hv₂ he.1 he.2
    exact (h₃.enlarge hj.1.le le_rfl).add hc
  · obtain ⟨j,hj,hjn⟩ := choose_left hyx hl
    obtain ⟨k,hk,hkp⟩ := choose_right hx.2 hu
    have hjv := g.negative h ⟨(hy.1.1.trans hj.1).le,(hj.2.trans hx.2).le⟩ hjn
    have hkv := g.positive h ⟨(hx.1.trans hk.1).le,hk.2.le⟩ hkp
    have hc : ∀ᶠ t in 𝓝[>] (0 : ℝ), Crosses (slice D (γ t)) 1 L j := by
      by_cases hd : deriv (slice D 0) y = 0
      · have hn : Neutral (slice D 0) L R y := ⟨hy,hd⟩
        have hr := h.order y x hn ht.1 hyx
        have hv := g.lift_zero h hy (by
          rw [shifted_rate h hn]
          exact mul_pos (h.pos y hn) (sub_pos.mpr hr))
        filter_upwards [hjv,hv] with t hj' hy'
        exact ⟨y,j,hy.1.1.le,hj.1,mul_neg_of_pos_of_neg hy' hj',le_rfl⟩
      · exact g.persist h le_rfl (hj.2.trans hx.2).le
          (crosses_simple ⟨⟨hy.1.1,hj.1⟩,hy.2⟩ hd)
    apply g.restore
    filter_upwards [hjv,hkv,ev,hc] with t hv₁ hv₂ he hc
    have h₃ := three_brackets ⟨hj.2,hk.1⟩ hv₁ hv₂ he.1 he.2
    exact hc.add (h₃.enlarge le_rfl hk.2.le)

private lemma open_minimum (h : SplittingData D L R) (g : PathData γ a b)
    (hl : L ≤ l) (hu : u ≤ R) (hi : x ∈ Ioo l u)
    (hx : Neutral (slice D 0) L R x) (hp : 0 < deriv (deriv (slice D 0)) x)
    (hr : a * Da D x + b * Db D x < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Crosses (slice D (γ t)) 2 l u := by
  have hc := (h.local_slice (Ioo_subset_Icc_self hx.1.1)).continuousAt
  obtain ⟨hn,hp⟩ := min_signs hc hx.1.2 hx.2 hp
  obtain ⟨j,hj,hjn⟩ := choose_left hi.1 hn
  obtain ⟨k,hk,hkp⟩ := choose_right hi.2 hp
  have hjv := g.positive h ⟨hl.trans hj.1.le,(hj.2.trans hx.1.1.2).le⟩ hjn
  have hkv := g.positive h ⟨(hx.1.1.1.trans hk.1).le,hk.2.le.trans hu⟩ hkp
  filter_upwards [hjv,hkv,g.lower_zero h hx.1 hr] with t hv₁ hv₂ he
  exact ⟨j,x,hj.1.le,hj.2,mul_neg_of_pos_of_neg hv₁ he,
    x,k,le_rfl,hk.1,mul_neg_of_neg_of_pos he hv₂,hk.2.le⟩

private lemma open_maximum (h : SplittingData D L R) (g : PathData γ a b)
    (hl : L ≤ l) (hu : u ≤ R) (hi : x ∈ Ioo l u)
    (hx : Neutral (slice D 0) L R x) (hp : deriv (deriv (slice D 0)) x < 0)
    (hr : 0 < a * Da D x + b * Db D x) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Crosses (slice D (γ t)) 2 l u := by
  have hc := (h.local_slice (Ioo_subset_Icc_self hx.1.1)).continuousAt
  obtain ⟨hn,hp⟩ := max_signs hc hx.1.2 hx.2 hp
  obtain ⟨j,hj,hjn⟩ := choose_left hi.1 hn
  obtain ⟨k,hk,hkp⟩ := choose_right hi.2 hp
  have hjv := g.negative h ⟨hl.trans hj.1.le,(hj.2.trans hx.1.1.2).le⟩ hjn
  have hkv := g.negative h ⟨(hx.1.1.1.trans hk.1).le,hk.2.le.trans hu⟩ hkp
  filter_upwards [hjv,hkv,g.lift_zero h hx.1 hr] with t hv₁ hv₂ he
  exact ⟨j,x,hj.1.le,hj.2,mul_neg_of_neg_of_pos hv₁ he,
    x,k,le_rfl,hk.1,mul_neg_of_pos_of_neg he hv₂,hk.2.le⟩

private lemma open_one (h : SplittingData D L R) {k : ℕ} (hn : n + k = 2)
    (h₁ : Crosses (slice D 0) n L l) (h₂ : Crosses (slice D 0) k u R)
    (hi : x ∈ Ioo l u) (hx : Neutral (slice D 0) L R x)
    (hd : deriv (deriv (slice D 0)) x ≠ 0) : NearFour D L R := by
  have aux {γ : Path} {a b : ℝ} (g : PathData γ a b)
      (hv : ∀ᶠ t in 𝓝[>] (0 : ℝ), Crosses (slice D (γ t)) 2 l u) :
      NearFour D L R := by
    apply g.restore
    have hl := g.persist h le_rfl (hi.1.trans hx.1.1.2).le h₁
    have hu := g.persist h (hx.1.1.1.trans hi.2).le le_rfl h₂
    filter_upwards [hl,hv,hu] with t h₁ h₂ h₃
    have hh := (h₁.add h₂).add h₃
    rwa [show n + 2 + k = 4 by omega] at hh
  rcases lt_or_gt_of_ne hd with hd|hd
  · have g := line 0 1 le_rfl
    exact aux g (open_maximum h g h₁.le h₂.le hi hx hd (by simpa using h.pos x hx))
  · have g := line 0 (-1) le_rfl
    exact aux g (open_minimum h g h₁.le h₂.le hi hx hd (by simpa using h.pos x hx))

/-- Two doubles can open together except when the first is a minimum and
the second a maximum. In that case there are already two other brackets
because the displacement starts negative. -/
private lemma two_doubles (h : SplittingData D L R) (hxy : x < y)
    (hx : Neutral (slice D 0) L R x) (hy : Neutral (slice D 0) L R y)
    (dx : deriv (deriv (slice D 0)) x ≠ 0)
    (dy : deriv (deriv (slice D 0)) y ≠ 0) : NearFour D L R := by
  obtain ⟨m,hxm,hmy⟩ := exists_between hxy
  have ix : x ∈ Ioo L m := ⟨hx.1.1.1,hxm⟩
  have iy : y ∈ Ioo m R := ⟨hmy,hy.1.1.2⟩
  have hl := (ix.1.trans ix.2).le
  have hu := (iy.1.trans iy.2).le
  have aux {γ : Path} {a b : ℝ} (g : PathData γ a b)
      (hx : ∀ᶠ t in 𝓝[>] (0 : ℝ), Crosses (slice D (γ t)) 2 L m)
      (hy : ∀ᶠ t in 𝓝[>] (0 : ℝ), Crosses (slice D (γ t)) 2 m R) :
      NearFour D L R := by
    apply g.restore
    filter_upwards [hx,hy] with t hx hy
    exact hx.add hy
  rcases lt_or_gt_of_ne dx with dx|dx <;> rcases lt_or_gt_of_ne dy with dy|dy
  · have g := line 0 1 le_rfl
    exact aux g (open_maximum h g le_rfl hu ix hx dx (by simpa using h.pos x hx))
      (open_maximum h g hl le_rfl iy hy dy (by simpa using h.pos y hy))
  · obtain ⟨c,hyc,hcx⟩ := exists_between (h.order x y hx hy hxy)
    have g := line 1 (-c) zero_le_one
    apply aux g
    · apply open_maximum h g le_rfl hu ix hx dx
      rw [shifted_rate h hx]
      exact mul_pos (h.pos x hx) (sub_pos.mpr hcx)
    · apply open_minimum h g hl le_rfl iy hy dy
      rw [shifted_rate h hy]
      exact mul_neg_of_pos_of_neg (h.pos y hy) (sub_neg.mpr hyc)
  · have cx := (h.local_slice (Ioo_subset_Icc_self hx.1.1)).continuousAt
    have cy := (h.local_slice (Ioo_subset_Icc_self hy.1.1)).continuousAt
    obtain ⟨hh₁,hh₂⟩ := min_signs cx hx.1.2 hx.2 dx
    obtain ⟨j,hj,hjp⟩ := choose_left ix.1 hh₁
    obtain ⟨k,hk,hkp⟩ := choose_right ix.2 hh₂
    obtain ⟨s,hs,hsn⟩ := choose_left iy.1 (max_signs cy hy.1.2 hy.2 dy).1
    have h₁ : Crosses (slice D 0) 1 L j :=
      ⟨L,j,le_rfl,hj.1,mul_neg_of_neg_of_pos h.left hjp,le_rfl⟩
    have h₂ : Crosses (slice D 0) 1 k R :=
      ⟨k,s,le_rfl,hk.2.trans hs.1,mul_neg_of_pos_of_neg hkp hsn,(hs.2.trans iy.2).le⟩
    exact open_one h rfl h₁ h₂ ⟨hj.2,hk.1⟩ hx dx.ne'
  · have g := line 0 (-1) le_rfl
    exact aux g (open_minimum h g le_rfl hu ix hx dx (by simpa using h.pos x hx))
      (open_minimum h g hl le_rfl iy hy dy (by simpa using h.pos y hy))

private lemma upward (ha : ¬ Adverse f L R) (h : Triple f L R x) :
    0 < iteratedDeriv 3 f x :=
  lt_of_not_ge fun hn => ha ⟨x,h.1.1.1,h.1.1.2,h.1.2,h.2,hn⟩

private lemma double_deriv (hn : Neutral f L R x) (ht : ¬ Triple f L R x) :
    deriv (deriv f) x ≠ 0 := by
  intro h
  apply ht
  refine ⟨hn,?_⟩
  rwa [iteratedDeriv_succ, iteratedDeriv_one]

private lemma two_neutrals (h : SplittingData D L R) (ha : ¬ Adverse (slice D 0) L R)
    (hxy : x < y) (hx : Neutral (slice D 0) L R x) (hy : Neutral (slice D 0) L R y) :
    NearFour D L R := by
  by_cases ht : Triple (slice D 0) L R x
  · exact triple_other h ht (upward ha ht) hy.1 hxy.ne
  by_cases hu : Triple (slice D 0) L R y
  · exact triple_other h hu (upward ha hu) hx.1 hxy.ne'
  exact two_doubles h hxy hx hy (double_deriv hx ht) (double_deriv hy hu)

private lemma three_zeros (h : SplittingData D L R) (ha : ¬ Adverse (slice D 0) L R)
    {z : ℝ} (hxy : x < y) (hyz : y < z)
    (hx : ZeroAt (slice D 0) L R x) (hy : ZeroAt (slice D 0) L R y)
    (hz : ZeroAt (slice D 0) L R z)
    (hd : deriv (slice D 0) x = 0 ∨ deriv (slice D 0) y = 0 ∨ deriv (slice D 0) z = 0) :
    NearFour D L R := by
  obtain ⟨l,hxl,hly⟩ := exists_between hxy
  obtain ⟨u,hyu,huz⟩ := exists_between hyz
  have ix : x ∈ Ioo L l := ⟨hx.1.1,hxl⟩
  have iy : y ∈ Ioo l u := ⟨hly,hyu⟩
  have iz : z ∈ Ioo u R := ⟨huz,hz.1.2⟩
  by_cases dx : deriv (slice D 0) x = 0
  · have nx : Neutral (slice D 0) L R x := ⟨hx,dx⟩
    by_cases dy : deriv (slice D 0) y = 0
    · exact two_neutrals h ha hxy nx ⟨hy,dy⟩
    by_cases dz : deriv (slice D 0) z = 0
    · exact two_neutrals h ha (hxy.trans hyz) nx ⟨hz,dz⟩
    by_cases ht : Triple (slice D 0) L R x
    · exact triple_other h ht (upward ha ht) hy hxy.ne
    exact open_one h (n := 0) (k := 2) rfl le_rfl
      ((crosses_simple ⟨iy,hy.2⟩ dy).add (crosses_simple ⟨iz,hz.2⟩ dz))
      ix nx (double_deriv nx ht)
  have cx := crosses_simple ⟨ix,hx.2⟩ dx
  by_cases dy : deriv (slice D 0) y = 0
  · have ny : Neutral (slice D 0) L R y := ⟨hy,dy⟩
    by_cases dz : deriv (slice D 0) z = 0
    · exact two_neutrals h ha hyz ny ⟨hz,dz⟩
    by_cases ht : Triple (slice D 0) L R y
    · exact triple_other h ht (upward ha ht) hz hyz.ne
    exact open_one h rfl cx (crosses_simple ⟨iz,hz.2⟩ dz) iy ny (double_deriv ny ht)
  have nz : Neutral (slice D 0) L R z := ⟨hz,(hd.resolve_left dx).resolve_left dy⟩
  by_cases ht : Triple (slice D 0) L R z
  · exact triple_other h ht (upward ha ht) hy hyz.ne'
  exact open_one h (n := 2) (k := 0) rfl (cx.add (crosses_simple ⟨iy,hy.2⟩ dy))
    le_rfl iz nz (double_deriv nz ht)

/-- Lemma 5.14. Either the base displacement has a downward cubic
or a higher-order zero, or arbitrarily nearby parameters with nonnegative
first coordinate realize four distinct simple zeros. -/
theorem split (h : SplittingData D L R) :
    Adverse (slice D 0) L R ∨
      ∃ᶠ p : ℝ × ℝ in 𝓝 0, 0 ≤ p.1 ∧ FourSimple (slice D p) L R := by
  by_cases ha : Adverse (slice D 0) L R
  · exact Or.inl ha
  right
  rcases h.multiple with h₄|h₃|h₂|h₁|h₀
  · obtain ⟨x,y,z,w,hxy,hyz,hzw,hx,hy,hz,hw⟩ := h₄
    by_cases hd : deriv (slice D 0) x = 0 ∨ deriv (slice D 0) y = 0 ∨ deriv (slice D 0) z = 0
    · exact h.make_simple (three_zeros h ha hxy hyz hx hy hz hd)
    by_cases dw : deriv (slice D 0) w = 0
    · exact h.make_simple (three_zeros h ha hyz hzw hy hz hw (Or.inr (Or.inr dw)))
    push Not at hd
    apply frequently_iff.mpr
    intro U hU
    refine ⟨0,mem_of_mem_nhds hU,le_rfl,x,y,z,w,hxy,hyz,hzw,?_⟩
    intro r hr
    simp only [mem_insert_iff, mem_singleton_iff] at hr
    rcases hr with rfl|rfl|rfl|rfl
    · exact ⟨hx.1,hx.2,hd.1⟩
    · exact ⟨hy.1,hy.2,hd.2.1⟩
    · exact ⟨hz.1,hz.2,hd.2.2⟩
    · exact ⟨hw.1,hw.2,dw⟩
  · obtain ⟨x,y,z,hxy,hyz,hx,hy,hz,hd⟩ := h₃
    exact h.make_simple (three_zeros h ha hxy hyz hx hy hz hd)
  · obtain ⟨x,y,hxy,hx,hy⟩ := h₂
    exact h.make_simple (two_neutrals h ha hxy hx hy)
  · obtain ⟨x,y,hxy,hx,hy⟩ := h₁
    exact h.make_simple (triple_other h hx (upward ha hx) hy hxy)
  · obtain ⟨x,hx,he⟩ := h₀
    exact ((upward ha hx).ne' he).elim

end
end FourCycles.Restoration
