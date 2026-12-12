module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Retention of a finite selection of isolated zeros

Local return-map argument of Lemma 2.3. The sign of the parameter
variation is chosen once per nest, before specifying the family.
We count the two sides of each isolated zero individually. This
removes the need to calculate its analytic order.
-/

open Filter Set
open scoped Topology

namespace FourCycles.Retention

noncomputable section

/-- Local displacement in the section coordinate and the perturbation parameter. -/
abbrev Family := ℝ × ℝ → ℝ
abbrev slice (D : Family) (e : ℝ) (r : ℝ) := D (r,e)
def rate (D : Family) (x : ℝ) := fderiv ℝ D (x,0) (0,1)

private lemma inv_of_one (l : ℝ →L[ℝ] ℝ) (hl : l 1 ≠ 0) : l.IsInvertible := by
  refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (l 1) hl),?_⟩
  ext
  simp

variable {D : Family} {x : ℝ}

private lemma analytic_graph (hf : AnalyticAt ℝ D (x,0)) (hy : rate D x ≠ 0) :
    ∃ g : ℝ → ℝ, g x = 0 ∧ AnalyticAt ℝ g x ∧
      (∀ᶠ t in 𝓝 x, D (t, g t) = D (x,0)) ∧
      (∀ᶠ p in 𝓝 (x,0), D p = D (x,0) ↔ g p.1 = p.2) := by
  have I : ((fderiv ℝ D (x,0)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)).IsInvertible :=
    inv_of_one _ hy
  have hc := hf.contDiffAt (n := ⊤)
  exact ⟨_, hc.implicitFunction_apply_self (by simp) I,
    (hc.contDiffAt_implicitFunction (by simp) I).analyticAt,
    hc.eventually_apply_implicitFunction (by simp) I,
    hc.eventually_apply_eq_iff_implicitFunction (by simp) I⟩

private lemma derivative_isolated {g : ℝ → ℝ} (hg : AnalyticAt ℝ g x)
    (hi : ∀ᶠ y in 𝓝[≠] x, g y ≠ g x) : ∀ᶠ y in 𝓝[≠] x, deriv g y ≠ 0 := by
  rcases hg.deriv.eventually_eq_zero_or_eventually_ne_zero with he|he
  · have hc : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y :=
      (hg.contDiffAt (n := 1)).eventually (by simp) |>.mono fun y hy => hy.differentiableAt one_ne_zero
    obtain ⟨a,b,hx,hz⟩ := mem_nhds_iff_exists_Ioo_subset.mp (he.and hc)
    have hv : ∀ᶠ y in 𝓝[>] x, y ∈ Ioo x b := (nhdsGT_basis x).mem_of_mem hx.2
    obtain ⟨y,hy,hne⟩ := (hv.and (hi.filter_mono (nhdsGT_le_nhdsNE x))).exists
    have hD (z : ℝ) (h : z ∈ Icc x y) := (hz ⟨hx.1.trans_le h.1,h.2.trans_lt hy.2⟩).2
    obtain ⟨z,j,dh⟩ := exists_deriv_eq_slope g hy.1
      (fun z h => (hD z h).continuousAt.continuousWithinAt)
      (fun z h => (hD z (Ioo_subset_Icc_self h)).differentiableWithinAt)
    rw [(hz ⟨hx.1.trans j.1,j.2.trans hy.2⟩).1] at dh
    exact (div_ne_zero (sub_ne_zero.mpr hne) (sub_ne_zero.mpr hy.1.ne') dh.symm).elim
  · exact he

private lemma slice_deriv {e : ℝ} (hf : DifferentiableAt ℝ D (x,e)) :
    deriv (slice D e) x = fderiv ℝ D (x,e) (1,0) :=
  (hf.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x e))).deriv

/-- Near an isolated zero, if the parameter derivative is nonzero then all
nearby zeros at a nonzero parameter are simple. -/
theorem local_simple (hf : AnalyticAt ℝ D (x,0)) (hz : D (x,0) = 0)
    (hi : ∀ᶠ y in 𝓝[≠] x, D (y,0) ≠ 0) (hp : rate D x ≠ 0) :
    ∀ᶠ p in 𝓝 (x,0), D p = 0 → p.2 ≠ 0 → deriv (slice D p.2) p.1 ≠ 0 := by
  obtain ⟨g,hg,hga,h,huniq⟩ := analytic_graph hf hp
  have hiso : ∀ᶠ y in 𝓝[≠] x, g y ≠ g x := by
    filter_upwards [hi,h.filter_mono nhdsWithin_le_nhds] with y hy he hv
    rw [hv,hg,hz] at he
    exact hy he
  have hder : ∀ᶠ y in 𝓝 x, y ≠ x → deriv g y ≠ 0 := by
    simpa only [eventually_nhdsWithin_iff,mem_compl_iff,mem_singleton_iff] using derivative_isolated hga hiso
  have ht : ContinuousAt Prod.fst (x,(0 : ℝ)) := continuousAt_fst
  have hc := hf.contDiffAt (n := 1)
  have hv : ContinuousAt (fun p => fderiv ℝ D p (0,1)) (x,0) :=
    (hc.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  filter_upwards [huniq,ht.eventually hder,ht.eventually h.eventually_nhds,
    hc.eventually (by simp),hv.eventually_ne hp] with p he hd hh hc hv h₀ hp'
  obtain ⟨y,e⟩ := p
  have gy : g y = e := he.mp (h₀.trans hz.symm)
  have hn : deriv g y ≠ 0 := hd (by rintro rfl; exact hp' (gy.symm.trans hg))
  have dd := hc.differentiableAt one_ne_zero
  rw [slice_deriv dd]
  intro hh'
  have dg := (differentiableAt_of_deriv_ne_zero hn).hasDerivAt
  have d := dd.hasFDerivAt.comp_hasDerivAt_of_eq y ((hasDerivAt_id y).prodMk dg) (by rw [gy];rfl)
  have z := d.unique ((hasDerivAt_const y (D (x,0))).congr_of_eventuallyEq hh)
  have v : ((1,deriv g y) : ℝ × ℝ) = (1,0) + deriv g y • (0,1) := by ext <;> simp
  rw [v,map_add,map_smul,smul_eq_mul,hh',zero_add] at z
  exact mul_ne_zero hn hv z

/-- The neighborhood can be made as small as needed for counting
distinct orbits on different local sections. -/
structure Mark where
  f : ℝ → ℝ
  x : ℝ
  U : Set ℝ
  near : U ∈ 𝓝 x
  root : f x = 0
  isolated : ∀ᶠ y in 𝓝[≠] x, f y ≠ 0

/-- At a simple base zero the variation is unrestricted. -/
structure Varies (m : Mark) (D : Family) (positive : Bool) : Prop where
  analytic : AnalyticAt ℝ D (m.x,0)
  base : slice D 0 =ᶠ[𝓝 m.x] m.f
  sign : deriv m.f m.x = 0 → if positive then 0 < rate D m.x else rate D m.x < 0

def Simple (m : Mark) (D : Family) (e y : ℝ) : Prop :=
  y ∈ m.U ∧ slice D e y = 0 ∧ deriv (slice D e) y ≠ 0

private def side (right : Bool) (x : ℝ) := if right then Ioi x else Iio x

open Classical in
private def label (m : Mark) (right : Bool) : Bool :=
  if deriv m.f m.x ≠ 0 then right
  else if ∃ᶠ y in 𝓝[side right m.x] m.x, m.f y < 0 then true else false

private lemma sides {b c : Bool} {x y : ℝ} (hb : y ∈ side b x) (hc : y ∈ side c x) : b = c := by
  cases b <;> cases c <;> simp_all [side] <;> linarith

private lemma near_side {b : Bool} {x y z : ℝ} (hy : y ∈ side b x) (hz : z ∈ uIcc x y)
    (hne : z ≠ x) : z ∈ side b x := by
  cases b
  · change y < x at hy
    rw [uIcc_of_ge hy.le] at hz
    exact lt_of_le_of_ne hz.2 hne
  · change x < y at hy
    rw [uIcc_of_le hy.le] at hz
    exact lt_of_le_of_ne hz.1 hne.symm

variable {m : Mark} {σ : Bool}

private lemma Varies.isolated (v : Varies m D σ) :
    ∀ᶠ y in 𝓝[≠] m.x, D (y,0) ≠ 0 := by
  filter_upwards [v.base.filter_mono nhdsWithin_le_nhds, m.isolated] with y h hy
  exact h.trans_ne hy

private lemma Varies.persist (v : Varies m D σ) (hd : deriv m.f m.x ≠ 0) :
    ∀ᶠ e in 𝓝 (0 : ℝ), ∃ y, Simple m D e y := by
  have ha := v.analytic.contDiffAt (n := ⊤)
  have hc : ContDiffAt ℝ ⊤ (D ∘ Prod.swap) (0,m.x) :=
    ha.comp (0,m.x) (contDiffAt_snd.prodMk contDiffAt_fst)
  have hd' : fderiv ℝ D (m.x,0) (1,0) ≠ 0 := by
    rw [← slice_deriv v.analytic.differentiableAt, v.base.deriv_eq]
    exact hd
  have hy : fderiv ℝ (D ∘ Prod.swap) (0,m.x) (0,1) ≠ 0 := by
    have hu := (hasFDerivAt_snd (𝕜 := ℝ) (p := ((0:ℝ),m.x))).prodMk hasFDerivAt_fst
    have hw := v.analytic.differentiableAt.hasFDerivAt.comp ((0:ℝ),m.x) hu
    change HasFDerivAt (D ∘ Prod.swap) _ _ at hw
    rw [hw.fderiv]
    exact hd'
  have I := inv_of_one ((fderiv ℝ (D ∘ Prod.swap) (0,m.x)).comp
    (ContinuousLinearMap.inr ℝ ℝ ℝ)) hy
  let g := hc.implicitFunction (by simp) I
  have e₀ : g 0 = m.x := hc.implicitFunction_apply_self (by simp) I
  have hh : ContinuousAt g 0 := (hc.contDiffAt_implicitFunction (by simp) I).continuousAt
  have hr : Tendsto (fun e => (g e,e)) (𝓝 0) (𝓝 (m.x,0)) := by
    simpa only [id_eq,e₀] using (hh.prodMk continuousAt_id).tendsto
  have hv : ContinuousAt (fun p => fderiv ℝ D p (1,0)) (m.x,0) :=
    (ha.continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  filter_upwards [hc.eventually_apply_implicitFunction (by simp) I,
    hh.eventually (e₀.symm ▸ m.near),hr.eventually (ha.eventually (by simp)),
    hr.eventually (hv.eventually_ne hd')] with t he hut hf hder
  refine ⟨g t,hut,he.trans (v.base.self_of_nhds.trans m.root),?_⟩
  rwa [slice_deriv (hf.differentiableAt (by simp))]

private lemma side_filter (x : ℝ) (b : Bool) : 𝓝[side b x] x ≤ 𝓝[≠] x := by
  cases b
  · exact nhdsLT_le_nhdsNE x
  · exact nhdsGT_le_nhdsNE x

private lemma Varies.opposite (v : Varies m D σ) (h₀ : deriv m.f m.x = 0)
    {b : Bool} (hb : label m b = σ) :
    ∃ᶠ y in 𝓝[side b m.x] m.x, m.f y * rate D m.x < 0 := by
  classical
  have : (𝓝[side b m.x] m.x).NeBot := by cases b <;> simp [side] <;> infer_instance
  have hs := v.sign h₀
  rw [←hb] at hs
  by_cases hn : ∃ᶠ y in 𝓝[side b m.x] m.x, m.f y < 0
  · simp [label,h₀,hn] at hs
    exact hn.mono fun y hy => mul_neg_of_neg_of_pos hy hs
  · simp [label,h₀,hn] at hs
    have hp : ∀ᶠ y in 𝓝[side b m.x] m.x, 0 ≤ m.f y := by simpa using hn
    have hh := hp.and (m.isolated.filter_mono (side_filter m.x b))
    exact hh.frequently.mono fun y hy => mul_neg_of_pos_of_neg (lt_of_le_of_ne hy.1 hy.2.symm) hs

private lemma Varies.rate_ne (v : Varies m D σ) (h₀ : deriv m.f m.x = 0) : rate D m.x ≠ 0 := by
  have h := v.sign h₀
  cases σ
  · exact h.ne
  · exact h.ne'

private lemma Varies.center (v : Varies m D σ) (h₀ : deriv m.f m.x = 0) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < D (m.x,e) * rate D m.x := by
  have hh := (hasDerivAt_const (0:ℝ) m.x).prodMk (hasDerivAt_id _)
  have ht := v.analytic.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hh
  have hd : 0 < deriv (fun e => D (m.x,e) * rate D m.x) 0 := by
    rw [show deriv (fun e => D (m.x,e) * rate D m.x) 0 = rate D m.x * rate D m.x
      from (ht.mul_const _).deriv]
    exact mul_self_pos.mpr (v.rate_ne h₀)
  have hz : D (m.x,0) = 0 := v.base.self_of_nhds.trans m.root
  have he := eventually_nhdsWithin_sign_eq_of_deriv_pos hd (by simp [hz])
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with e he hp
  rw [← sign_eq_one_iff,he,sign_eq_one_iff,sub_pos]
  exact hp

private lemma Varies.open_side (v : Varies m D σ) (h₀ : deriv m.f m.x = 0)
    {b : Bool} (hb : label m b = σ) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), ∃ y, Simple m D e y ∧ y ∈ side b m.x := by
  have hz : D (m.x,0) = 0 := v.base.self_of_nhds.trans m.root
  have hc := (v.analytic.contDiffAt (n := 1)).eventually (by simp)
  have hs := local_simple v.analytic hz v.isolated (v.rate_ne h₀)
  obtain ⟨I,hI,J,hJ,hIJ⟩ := mem_nhds_prod_iff.mp (hc.and hs)
  obtain ⟨a,c,hx,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hI m.near)
  have hf := v.opposite h₀ hb
  have he : ∀ᶠ y in 𝓝 m.x, y ∈ Ioo a c := Ioo_mem_nhds hx.1 hx.2
  obtain ⟨y,hv,⟨hy,hbase⟩,hy'⟩ := (hf.and_eventually
    ((he.and v.base).filter_mono nhdsWithin_le_nhds |>.and self_mem_nhdsWithin)).exists
  have hcont : ContinuousAt (fun e => D (y,e) * rate D m.x) 0 :=
    ((hIJ (show (y,(0:ℝ)) ∈ I ×ˢ J from ⟨(hi hy).1,mem_of_mem_nhds hJ⟩)).1.continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).mul continuousAt_const
  have hneg := hcont.eventually_lt_const (hbase.symm ▸ hv)
  filter_upwards [hneg.filter_mono nhdsWithin_le_nhds,v.center h₀,nhdsWithin_le_nhds hJ,
    self_mem_nhdsWithin] with e hn hp he he₀
  let f := fun z => D (z,e) * rate D m.x
  have hl (z : ℝ) (hz : z ∈ uIcc m.x y) : z ∈ I ∩ m.U :=
    hi (ordConnected_Ioo.uIcc_subset hx hy hz)
  have hg (z : ℝ) (hz : z ∈ uIcc m.x y) := hIJ (show (z,e) ∈ I ×ˢ J from ⟨(hl z hz).1,he⟩)
  have hd : ContinuousOn f (uIcc m.x y) := by
    intro z hz
    have ha : ContinuousAt (fun z => (z,e)) z := continuousAt_id.prodMk continuousAt_const
    exact (((hg z hz).1.continuousAt.comp_of_eq ha rfl).mul continuousAt_const).continuousWithinAt
  have hsign : 0 ∈ uIcc (f m.x) (f y) := mem_uIcc_of_ge hn.le hp.le
  obtain ⟨z,hz,heq⟩ := intermediate_value_uIcc hd hsign
  have hn : z ≠ m.x := fun h => hp.ne' (by rw [h] at heq; exact heq)
  have hv := (mul_eq_zero.mp heq).resolve_right (v.rate_ne h₀)
  exact ⟨z,⟨(hl z hz).2,hv,(hg z hz).2 hv he₀.ne'⟩,near_side hy' hz hn⟩

variable {ι : Type*} [Fintype ι]

private abbrev Slot (M : ι → Mark) (σ : Bool) :=
  {p : ι × Bool // label (M p.1) p.2 = σ}

private lemma majority (M : ι → Mark) : ∃ σ, Nonempty (ι ↪ Slot M σ) := by
  classical
  by_cases h : Fintype.card ι ≤ Fintype.card (Slot M true)
  · exact ⟨true,Function.Embedding.nonempty_of_card_le h⟩
  have he := Fintype.card_subtype_compl (fun p : ι × Bool => label (M p.1) p.2 = true)
  have hg : Fintype.card (Slot M false) =
      Fintype.card (ι × Bool) - Fintype.card (Slot M true) := by
    simpa only [Bool.not_eq_true, Slot] using he
  rw [Fintype.card_prod, Fintype.card_bool] at hg
  exact ⟨false,Function.Embedding.nonempty_of_card_le (by omega)⟩

/-- A selection in disjoint section neighborhoods, counted without multiplicity. -/
def Retains (M : ι → Mark) (D : ι → Family) (e : ℝ) : Prop :=
  ∃ u : ι ↪ ι × ℝ, ∀ i, Simple (M (u i).1) (D (u i).1) e (u i).2

/-- Scalar one-nest retention. The local neighborhoods are arbitrary.
The direction sign is selected before specifying the analytic family. -/
theorem one_nest (M : ι → Mark) :
    ∃ σ : Bool, ∀ D : ι → Family, (∀ i, Varies (M i) (D i) σ) →
      ∀ᶠ e in 𝓝[>] (0 : ℝ), Retains M D e := by
  classical
  obtain ⟨σ,⟨index⟩⟩ := majority M
  refine ⟨σ,?_⟩
  intro D hD
  have each (s : Slot M σ) : ∀ᶠ e in 𝓝[>] (0 : ℝ),
      ∃ y, Simple (M s.1.1) (D s.1.1) e y ∧
        (deriv (M s.1.1).f (M s.1.1).x = 0 → y ∈ side s.1.2 (M s.1.1).x) := by
    obtain ⟨⟨i,b⟩,hs⟩ := s
    by_cases hd : deriv (M i).f (M i).x = 0
    · filter_upwards [(hD i).open_side hd hs] with e he
      obtain ⟨y,hy,hb⟩ := he
      exact ⟨y,hy,fun _ => hb⟩
    · filter_upwards [((hD i).persist hd).filter_mono nhdsWithin_le_nhds] with e he
      obtain ⟨y,hy⟩ := he
      exact ⟨y,hy,fun h => (hd h).elim⟩
  filter_upwards [eventually_all.mpr each] with e he
  choose y hy hf using he
  let u : Slot M σ → ι × ℝ := fun s => (s.1.1,y s)
  have hu : Function.Injective u := by
    rintro ⟨⟨i,b⟩,hb⟩ ⟨⟨j,c⟩,hc⟩ he
    have eq : i = j := congrArg Prod.fst he
    subst j
    have hyc : y ⟨(i,b),hb⟩ = y ⟨(i,c),hc⟩ := congrArg Prod.snd he
    have eq : b = c := by
      by_cases hd : deriv (M i).f (M i).x = 0
      · exact sides (hyc ▸ hf ⟨(i,b),hb⟩ hd) (hf ⟨(i,c),hc⟩ hd)
      · simpa only [label,ite_eq_left hd] using hb.trans hc.symm
    subst c
    rfl
  exact ⟨index.trans ⟨u,hu⟩,fun i => hy (index i)⟩

/-- Both signed counts hold for the same positive parameter. -/
theorem two_nests {κ : Type*} [Fintype κ] (M : ι → Mark) (N : κ → Mark) :
    ∃ σ τ : Bool, ∀ (D : ι → Family) (G : κ → Family),
      (∀ i, Varies (M i) (D i) σ) → (∀ i, Varies (N i) (G i) τ) →
      ∀ᶠ e in 𝓝[>] (0 : ℝ), Retains M D e ∧ Retains N G e := by
  obtain ⟨σ,hσ⟩ := one_nest M
  obtain ⟨τ,hτ⟩ := one_nest N
  exact ⟨σ,τ,fun D G hD hG => (hσ D hD).and (hτ G hG)⟩

omit [Fintype ι] in
/-- To count physical orbits the section assignment must not identify
two different simple roots in the chosen neighborhoods. -/
theorem Retains.embeds {α : Type*} {M : ι → Mark} {D : ι → Family} {e : ℝ}
    (h : Retains M D e)
    (assign : {p : ι × ℝ // Simple (M p.1) (D p.1) e p.2} ↪ α) :
    Nonempty (ι ↪ α) := by
  obtain ⟨u,hu⟩ := h
  let v : ι ↪ {p : ι × ℝ // Simple (M p.1) (D p.1) e p.2} :=
    ⟨fun i => ⟨u i,hu i⟩,fun i j h => u.injective (congrArg Subtype.val h)⟩
  exact ⟨v.trans assign⟩

end
end FourCycles.Retention
