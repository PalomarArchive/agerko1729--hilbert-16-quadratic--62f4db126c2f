module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# The signed kinetic-energy multiplier

Lemma 3.3. The integrals run in the order of passage, so the
same formulas apply to negative time. The exceptional times may include
any countable set, provided the variation is continuous across them.
-/

open Filter Set MeasureTheory
open scoped Topology

namespace FourCycles.Flight

/-- Integrate the determinant equation by an integrating factor, allowing a
countable set of joins. -/
theorem linear_damping {F Y : ℝ → ℝ} {s₀ s₁ : ℝ} {S : Set ℝ} (hS : S.Countable)
    (hf : ContinuousOn F (uIcc s₀ s₁)) (hy : ContinuousOn Y (uIcc s₀ s₁))
    (hd : ∀ s ∈ Ioo (min s₀ s₁) (max s₀ s₁) \ S, HasDerivAt Y (-F s * Y s) s) :
    Y s₁ = Real.exp (-(∫ s in s₀..s₁, F s)) * Y s₀ := by
  let E := fun s => Real.exp (∫ z in s₀..s, F z)
  have hint : IntervalIntegrable F volume s₀ s₁ := hf.intervalIntegrable
  have hc : ContinuousOn E (uIcc s₀ s₁) :=
    (intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc).rexp
  have hh : ∀ s ∈ Ioo (min s₀ s₁) (max s₀ s₁) \ S, HasDerivAt (E * Y) 0 s := by
    intro s hs
    have hsub : Ioo (min s₀ s₁) (max s₀ s₁) ⊆ uIcc s₀ s₁ := Ioo_subset_Icc_self
    have hnhds := mem_of_superset (isOpen_Ioo.mem_nhds hs.1) hsub
    have hds : HasDerivAt E (E s * F s) s :=
      (intervalIntegral.integral_hasDerivAt_right
        (hint.mono_set (uIcc_subset_uIcc_left (hsub hs.1)))
        ((hf.mono hsub).stronglyMeasurableAtFilter isOpen_Ioo s hs.1)
        (hf.continuousAt hnhds)).exp
    convert! hds.mul (hd s hs) using 1
    ring
  have hconst := integral_eq_of_hasDerivAt_off_countable (E * Y) (fun _ => 0)
    hS (hc.mul hy) hh intervalIntegrable_const
  have hmul : Real.exp (∫ z in s₀..s₁, F z) * Y s₁ = Y s₀ := by
    simpa [E, sub_eq_zero] using hconst.symm
  rw [Real.exp_neg, ← hmul, ← mul_assoc, inv_mul_cancel₀ (Real.exp_ne_zero _), one_mul]

/-- Two columns satisfying the same planar variational equation have
Wronskian derivative given by the trace, here minus the damping. -/
theorem wronskian_deriv {v a z u : ℝ → ℝ} {s F B : ℝ}
    (hv : HasDerivAt v (a s) s) (ha : HasDerivAt a (B * v s - F * a s) s)
    (hz : HasDerivAt z (u s) s) (hu : HasDerivAt u (B * z s - F * u s) s) :
    HasDerivAt (v * u - a * z) (-F * (v s * u s - a s * z s)) s := by
  convert! (hv.mul hu).sub (ha.mul hz) using 1
  ring

/-- A family is parameterized by launch energy in the first coordinate.
The second coordinate is elapsed time. -/
abbrev Family := ℝ × ℝ → ℝ

noncomputable def variation (u : Family) (E s : ℝ) : ℝ := fderiv ℝ u (E, s) (1, 0)
noncomputable def rate (u : Family) (E s : ℝ) : ℝ := fderiv ℝ u (E, s) (0, 1)

/-- Launch derivative at fixed elapsed time. -/
theorem energy_dir {u : Family} {E s : ℝ} (hd : DifferentiableAt ℝ u (E, s)) :
    HasDerivAt (fun w => u (w, s)) (variation u E s) E :=
  hd.hasFDerivAt.comp_hasDerivAt E ((hasDerivAt_id E).prodMk (hasDerivAt_const E s))

/-- Time derivative at fixed launch. -/
theorem time_dir {u : Family} {E s : ℝ} (hd : DifferentiableAt ℝ u (E, s)) :
    HasDerivAt (fun t => u (E, t)) (rate u E s) s :=
  hd.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_const s E).prodMk (hasDerivAt_id s))

/-- To differentiate the launch variation in time, only the time derivative
of the family needs to be `C¹`. Integrate over a small time interval and
differentiate under the integral in the launch parameter. -/
theorem mixed_rate {u r : Family} {E s : ℝ}
    (hu : ContDiffAt ℝ 1 u (E, s)) (hr : ContDiffAt ℝ 1 r (E, s))
    (heq : ∀ᶠ z in 𝓝 (E, s), rate u z.1 z.2 = r z) :
    HasDerivAt (variation u E) (variation r E s) s := by
  let B := ‖variation r E s‖ + 1
  have hvar {z : ℝ × ℝ} (h : ContDiffAt ℝ 1 r z) :
      ContinuousAt (fun z => variation r z.1 z.2) z :=
    (h.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  have hb : ∀ᶠ z in 𝓝 (E, s), ‖variation r z.1 z.2‖ < B :=
    (hvar hr).norm.eventually_lt continuousAt_const (lt_add_one _)
  have hnear := (hu.eventually (by simp)).and ((hr.eventually (by simp)).and (heq.and hb))
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hnear
  obtain ⟨l, b, hs, hv⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  have hE : E ∈ U := mem_of_mem_nhds hU
  have hparams (w : ℝ) (hw : w ∈ U) (t : ℝ) (ht : t ∈ Ioo l b) :
      ContDiffAt ℝ 1 u (w, t) ∧ ContDiffAt ℝ 1 r (w, t) ∧
        rate u w t = r (w, t) ∧ ‖variation r w t‖ < B :=
    hUV ⟨hw, hv ht⟩
  have hcont (w : ℝ) (hw : w ∈ U) : ContinuousOn (fun t => r (w, t)) (Ioo l b) := by
    intro t ht
    exact ((hparams w hw t ht).2.1.continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hc' : ContinuousOn (variation r E) (Ioo l b) := by
    intro t ht
    exact ((hvar (hparams E hE t ht).2.1).comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hident : variation u E =ᶠ[𝓝 s] (fun t => (∫ z in s..t, variation r E z) + variation u E s) := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    have hsub : uIcc s t ⊆ Ioo l b := ordConnected_Ioo.uIcc_subset hs ht
    have hder : HasDerivAt (fun w => ∫ z in s..t, r (w, z)) (∫ z in s..t, variation r E z) E := by
      refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun w z => r (w, z)) (F' := variation r) (bound := fun _ => B) hU
        ?_ ((hcont E hE).mono hsub).intervalIntegrable ?_ ?_ intervalIntegrable_const ?_).2
      · filter_upwards [hU] with w hw
        exact (intervalIntegrable_iff.mp ((hcont w hw).mono hsub).intervalIntegrable).1
      · exact (intervalIntegrable_iff.mp (hc'.mono hsub).intervalIntegrable).1
      · exact Eventually.of_forall fun z hz w hw =>
          (hparams w hw z (hsub (uIoc_subset_uIcc hz))).2.2.2.le
      · exact Eventually.of_forall fun z hz w hw =>
          energy_dir ((hparams w hw z (hsub (uIoc_subset_uIcc hz))).2.1.differentiableAt one_ne_zero)
    have hfun : (fun w => u (w, t) - u (w, s)) =ᶠ[𝓝 E] (fun w => ∫ z in s..t, r (w, z)) := by
      filter_upwards [hU] with w hw
      symm
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun z => u (w, z)) ?_
        ((hcont w hw).mono hsub).intervalIntegrable
      intro z hz
      obtain ⟨huz, _, he, _⟩ := hparams w hw z (hsub hz)
      rw [← he]
      exact time_dir (huz.differentiableAt one_ne_zero)
    have hdu := (energy_dir ((hparams E hE t ht).1.differentiableAt one_ne_zero)).sub
      (energy_dir (hu.differentiableAt one_ne_zero))
    exact sub_eq_iff_eq_add.mp (hdu.unique (hder.congr_of_eventuallyEq hfun))
  have hd := intervalIntegral.integral_hasDerivAt_right
    (show IntervalIntegrable (variation r E) volume s s from IntervalIntegrable.refl)
    (hc'.stronglyMeasurableAtFilter isOpen_Ioo s hs) (hc'.continuousAt (isOpen_Ioo.mem_nhds hs))
  exact (hd.add_const _).congr_of_eventuallyEq hident

/-- Chain rule at a time depending on the launch parameter. -/
theorem event_deriv {u : Family} {τ : ℝ → ℝ} {E : ℝ}
    (hu : DifferentiableAt ℝ u (E, τ E)) (ht : DifferentiableAt ℝ τ E) :
    HasDerivAt (fun w => u (w, τ w)) (variation u E (τ E) + deriv τ E * rate u E (τ E)) E := by
  have hh := hu.hasFDerivAt.comp_hasDerivAt E ((hasDerivAt_id E).prodMk ht.hasDerivAt)
  have heq : ((1, deriv τ E) : ℝ × ℝ) = (1, 0) + deriv τ E • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  rw [heq, map_add, map_smul, smul_eq_mul] at hh
  exact hh

/-- The change in kinetic energy for a variation at fixed position. -/
noncomputable def wronskian (x v : Family) (E s : ℝ) : ℝ :=
  v (E, s) * variation v E s - rate v E s * variation x E s

/-- Terminal and initial events may both have varying times. -/
noncomputable def kinetic (v : Family) (τ : ℝ → ℝ) (w : ℝ) : ℝ :=
  (v (w, τ w))^2 / 2

/-- At a position section, the correction for varying time cancels from
the determinant. This applies to either velocity sign. -/
theorem kinetic_at_event {x v : Family} {τ : ℝ → ℝ} {E : ℝ}
    (hx : DifferentiableAt ℝ x (E, τ E)) (hv : DifferentiableAt ℝ v (E, τ E))
    (ht : DifferentiableAt ℝ τ E) (hvel : rate x E (τ E) = v (E, τ E))
    (hsec : ∀ᶠ w in 𝓝 E, x (w, τ w) = x (E, τ E)) :
    HasDerivAt (kinetic v τ) (wronskian x v E (τ E)) E := by
  have hc : HasDerivAt (fun w => x (w, τ w)) 0 E :=
    (hasDerivAt_const E (x (E, τ E))).congr_of_eventuallyEq hsec
  have hh := (event_deriv hx ht).unique hc
  rw [hvel] at hh
  have he := ((event_deriv hv ht).pow 2).div_const 2
  unfold kinetic wronskian
  convert! he using 1
  linear_combination -(rate v E (τ E)) * hh

/-- Position-direction term in the linearization of the acceleration. -/
noncomputable def accSlope (f g : ℝ → ℝ) (x v : ℝ) : ℝ :=
  -deriv f x * v - deriv g x

private theorem acceleration_deriv {f g x v : ℝ → ℝ} {s u a : ℝ}
    (hx : HasDerivAt x u s) (hv : HasDerivAt v a s)
    (hf : DifferentiableAt ℝ f (x s)) (hg : DifferentiableAt ℝ g (x s)) :
    HasDerivAt (fun t => -f (x t) * v t - g (x t))
      (accSlope f g (x s) (v s) * u - f (x s) * a) s := by
  have hh := ((hf.hasDerivAt.comp s hx).neg.mul hv).sub (hg.hasDerivAt.comp s hx)
  change HasDerivAt (fun t => -f (x t) * v t - g (x t)) _ s at hh
  convert! hh using 1
  simp only [accSlope, Function.comp_apply, Pi.neg_apply]
  ring

/-- The undivided Liénard equation, with signed damping. -/
def Motion (f g : ℝ → ℝ) (x v : Family) (z : ℝ × ℝ) : Prop :=
  rate x z.1 z.2 = v z ∧ rate v z.1 z.2 = -f (x z) * v z - g (x z)

/-- Differentiate the motion at fixed elapsed time. -/
theorem smooth_variation {f g : ℝ → ℝ} {x v : Family} {E s : ℝ}
    (hx : ContDiffAt ℝ 1 x (E, s)) (hv : ContDiffAt ℝ 1 v (E, s))
    (hf : ContDiffAt ℝ 1 f (x (E, s))) (hg : ContDiffAt ℝ 1 g (x (E, s)))
    (hm : ∀ᶠ z in 𝓝 (E, s), Motion f g x v z) :
    HasDerivAt (variation x E) (variation v E s) s ∧
      HasDerivAt (variation v E)
        (accSlope f g (x (E, s)) (v (E, s)) * variation x E s -
          f (x (E, s)) * variation v E s) s := by
  let a := fun z => -f (x z) * v z - g (x z)
  have ha : ContDiffAt ℝ 1 a (E, s) := ((hf.comp _ hx).neg.mul hv).sub (hg.comp _ hx)
  have hda := acceleration_deriv (energy_dir (hx.differentiableAt one_ne_zero))
    (energy_dir (hv.differentiableAt one_ne_zero)) (hf.differentiableAt one_ne_zero)
    (hg.differentiableAt one_ne_zero)
  have he := (energy_dir (ha.differentiableAt one_ne_zero)).unique hda
  rw [← he]
  exact ⟨mixed_rate hx hv (hm.mono fun _ h => h.1),
    mixed_rate hv ha (hm.mono fun _ h => h.2)⟩

/-- Regularity of a given family of solutions along the arc. The variation
equation is required away from a countable set of join times. -/
structure VariationalArc (f g : ℝ → ℝ) (x v : Family) (E s₀ s₁ : ℝ) : Prop where
  posDiff : ∀ s ∈ uIcc s₀ s₁, DifferentiableAt ℝ x (E, s)
  velDiff : ∀ s ∈ uIcc s₀ s₁, DifferentiableAt ℝ v (E, s)
  ode : ∀ s ∈ uIcc s₀ s₁, Motion f g x v (E, s)
  damping : ContinuousOn (fun s => f (x (E, s))) (uIcc s₀ s₁)
  wronskianCont : ContinuousOn (wronskian x v E) (uIcc s₀ s₁)
  offJoins : ∃ S : Set ℝ, S.Countable ∧ ∀ s ∈ Ioo (min s₀ s₁) (max s₀ s₁) \ S,
    DifferentiableAt ℝ f (x (E, s)) ∧ DifferentiableAt ℝ g (x (E, s)) ∧
    HasDerivAt (variation x E) (variation v E s) s ∧
    HasDerivAt (variation v E)
      (accSlope f g (x (E, s)) (v (E, s)) * variation x E s -
        f (x (E, s)) * variation v E s) s

/-- The determinant is multiplied by the exponential of the signed divergence
integral. No division by speed or damping is used. -/
theorem VariationalArc.wronskian_eq {f g : ℝ → ℝ} {x v : Family} {E s₀ s₁ : ℝ}
    (H : VariationalArc f g x v E s₀ s₁) :
    wronskian x v E s₁ = Real.exp (-(∫ s in s₀..s₁, f (x (E, s)))) * wronskian x v E s₀ := by
  obtain ⟨S, hS, hd⟩ := H.offJoins
  refine linear_damping hS H.damping H.wronskianCont ?_
  intro s hs
  have hs' : s ∈ uIcc s₀ s₁ := Ioo_subset_Icc_self hs.1
  have hnear : ∀ᶠ t in 𝓝 s, Motion f g x v (E, t) := by
    filter_upwards [isOpen_Ioo.mem_nhds hs.1] with t ht
    exact H.ode t (Ioo_subset_Icc_self ht)
  obtain ⟨hf, hg, hxv, hvv⟩ := hd s hs
  have dx := time_dir (H.posDiff s hs')
  rw [(H.ode s hs').1] at dx
  have dv := time_dir (H.velDiff s hs')
  have da := (acceleration_deriv dx dv hf hg).congr_of_eventuallyEq
    (show rate v E =ᶠ[𝓝 s] _ from hnear.mono fun _ h => h.2)
  exact wronskian_deriv dv da hxv hvv

/-- Lemma 3.3, for a given variational arc and differentiable times of
arrival at the two fixed position sections. The first coordinate of the
family is its kinetic energy on the incoming section. -/
theorem VariationalArc.multiplier {f g σ τ M : ℝ → ℝ} {x v : Family} {E : ℝ}
    (H : VariationalArc f g x v E (σ E) (τ E))
    (hσ : DifferentiableAt ℝ σ E) (hτ : DifferentiableAt ℝ τ E)
    (hin : ∀ᶠ w in 𝓝 E, x (w, σ w) = x (E, σ E))
    (hout : ∀ᶠ w in 𝓝 E, x (w, τ w) = x (E, τ E))
    (hE : kinetic v σ =ᶠ[𝓝 E] id) (hM : M =ᶠ[𝓝 E] kinetic v τ) :
    HasDerivAt M (Real.exp (-(∫ s in σ E..τ E, f (x (E, s))))) E := by
  have h₀ := kinetic_at_event (H.posDiff _ left_mem_uIcc) (H.velDiff _ left_mem_uIcc)
    hσ (H.ode _ left_mem_uIcc).1 hin
  have h₁ := kinetic_at_event (H.posDiff _ right_mem_uIcc) (H.velDiff _ right_mem_uIcc)
    hτ (H.ode _ right_mem_uIcc).1 hout
  have hn := h₀.unique ((hasDerivAt_id E).congr_of_eventuallyEq hE)
  rw [H.wronskian_eq, hn, mul_one] at h₁
  exact h₁.congr_of_eventuallyEq hM

/-- Sufficient hypotheses for a variational arc. The family is jointly
`C¹` on the arc and the force and damping are `C¹` away from the joins. -/
theorem variationalArc_of_smooth {f g : ℝ → ℝ} {x v : Family} {E s₀ s₁ : ℝ}
    (h₁ : ∀ s ∈ uIcc s₀ s₁, ContDiffAt ℝ 1 x (E, s) ∧ ContDiffAt ℝ 1 v (E, s))
    (hode : ∀ s ∈ uIcc s₀ s₁, ∀ᶠ z in 𝓝 (E, s), Motion f g x v z)
    (hf : ∀ s ∈ uIcc s₀ s₁, ContinuousAt f (x (E, s))) {S : Set ℝ} (hS : S.Countable)
    (h₂ : ∀ s ∈ Ioo (min s₀ s₁) (max s₀ s₁) \ S,
      ContDiffAt ℝ 1 f (x (E, s)) ∧ ContDiffAt ℝ 1 g (x (E, s))) :
    VariationalArc f g x v E s₀ s₁ := by
  refine ⟨fun s hs => (h₁ s hs).1.differentiableAt one_ne_zero,
    fun s hs => (h₁ s hs).2.differentiableAt one_ne_zero, fun s hs => (hode s hs).self_of_nhds,
    ?_, ?_, S, hS, ?_⟩
  · intro s hs
    exact (((hf s hs).comp (h₁ s hs).1.continuousAt).comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  · intro s hs
    obtain ⟨hx, hv⟩ := h₁ s hs
    have hc : ContinuousAt (fun t => (E, t)) s := continuousAt_const.prodMk continuousAt_id
    have dx := (hx.continuousAt_fderiv one_ne_zero).comp hc
    have dv := (hv.continuousAt_fderiv one_ne_zero).comp hc
    exact (((hv.continuousAt.comp hc).mul (dv.clm_apply continuousAt_const)).sub
      ((dv.clm_apply continuousAt_const).mul (dx.clm_apply continuousAt_const))).continuousWithinAt
  · intro s hs
    obtain ⟨hf', hg⟩ := h₂ s hs
    have hseg : s ∈ uIcc s₀ s₁ := Ioo_subset_Icc_self hs.1
    obtain ⟨hx, hv⟩ := h₁ s hseg
    exact ⟨hf'.differentiableAt one_ne_zero, hg.differentiableAt one_ne_zero,
      smooth_variation hx hv hf' hg (hode s hseg)⟩

/-- Transversality gives a local time of passage, unique as a germ and as
smooth as the position family. -/
theorem transverse_event {x : Family} {E t : ℝ} {n : WithTop ℕ∞}
    (hx : ContDiffAt ℝ n x (E, t)) (hn : n ≠ 0) (ht : rate x E t ≠ 0) :
    ∃ τ : ℝ → ℝ, τ E = t ∧ ContDiffAt ℝ n τ E ∧
      (∀ᶠ w in 𝓝 E, x (w, τ w) = x (E, t)) ∧
      (∀ᶠ z in 𝓝 (E, t), x z = x (E, t) ↔ τ z.1 = z.2) := by
  have hi : (fderiv ℝ x (E, t) ∘L .inr ℝ ℝ ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ ht), ?_⟩
    ext
    simp [rate]
  exact ⟨hx.implicitFunction hn hi, hx.implicitFunction_apply_self hn hi,
    hx.contDiffAt_implicitFunction hn hi, hx.eventually_apply_implicitFunction hn hi,
    hx.eventually_apply_eq_iff_implicitFunction hn hi⟩

/-- For a given family, no choice of outgoing time is needed. Construct
it near a transverse hit and differentiate its terminal energy. -/
theorem VariationalArc.transverse_multiplier {f g : ℝ → ℝ} {x v : Family} {E s₀ s₁ : ℝ}
    (H : VariationalArc f g x v E s₀ s₁) (hx : ContDiffAt ℝ 1 x (E, s₁))
    (hin : ∀ᶠ w in 𝓝 E, x (w, s₀) = x (E, s₀))
    (hE : kinetic v (fun _ => s₀) =ᶠ[𝓝 E] id) (hout : v (E, s₁) ≠ 0) :
    ∃ τ : ℝ → ℝ, τ E = s₁ ∧ ContDiffAt ℝ 1 τ E ∧
      (∀ᶠ w in 𝓝 E, x (w, τ w) = x (E, s₁)) ∧
      HasDerivAt (kinetic v τ) (Real.exp (-(∫ s in s₀..s₁, f (x (E, s))))) E := by
  have ht : rate x E s₁ ≠ 0 := (H.ode s₁ right_mem_uIcc).1.symm ▸ hout
  obtain ⟨τ, he, hc, hs, _⟩ := transverse_event hx one_ne_zero ht
  refine ⟨τ, he, hc, hs, ?_⟩
  subst s₁
  exact H.multiplier (differentiableAt_const _) (hc.differentiableAt one_ne_zero)
    hin hs hE (EventuallyEq.rfl)

/-- Every hit of a specified position is isolated if it is either
transverse or an ordinary turn. The latter case uses Rolle's theorem. -/
theorem finite_hits {x v : ℝ → ℝ} {s₀ s₁ p : ℝ}
    (hx : ∀ s ∈ uIcc s₀ s₁, HasDerivAt x (v s) s)
    (hv : ∀ s ∈ uIcc s₀ s₁, x s = p → v s = 0 → ∃ a ≠ 0, HasDerivAt v a s) :
    (uIcc s₀ s₁ ∩ x ⁻¹' {p}).Finite := by
  have hc : ContinuousOn x (uIcc s₀ s₁) :=
    fun s hs => (hx s hs).continuousAt.continuousWithinAt
  apply (isCompact_uIcc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isCompact_uIcc.isClosed isClosed_singleton) inter_subset_left).finite
  apply isDiscrete_iff_nhdsNE.mpr
  intro s hs
  apply inf_principal_eq_bot.mpr
  change ∀ᶠ t in 𝓝[≠] s, t ∉ uIcc s₀ s₁ ∩ x ⁻¹' {p}
  by_cases h : v s = 0
  · obtain ⟨a, ha, hda⟩ := hv s hs.1 hs.2 h
    have hn := eventually_nhdsWithin_iff.mp (hda.eventually_ne (c := 0) ha)
    obtain ⟨l, b, hsb, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp hn
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [isOpen_Ioo.mem_nhds hsb] with t htb hts ht
    have hxy : x t = x s := (show x t = p from ht.2).trans (show x s = p from hs.2).symm
    have hsub := ordConnected_uIcc.uIcc_subset hs.1 ht.1
    have hsub' := ordConnected_Ioo.uIcc_subset hsb htb
    rcases lt_or_gt_of_ne (show t ≠ s from hts) with hlt | hgt
    · rw [uIcc_of_ge hlt.le] at hsub hsub'
      obtain ⟨c, hi, hz⟩ := exists_hasDerivAt_eq_zero hlt (hc.mono hsub) hxy
        (fun z hz => hx z (hsub (Ioo_subset_Icc_self hz)))
      exact hab (hsub' (Ioo_subset_Icc_self hi)) hi.2.ne hz
    · rw [uIcc_of_le hgt.le] at hsub hsub'
      obtain ⟨c, hi, hz⟩ := exists_hasDerivAt_eq_zero hgt (hc.mono hsub) hxy.symm
        (fun z hz => hx z (hsub (Ioo_subset_Icc_self hz)))
      exact hab (hsub' (Ioo_subset_Icc_self hi)) hi.1.ne' hz
  · filter_upwards [(hx s hs.1).eventually_ne (c := p) h] with t ht htp
    exact ht htp.2

/-- Convert exceptional positions of the force and damping to a finite
exceptional set of times. The trajectory must avoid equilibria. -/
theorem variationalArc_of_piecewise {f g : ℝ → ℝ} {x v : Family} {E s₀ s₁ : ℝ}
    (h₁ : ∀ s ∈ uIcc s₀ s₁, ContDiffAt ℝ 1 x (E, s) ∧ ContDiffAt ℝ 1 v (E, s))
    (hode : ∀ s ∈ uIcc s₀ s₁, ∀ᶠ z in 𝓝 (E, s), Motion f g x v z)
    (hf : ∀ s ∈ uIcc s₀ s₁, ContinuousAt f (x (E, s)))
    (hreg : ∀ s ∈ uIcc s₀ s₁, v (E, s) = 0 → g (x (E, s)) ≠ 0)
    {J : Set ℝ} (hJ : J.Finite)
    (hfg : ∀ s ∈ uIcc s₀ s₁, x (E, s) ∉ J →
      ContDiffAt ℝ 1 f (x (E, s)) ∧ ContDiffAt ℝ 1 g (x (E, s))) :
    VariationalArc f g x v E s₀ s₁ := by
  let hit := fun p => uIcc s₀ s₁ ∩ (fun s => x (E, s)) ⁻¹' {p}
  have hh : ∀ p ∈ J, (hit p).Finite := by
    intro p _
    apply finite_hits (v := fun s => v (E, s))
    · intro s hs
      rw [← (hode s hs).self_of_nhds.1]
      exact time_dir ((h₁ s hs).1.differentiableAt one_ne_zero)
    · intro s hs _ hz
      refine ⟨rate v E s, ?_, time_dir ((h₁ s hs).2.differentiableAt one_ne_zero)⟩
      rw [(hode s hs).self_of_nhds.2, hz, mul_zero, zero_sub]
      exact neg_ne_zero.mpr (hreg s hs hz)
  apply variationalArc_of_smooth h₁ hode hf (hJ.biUnion hh).countable
  intro s hs
  have hseg : s ∈ uIcc s₀ s₁ := Ioo_subset_Icc_self hs.1
  apply hfg s hseg
  intro h
  exact hs.2 (mem_iUnion₂.mpr ⟨x (E, s), h, hseg, rfl⟩)

/-- The multiplier identity of Lemma 3.3 for unit damping. -/
theorem unit_multiplier_germ {x v : Family} {g M τ : ℝ → ℝ} {E : ℝ}
    (h : ∀ᶠ w in 𝓝 E, VariationalArc (fun _ => 1) g x v w 0 (τ w) ∧ DifferentiableAt ℝ τ w)
    (hi : ∀ᶠ w in 𝓝 E, x (w, 0) = x (E, 0))
    (ho : ∀ᶠ w in 𝓝 E, x (w, τ w) = x (E, τ E))
    (hE : kinetic v (fun _ => 0) =ᶠ[𝓝 E] id) (hM : M =ᶠ[𝓝 E] kinetic v τ) :
    deriv M =ᶠ[𝓝 E] fun w => Real.exp (-τ w) := by
  filter_upwards [h, eventually_eventually_nhds.mpr hi, eventually_eventually_nhds.mpr ho,
    hE.eventuallyEq_nhds, hM.eventuallyEq_nhds] with w hw hiw how hEw hMw
  have hi' : ∀ᶠ u in 𝓝 w, x (u, 0) = x (w, 0) :=
    hiw.mono fun _ hz => hz.trans hiw.self_of_nhds.symm
  have ho' : ∀ᶠ u in 𝓝 w, x (u, τ u) = x (w, τ w) :=
    how.mono fun _ hz => hz.trans how.self_of_nhds.symm
  simpa using (hw.1.multiplier (differentiableAt_const _) hw.2 hi' ho' hEw hMw).deriv

/-- Restriction to a subarc, in either order. -/
theorem VariationalArc.restrict {f g : ℝ → ℝ} {x v : Family} {E s₀ s₁ a b : ℝ}
    (H : VariationalArc f g x v E s₀ s₁) (ha : a ∈ uIcc s₀ s₁) (hb : b ∈ uIcc s₀ s₁) :
    VariationalArc f g x v E a b := by
  have hsub := uIcc_subset_uIcc ha hb
  obtain ⟨S, hS, h⟩ := H.offJoins
  refine ⟨fun s hs => H.posDiff s (hsub hs), fun s hs => H.velDiff s (hsub hs),
    fun s hs => H.ode s (hsub hs), H.damping.mono hsub, H.wronskianCont.mono hsub, S, hS, ?_⟩
  intro s hs
  exact h s ⟨Ioo_subset_Ioo (le_min ha.1 hb.1) (max_le ha.2 hb.2) hs.1, hs.2⟩

/-- Ratio of two fixed-position energy variations for an ordinary flight. -/
theorem VariationalArc.variation_ratio {g : ℝ → ℝ} {x v : Family} {E s₀ s₁ a b : ℝ}
    (H : VariationalArc (fun _ => 1) g x v E s₀ s₁)
    (ha : a ∈ uIcc s₀ s₁) (hb : b ∈ uIcc s₀ s₁) (hne : wronskian x v E a ≠ 0) :
    wronskian x v E b / wronskian x v E a = Real.exp (-(b - a)) := by
  rw [div_eq_iff hne]
  simpa using (H.restrict ha hb).wronskian_eq

/-- Height derivative of the log variation in Lemma 3.3. For the
outgoing leg `v = p`, and for the incoming leg `v = -n`. -/
theorem VariationalArc.log_variation {g t : ℝ → ℝ} {x v : Family} {E s₀ s₁ h : ℝ}
    (H : VariationalArc (fun _ => 1) g x v E s₀ s₁)
    (ht : DifferentiableAt ℝ t h) (hs : t h ∈ Ioo (min s₀ s₁) (max s₀ s₁))
    (hpos : ∀ᶠ u in 𝓝 h, x (E, t u) = u) (hE : wronskian x v E s₀ ≠ 0) :
    HasDerivAt (fun u => Real.log (wronskian x v E (t u))) (-1 / v (E, t h)) h := by
  have hth : t h ∈ uIcc s₀ s₁ := Ioo_subset_Icc_self hs
  have heq : v (E, t h) * deriv t h = 1 := by
    have hd := (time_dir (H.posDiff _ hth)).comp h ht.hasDerivAt
    rw [(H.ode _ hth).1] at hd
    exact hd.unique ((hasDerivAt_id h).congr_of_eventuallyEq hpos)
  have hv : v (E, t h) ≠ 0 := by intro hn; simp [hn] at heq
  have hlog : (fun u => Real.log (wronskian x v E (t u))) =ᶠ[𝓝 h]
      (fun u => -(t u - s₀) + Real.log (wronskian x v E s₀)) := by
    filter_upwards [ht.continuousAt.tendsto.eventually (isOpen_Ioo.mem_nhds hs)] with u hu
    have hh : wronskian x v E (t u) = Real.exp (-(t u - s₀)) * wronskian x v E s₀ := by
      simpa using (H.restrict left_mem_uIcc (Ioo_subset_Icc_self hu)).wronskian_eq
    rw [hh, Real.log_mul (Real.exp_ne_zero _) hE, Real.log_exp]
  have hd := (ht.hasDerivAt.sub_const s₀).neg.add_const (Real.log (wronskian x v E s₀))
  have he : -1 / v (E, t h) = -(deriv t h) := by
    rw [div_eq_iff hv]
    linear_combination heq
  rw [he]
  exact hd.congr_of_eventuallyEq hlog

end FourCycles.Flight
