module

public import FourCycles.FlowAlong
public import FourCycles.Multiplier
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

/-!
# Transverse returns of planar quadratic fields

The moving section hit is determined by two unknowns, elapsed time and
landing coordinate. Compactness and first-return uniqueness identify this
implicit hit with the given local section return.
-/

open Filter Set
open scoped Topology ContDiff

namespace FourCycles.Return

noncomputable section

private theorem invertible {L : Plane →L[ℝ] Plane} {v w : Plane}
    (he : ∀ a, L a = a.1 • v - a.2 • w) (hn : wedge w v ≠ 0) :
    L.IsInvertible := by
  have hi : Function.Injective L := by
    intro a b h
    rw [he, he] at h
    have x := congrArg Prod.fst h
    have y := congrArg Prod.snd h
    change a.1 * v.1 - a.2 * w.1 = b.1 * v.1 - b.2 * w.1 at x
    change a.1 * v.2 - a.2 * w.2 = b.1 * v.2 - b.2 * w.2 at y
    apply Prod.ext
    · apply mul_right_cancel₀ hn
      unfold wedge
      linear_combination w.1 * y - w.2 * x
    · apply mul_right_cancel₀ hn
      unfold wedge
      linear_combination v.1 * y - v.2 * x
  exact ⟨(LinearEquiv.ofInjectiveEndo L.toLinearMap hi).toContinuousLinearEquiv, rfl⟩

/-- Local passage time and landing coordinate. The parameter space may
include the field coefficients. -/
theorem section_root {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    {ψ : A × ℝ → Plane} {σ : ℝ → Plane} {p : A} {s r : ℝ} {V : Plane} {n : WithTop ℕ∞}
    (hn : n ≠ 0) (hf : ContDiffAt ℝ n ψ (p, s)) (hg : ContDiffAt ℝ n σ r)
    (hz : ψ (p, s) = σ r) (hv : HasDerivAt (fun t => ψ (p, t)) V s)
    (htr : wedge (deriv σ r) V ≠ 0) :
    ∃ E : A → Plane, E p = (s, r) ∧ ContDiffAt ℝ n E p ∧
      (∀ᶠ q in 𝓝 p, ψ (q, (E q).1) = σ (E q).2) ∧
      (∀ᶠ z in 𝓝 (p, (s, r)), ψ (z.1, z.2.1) = σ z.2.2 ↔ E z.1 = z.2) := by
  let H := fun z : A × Plane => ψ (z.1, z.2.1) - σ z.2.2
  have hc : ContDiffAt ℝ n H (p, (s, r)) :=
    (hf.comp (p, (s, r)) (contDiffAt_fst.prodMk contDiffAt_snd.fst)).sub
      (hg.comp (p, (s, r)) contDiffAt_snd.snd)
  have hi : (fderiv ℝ H (p, (s, r)) ∘L .inr ℝ A Plane).IsInvertible := by
    have hmk : HasFDerivAt (fun a : Plane => (p, a)) (.inr ℝ A Plane) (s, r) :=
      (hasFDerivAt_const p (s, r)).prodMk (hasFDerivAt_id _)
    have hl := (hc.differentiableAt hn).hasFDerivAt.comp (s, r) hmk
    have hx := hv.hasFDerivAt.comp (f := Prod.fst) (s, r) hasFDerivAt_fst
    have hy := (hg.differentiableAt hn).hasDerivAt.hasFDerivAt.comp (f := Prod.snd) (s, r)
      hasFDerivAt_snd
    have hL := hx.sub hy
    apply invertible _ htr
    rw [hl.unique hL]
    intro a
    rfl
  refine ⟨hc.implicitFunction hn hi, hc.implicitFunction_apply_self hn hi,
    hc.contDiffAt_implicitFunction hn hi, ?_, ?_⟩
  · simpa only [H, hz, sub_self, sub_eq_zero] using hc.eventually_apply_implicitFunction hn hi
  · simpa only [H, hz, sub_self, sub_eq_zero] using hc.eventually_apply_eq_iff_implicitFunction hn hi

/-- The return germ is represented by the local time from the implicit
function theorem. Other parts of the section need not be closed. Continuity
of the *landing coordinate* suffices to exclude earlier returns. -/
theorem time_germ {F : Field} {σ : ℝ → Plane} {P : ℝ → ℝ} {r T l u δ : ℝ}
    {ψ : Plane → Plane} {n : WithTop ℕ∞} (hn : n ≠ 0)
    (hr : r ∈ Ioo l u) (hT : 0 < T) (hδ : 0 < δ)
    (hc : ContDiffAt ℝ n σ r) (hP : ContinuousAt P r) (hfix : P r = r)
    (htr : wedge (deriv σ r) (F.eval (σ r)) ≠ 0)
    (hhit : ∀ᶠ x in 𝓝 r, F.FirstHit (σ '' Ioo l u) (σ x) (σ (P x)))
    (hstart : ∀ᶠ x in 𝓝 r, ψ (x, 0) = σ x)
    (hstop : ψ (r, T) = σ r) (hi : ∀ t ∈ Ioo 0 T, ψ (r, t) ≠ σ r)
    (hsm : ∀ t ∈ Icc 0 T, ContDiffAt ℝ n ψ (r, t))
    (hode : ∀ᶠ x in 𝓝 r, ∀ t ∈ Ioo (-δ) (T + δ),
      HasDerivAt (fun s => ψ (x, s)) (F.eval (ψ (x, t))) t) :
    ∃ τ : ℝ → ℝ, τ r = T ∧ ContDiffAt ℝ n τ r ∧
      (∀ᶠ x in 𝓝 r, ψ (x, τ x) = σ (P x)) ∧ ContDiffAt ℝ n P r := by
  have hevent (s : ℝ) (hs : s ∈ Icc 0 T) (he : ψ (r, s) = σ r) :=
    section_root hn (hsm s hs) hc he
      (hode.self_of_nhds s ⟨by linarith [hs.1], by linarith [hs.2]⟩) (he.symm ▸ htr)
  obtain ⟨e, _, _, _, he⟩ := hevent 0 ⟨le_rfl, hT.le⟩ hstart.self_of_nhds
  obtain ⟨a, ha, hd, hret, hu⟩ := hevent T ⟨hT.le, le_rfl⟩ hstop
  let τ := fun x => (a x).1
  have hτ : τ r = T := congrArg Prod.fst ha
  have hτc : ContinuousAt τ r := hd.fst.continuousAt
  have h₀ : ∀ᶠ x in 𝓝 r, e x = (0, x) := by
    have hc' : ContinuousAt (fun x : ℝ => (x, ((0 : ℝ), x))) r := by fun_prop
    filter_upwards [hc'.tendsto.eventually he, hstart] with x hx h
    exact hx.mp h
  have hnear (t : ℝ) (ht : t ∈ Icc 0 T) :
      ∀ᶠ q in 𝓝 (r, t), ψ q = σ (P q.1) → q.2 = 0 ∨ a q.1 = (q.2, P q.1) := by
    have hPc : ContinuousAt (fun q : Plane => P q.1) (r, t) := hP.comp continuousAt_fst
    have hprod : Tendsto (fun q : Plane => (q.1, (q.2, P q.1))) (𝓝 (r, t)) (𝓝 (r, (t, r))) := by
      simpa only [hfix] using (continuousAt_fst.prodMk (continuousAt_snd.prodMk hPc)).tendsto
    rcases ht.1.eq_or_lt with rfl | hp
    · filter_upwards [hprod.eventually he, continuousAt_fst.tendsto.eventually h₀] with q hq hq' h
      exact Or.inl (congrArg Prod.fst ((hq.mp h).symm.trans hq'))
    rcases ht.2.lt_or_eq with hlt | rfl
    · have hσp : ContinuousAt (fun q : Plane => σ (P q.1)) (r, t) := by
        have hh : ContinuousAt σ (P r) := hfix.symm ▸ hc.continuousAt
        exact hh.comp (x := (r, t)) (f := fun q : Plane => P q.1) hPc
      have hn : ψ (r, t) - σ (P r) ≠ 0 := by rw [hfix]; exact sub_ne_zero.mpr (hi t ⟨hp, hlt⟩)
      have hne := ((hsm t ht).continuousAt.sub hσp).eventually_ne hn
      exact hne.mono fun _ h h' => (h (sub_eq_zero.mpr h')).elim
    · exact (hprod.eventually hu).mono fun _ h heq => Or.inr (h.mp heq)
  have hall : ∀ᶠ x in 𝓝 r, ∀ b ∈ Icc (0 : ℝ) 1, ψ (x, b * τ x) = σ (P x) →
      b * τ x = 0 ∨ a x = (b * τ x, P x) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro b hb
    have hp : ContinuousAt (fun q : Plane => (q.1, q.2 * τ q.1)) (r, b) :=
      continuousAt_fst.prodMk (continuousAt_snd.mul (hτc.comp (f := Prod.fst) (x := (r, b)) continuousAt_fst))
    exact hp.tendsto.eventually (hnear (b * τ r)
      (by rw [hτ]; exact ⟨mul_nonneg hb.1 hT.le, mul_le_of_le_one_left hT.le hb.2⟩))
  have htime : ∀ᶠ x in 𝓝 r, τ x ∈ Ioo 0 (T + δ) :=
    hτc.preimage_mem_nhds (isOpen_Ioo.mem_nhds (by rw [hτ]; exact ⟨hT, lt_add_of_pos_right T hδ⟩))
  have hsec : ∀ᶠ x in 𝓝 r, (a x).2 ∈ Ioo l u :=
    hd.snd.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds (by rw [ha]; exact hr))
  have hsame : P =ᶠ[𝓝 r] fun x => (a x).2 := by
    filter_upwards [hhit, hall, htime, hsec, hode, hstart, hret] with x hx h hxτ hsec' hdx hi' he'
    obtain ⟨s, hs, z, hz0, hzs, hz, havoid⟩ := hx
    have hsol (t : ℝ) (ht : t ∈ Icc 0 (τ x)) := hdx t ⟨by linarith [ht.1], ht.2.trans_lt hxτ.2⟩
    have hle : s ≤ τ x := by
      by_contra! hlt
      have heq := Field.segment_unique (f := fun t => ψ (x, t)) hsol
        (fun t ht => hz t ⟨ht.1, ht.2.trans hlt.le⟩) (hi'.trans hz0.symm)
        (right_mem_Icc.mpr hxτ.1.le)
      exact havoid _ ⟨hxτ.1, hlt⟩ ⟨_, hsec', he'.symm.trans heq⟩
    have heq := Field.segment_unique (f := fun t => ψ (x, t))
      (fun t ht => hsol t ⟨ht.1, ht.2.trans hle⟩) hz (hi'.trans hz0.symm)
      (right_mem_Icc.mpr hs.le)
    have hh := h (s / τ x) ⟨div_nonneg hs.le hxτ.1.le, (div_le_one hxτ.1).mpr hle⟩
    rw [div_mul_cancel₀ _ hxτ.1.ne'] at hh
    exact congrArg Prod.snd ((hh (heq.trans hzs)).resolve_left hs.ne').symm
  refine ⟨τ, hτ, hd.fst, ?_, hd.snd.congr_of_eventuallyEq hsame⟩
  filter_upwards [hsame, hret] with x hx heq
  rw [hx]
  exact heq

/-- Differential of the quadratic field at the point `p`. -/
def jac (F : Field) (p w : Plane) : Plane :=
  (F.X.dx p * w.1 + F.X.dy p * w.2, F.Y.dx p * w.1 + F.Y.dy p * w.2)

private theorem firstD {z : ℝ → Plane} {v : Plane} {t : ℝ} (h : HasDerivAt z v t) :
    HasDerivAt (fun s => (z s).1) v.1 t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h

private theorem secondD {z : ℝ → Plane} {v : Plane} {t : ℝ} (h : HasDerivAt z v t) :
    HasDerivAt (fun s => (z s).2) v.2 t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h

private theorem polyD (p : Poly) {z : ℝ → Plane} {v : Plane} {t : ℝ} (h : HasDerivAt z v t) :
    HasDerivAt (fun s => p.eval (z s)) (p.dx (z t) * v.1 + p.dy (z t) * v.2) t := by
  have hx := firstD h
  have hy := secondD h
  have ha := ((hx.pow 2).const_mul p.xx).add ((hx.const_mul p.xy).mul hy)
  have hb := ((ha.add ((hy.pow 2).const_mul p.yy)).add (hx.const_mul p.x)).add (hy.const_mul p.y)
  have hh := hb.add_const p.c
  change HasDerivAt (fun s => p.eval (z s)) _ t at hh
  convert! hh using 1
  unfold Poly.dx Poly.dy
  ring

theorem field_deriv (F : Field) {z : ℝ → Plane} {v : Plane} {t : ℝ} (h : HasDerivAt z v t) :
    HasDerivAt (fun s => F.eval (z s)) (jac F (z t) v) t :=
  (polyD F.X h).prodMk (polyD F.Y h)

private theorem det_deriv {F : Field} {z v : ℝ → Plane} {p : Plane} {t : ℝ}
    (hz : HasDerivAt z (jac F p (z t)) t) (hv : HasDerivAt v (jac F p (v t)) t) :
    HasDerivAt (fun s => wedge (z s) (v s)) (F.trace p * wedge (z t) (v t)) t := by
  have hh := ((firstD hz).mul (secondD hv)).sub ((secondD hz).mul (firstD hv))
  change HasDerivAt (fun s => wedge (z s) (v s)) _ t at hh
  convert! hh using 1
  simp only [jac, wedge, Field.trace]
  ring

/-- Variation in the section coordinate at fixed time. -/
def variation (ψ : Plane → Plane) (r t : ℝ) : Plane :=
  (Flight.variation (fun p => (ψ p).1) r t, Flight.variation (fun p => (ψ p).2) r t)

private theorem variationD {ψ : Plane → Plane} {r t : ℝ} (h : DifferentiableAt ℝ ψ (r, t)) :
    HasDerivAt (fun x => ψ (x, t)) (variation ψ r t) r :=
  (Flight.energy_dir h.fst).prodMk (Flight.energy_dir h.snd)

private theorem rate_eq {ψ : Plane → Plane} {r t : ℝ} {v : Plane}
    (h : DifferentiableAt ℝ ψ (r, t)) (hv : HasDerivAt (fun s => ψ (r, s)) v t) :
    Flight.rate (fun p => (ψ p).1) r t = v.1 ∧ Flight.rate (fun p => (ψ p).2) r t = v.2 :=
  ⟨(Flight.time_dir h.fst).unique (firstD hv), (Flight.time_dir h.snd).unique (secondD hv)⟩

/-- It suffices that the solution family is jointly `C¹`. -/
theorem variation_law {F : Field} {ψ : Plane → Plane} {r t : ℝ}
    (h : ContDiffAt ℝ 1 ψ (r, t))
    (hode : ∀ᶠ q in 𝓝 (r, t), HasDerivAt (fun s => ψ (q.1, s)) (F.eval (ψ q)) q.2) :
    HasDerivAt (variation ψ r) (jac F (ψ (r, t)) (variation ψ r t)) t := by
  have hv : ContDiffAt ℝ 1 (fun q => F.eval (ψ q)) (r, t) :=
    F.smooth.contDiffAt.comp _ h
  have hd : ∀ᶠ q in 𝓝 (r, t),
      Flight.rate (fun p => (ψ p).1) q.1 q.2 = (F.eval (ψ q)).1 ∧
      Flight.rate (fun p => (ψ p).2) q.1 q.2 = (F.eval (ψ q)).2 := by
    filter_upwards [hode, h.eventually (by simp)] with q hq hc
    exact rate_eq (hc.differentiableAt one_ne_zero) hq
  have hx := Flight.mixed_rate h.fst hv.fst (hd.mono (fun _ h => h.1))
  have hy := Flight.mixed_rate h.snd hv.snd (hd.mono (fun _ h => h.2))
  have heq := (variationD (hv.differentiableAt one_ne_zero)).unique
    (field_deriv F (variationD (h.differentiableAt one_ne_zero)))
  rw [← heq]
  exact hx.prodMk hy

private theorem variation_event {ψ : Plane → Plane} {τ : ℝ → ℝ} {r : ℝ} {v : Plane}
    (hψ : DifferentiableAt ℝ ψ (r, τ r)) (hτ : DifferentiableAt ℝ τ r)
    (hv : HasDerivAt (fun s => ψ (r, s)) v (τ r)) :
    HasDerivAt (fun x => ψ (x, τ x)) (variation ψ r (τ r) + deriv τ r • v) r := by
  obtain ⟨hr, hs⟩ := rate_eq hψ hv
  have hx := Flight.event_deriv hψ.fst hτ
  have hy := Flight.event_deriv hψ.snd hτ
  rw [hr] at hx
  rw [hs] at hy
  exact hx.prodMk hy

/-- The derivative between two arbitrary parametrized sections, with both
oriented transverse factors retained. Signed time is allowed. -/
theorem passage_flux {F : Field} {ψ : Plane → Plane} {α σ : ℝ → Plane} {P τ : ℝ → ℝ}
    {r : ℝ} (hsm : ∀ t ∈ uIcc 0 (τ r), ContDiffAt ℝ 1 ψ (r, t))
    (hode : ∀ t ∈ uIcc 0 (τ r), ∀ᶠ q in 𝓝 (r, t),
      HasDerivAt (fun s => ψ (q.1, s)) (F.eval (ψ q)) q.2)
    (ha : DifferentiableAt ℝ α r) (hb : DifferentiableAt ℝ σ (P r))
    (hp : DifferentiableAt ℝ P r) (ht : DifferentiableAt ℝ τ r)
    (hstart : (fun x => ψ (x, 0)) =ᶠ[𝓝 r] α)
    (hend : (fun x => ψ (x, τ x)) =ᶠ[𝓝 r] σ ∘ P) :
    deriv P r * wedge (deriv σ (P r)) (F.eval (σ (P r))) =
      Real.exp (∫ t in 0..τ r, F.trace (ψ (r, t))) * wedge (deriv α r) (F.eval (α r)) := by
  let W := fun t => wedge (variation ψ r t) (F.eval (ψ (r, t)))
  have hd (t : ℝ) (hst : t ∈ uIcc 0 (τ r)) :
      HasDerivAt W (F.trace (ψ (r, t)) * W t) t :=
    det_deriv (variation_law (hsm t hst) (hode t hst))
      (field_deriv F (hode t hst).self_of_nhds)
  have hc : ContinuousOn (fun t => -F.trace (ψ (r, t))) (uIcc 0 (τ r)) := by
    have hh : Continuous (fun p => -F.trace p) := by
      unfold Field.trace Poly.dx Poly.dy
      fun_prop
    exact fun t h => (hh.continuousAt.comp (hode t h).self_of_nhds.continuousAt).continuousWithinAt
  have hW : W (τ r) = Real.exp (∫ t in 0..τ r, F.trace (ψ (r, t))) * W 0 := by
    have hh := Flight.linear_damping countable_empty hc
      (fun t h => (hd t h).continuousAt.continuousWithinAt)
      (fun t h => by simpa only [neg_neg] using hd t (Ioo_subset_Icc_self h.1))
    simpa only [intervalIntegral.integral_neg, neg_neg] using hh
  have h₀ : W 0 = wedge (deriv α r) (F.eval (α r)) := by
    have hd' := variationD ((hsm 0 left_mem_uIcc).differentiableAt one_ne_zero)
    have he := hd'.unique (ha.hasDerivAt.congr_of_eventuallyEq hstart)
    change wedge (variation ψ r 0) (F.eval (ψ (r, 0))) = _
    rw [he, show ψ (r, 0) = α r from hstart.eq_of_nhds]
  have h₁ : W (τ r) = deriv P r * wedge (deriv σ (P r)) (F.eval (σ (P r))) := by
    have hd' := variation_event ((hsm _ right_mem_uIcc).differentiableAt one_ne_zero)
      ht (hode _ right_mem_uIcc).self_of_nhds
    have he := hd'.unique ((hb.hasDerivAt.scomp r hp.hasDerivAt).congr_of_eventuallyEq hend)
    have hz : ψ (r, τ r) = σ (P r) := hend.eq_of_nhds
    unfold W
    rw [hz] at he ⊢
    have hx := congrArg Prod.fst he
    have hy := congrArg Prod.snd he
    unfold wedge
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hx hy
    linear_combination (F.eval (σ (P r))).2 * hx - (F.eval (σ (P r))).1 * hy
  rw [h₀, h₁] at hW
  exact hW

/-- Differentiation at a transverse closed trajectory in an arbitrary smooth
section coordinate. The derivative is the exponential of the divergence
integral over one traversal. The return inherits the section regularity. -/
theorem section_multiplier {F : Field} {z σ : ℝ → Plane} {P : ℝ → ℝ}
    {r T l u : ℝ} {n : WithTop ℕ∞}
    (hn : 1 ≤ n) (hr : r ∈ Ioo l u) (hT : 0 < T)
    (hc : ContDiffAt ℝ n σ r) (hP : ContinuousAt P r) (hfix : P r = r)
    (htr : wedge (deriv σ r) (F.eval (σ r)) ≠ 0)
    (hhit : ∀ᶠ x in 𝓝 r, F.FirstHit (σ '' Ioo l u) (σ x) (σ (P x)))
    (h₀ : z 0 = σ r) (h₁ : z T = σ r) (hi : ∀ t ∈ Ioo 0 T, z t ≠ σ r)
    (hz : ∀ t ∈ Icc 0 T, HasDerivAt z (F.eval (z t)) t) :
    ContDiffAt ℝ n P r ∧ deriv P r = Real.exp (∫ t in 0..T, F.trace (z t)) := by
  have hn' : n ≠ 0 := (zero_lt_one.trans_le hn).ne'
  obtain ⟨f, U, hU, δ, hδ, he, hf⟩ := F.analytic_flow hT.le hz
  rw [h₀] at hU he
  let ψ := fun p : Plane => f (σ p.1, p.2)
  have heq (t : ℝ) (ht : t ∈ Icc 0 T) : ψ (r, t) = z t := he t ht
  have hnear : ∀ᶠ x in 𝓝 r, σ x ∈ U := hc.continuousAt.preimage_mem_nhds hU
  have hstart : ∀ᶠ x in 𝓝 r, ψ (x, 0) = σ x := hnear.mono fun x hx => (hf _ hx).1
  have hsub : Icc 0 T ⊆ Ioo (-δ) (T + δ) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsm (t : ℝ) (ht : t ∈ Icc 0 T) : ContDiffAt ℝ n ψ (r, t) := by
    have h := ((hf _ (mem_of_mem_nhds hU)).2 t (hsub ht)).1
    exact h.contDiffAt.comp (r, t) ((hc.comp (r, t) contDiffAt_fst).prodMk contDiffAt_snd)
  have hode : ∀ᶠ x in 𝓝 r, ∀ t ∈ Ioo (-δ) (T + δ),
      HasDerivAt (fun s => ψ (x, s)) (F.eval (ψ (x, t))) t :=
    hnear.mono fun x hx t ht => ((hf _ hx).2 t ht).2
  obtain ⟨τ, ht, ht', hret, hp⟩ := time_germ hn' hr hT hδ hc hP hfix htr hhit hstart
    ((heq _ ⟨hT.le, le_rfl⟩).trans h₁) (fun t h => (heq t (Ioo_subset_Icc_self h)).symm ▸ hi t h)
    hsm hode
  have hseg : uIcc 0 (τ r) = Icc 0 T := by rw [ht, uIcc_of_le hT.le]
  have hflux := passage_flux (F := F) (ψ := ψ) (P := P) (τ := τ)
    (fun t h => (hsm t (hseg ▸ h)).of_le hn) (by
      intro t h
      filter_upwards [prod_mem_nhds hode (isOpen_Ioo.mem_nhds (hsub (hseg ▸ h)))] with q hq
      exact hq.1 q.2 hq.2)
    (hc.differentiableAt hn') (hfix.symm ▸ hc.differentiableAt hn')
    (hp.differentiableAt hn') (ht'.differentiableAt hn') hstart hret
  have hint : (∫ t in 0..T, F.trace (ψ (r, t))) = ∫ t in 0..T, F.trace (z t) := by
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le hT.le]
    exact fun t h => congrArg F.trace (heq t h)
  rw [hfix, ht, hint] at hflux
  exact ⟨hp, mul_right_cancel₀ htr hflux⟩

end
end FourCycles.Return

namespace FourCycles

/-- A forward transverse return has the divergence multiplier. The trajectory
has the stated orbit as its entire image and does not repeat before `T`. -/
theorem ReturnAt.multiplier {F : Field} {Γ : Orbit} {P : ℝ → ℝ} {r : ℝ}
    (H : ReturnAt F Γ P r) :
    ∃ T > (0 : ℝ), ∃ z : ℝ → Plane, F.Solution z ∧ Function.Periodic z T ∧ range z = Γ ∧
      (∀ t ∈ Ioo 0 T, z t ≠ z 0) ∧ deriv P r = Real.exp (∫ t in 0..T, F.trace (z t)) := by
  obtain ⟨σ, l, u, hr, hm, hσ, _, htr, h⟩ := H.chart
  have hhit := h.mono (fun _ hh => hh.2)
  have hh := hhit.self_of_nhds
  rw [H.fixed] at hh
  obtain ⟨T, hT, f, h₀, h₁, hz, hno⟩ := hh
  obtain ⟨z, hd, hp, heq, _⟩ := Field.extend_closed hT (h₁.trans h₀.symm) hz
  have hz₀ : z 0 = σ r := (heq ⟨le_rfl, hT.le⟩).trans h₀
  have hz₁ : z T = σ r := (heq ⟨hT.le, le_rfl⟩).trans h₁
  have hne : ∀ t ∈ Ioo 0 T, z t ≠ σ r := by
    intro t ht h
    exact hno t ht ⟨r, hr, h.symm.trans (heq (Ioo_subset_Icc_self ht))⟩
  have hno' : ∀ t ∈ Ioo 0 T, z t ≠ z 0 := by rw [hz₀]; exact hne
  have horb : F.PeriodicOrbit (range z) :=
    ⟨z, hd, ⟨T/2, 0, hno' _ ⟨by linarith, by linarith⟩⟩, ⟨T, hT, hp⟩, rfl⟩
  have hΓ := horb.eq_of_mem H.periodic (show σ r ∈ range z from ⟨0, hz₀⟩) hm
  refine ⟨T, hT, z, hd, hp, hΓ, hno', ?_⟩
  exact (Return.section_multiplier (by norm_num) hr hT
    (hσ.contDiffAt (isOpen_Ioo.mem_nhds hr)) H.smooth.continuousAt H.fixed htr hhit
    hz₀ hz₁ hne (fun t _ => hd t)).2

theorem ReturnAt.deriv_pos {F : Field} {Γ : Orbit} {P : ℝ → ℝ} {r : ℝ}
    (H : ReturnAt F Γ P r) : 0 < deriv P r := by
  obtain ⟨_, _, _, _, _, _, _, hd⟩ := H.multiplier
  rw [hd]
  exact Real.exp_pos _

end FourCycles
