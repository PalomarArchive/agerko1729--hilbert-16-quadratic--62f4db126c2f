module

public import FourCycles.CubicStripEnds

@[expose] public section

/-!
# The direct alternatives in §12.7

This module lists the local branch conditions used in the proofs of
Theorems 4.8 and 4.11. In particular the sign of (4.4) and the sign
of the derivative of the reflected boundary are consequences of
these conditions. No order of the two section responses is imposed.

The hypotheses still require the comparison surface and fixed models,
identification with the normalized polynomial chart on the regular branch,
the location and order of measured data relative to the model ranges,
and turn estimates.
This module does not prove these facts from the force tests in §4.3.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace FourCycles
namespace Cubic

variable {M : ℝ → ℝ} {E : ℝ}

/-- The canonical polynomial response at fixed duration. -/
def modelSurface (t : ℝ) := Closure.Chart.response (Real.exp (t / 2)) (Real.exp (-t / 2))

/-- Membership in one of the two strict linear-coefficient ranges.
The endpoints are determined by the affine, pole and zero-force
polynomial data of Propositions 4.5 and 4.6. -/
def ModelDomain (t z T : ℝ) : Prop :=
  0 < t ∧ ((z ∈ Ioo 0 (zStar t) ∧ T ∈ Ioc (Strip.Tb t z) (Strip.Ta t z)) ∨
    (z ∈ Ioo (zStar t) (Strip.zZero t) ∧ T ∈ Ico (Strip.Ta t z) (zeroT t z)))

theorem ModelDomain.ranges {t z T : ℝ} (h : ModelDomain t z T) :
    let E := Real.exp (t / 2)
    let M := Real.exp (-t / 2)
    (∃ q : Closure.Chart.Ordinary E M z, T ∈ Ioc q.Tb q.Ta) ∨
    (∃ q : Closure.Chart.Reflected E M z, T ∈ Ico q.Ta (Closure.Chart.Reflected.Tb E M z)) := by
  rcases h with ⟨ht, ⟨hz, hT⟩ | ⟨hz, hT⟩⟩
  · obtain ⟨q⟩ := Strip.ordinary ht hz
    rw [Strip.Ta, Strip.Tb, (Closure.Chart.Edge.ordinary_affine q).graph_eq, (Closure.Chart.Edge.ordinary_pole q).graph_eq] at hT
    exact Or.inl ⟨q, hT⟩
  · obtain ⟨q⟩ := Strip.reflected ht hz
    have he : Closure.Chart.Reflected.Tb (Closure.Motion.E t) (Closure.Motion.M t) z = zeroT t z := q.endpoint_T
    rw [Strip.Ta, (Closure.Chart.Edge.reflected_affine q).graph_eq, ← he] at hT
    exact Or.inr ⟨q, hT⟩

theorem ModelDomain.slope {t z T : ℝ} (h : ModelDomain t z T) :
    0 < deriv (fun y => modelSurface t y T) z := by
  rcases h.ranges with ⟨q, h⟩ | ⟨q, h⟩
  · exact (q.range.mpr (Ioc_subset_Icc_self h)).1.regular (q.regular h)
  · exact (q.range.mpr h).1.regular (q.regular h)

theorem ModelDomain.polynomial {t z T : ℝ} (h : ModelDomain t z T) :
    ∃ q : Closure.Motion.Match (t, z, T), 0 < q.c.coeff.a₁ := by
  rcases h.ranges with ⟨q, h⟩ | ⟨q, h⟩
  · obtain ⟨p⟩ := (q.range.mpr (Ioc_subset_Icc_self h)).1.exists_match
    exact ⟨p, p.coeff_eq ▸ q.regular h⟩
  · obtain ⟨p⟩ := (q.range.mpr h).1.exists_match
    exact ⟨p, p.coeff_eq ▸ q.regular h⟩

/-- One model, held fixed at the instantaneous match. The comparison
sign is controlled by the order of the two asymmetry rates. -/
structure Fixed (a : Arc M E) (K : ℝ → ℝ → ℝ → ℝ) (t : ℝ) where
  zm : ℝ → ℝ
  Tm : ℝ → ℝ
  zm_eq : zm t = a.z t
  Tm_eq : Tm t = a.T t
  smooth_z : DifferentiableAt ℝ a.z t
  smooth_zm : DifferentiableAt ℝ zm t
  first : HasDerivAt a.T (a.T t / (2 * a.z t) - Response.B t (a.z t)) t
  first_model : HasDerivAt Tm (Tm t / (2 * zm t) - Response.B t (zm t)) t
  speed : deriv zm t = Closure.Motion.velocity (t, a.z t, a.T t)
  domain : ModelDomain t (a.z t) (a.T t)
  fitted : a.fitted K =ᶠ[𝓝 t] fun y => modelSurface y (a.z y) (a.T y)

/-- An ordered instantaneous match with a fixed regular model. -/
structure Model (a : Arc M E) (K : ℝ → ℝ → ℝ → ℝ) (t σ : ℝ) extends Fixed a K t where
  ordered : 0 ≤ σ * (deriv a.z t - deriv zm t)

variable {a : Arc M E} {K : ℝ → ℝ → ℝ → ℝ} {t σ : ℝ}

/-- The transport identity follows by differentiating the polynomial
chart. No derivative of the assembled comparison K is needed. -/
theorem Fixed.residual (h : Fixed a K t) :
    DifferentiableAt ℝ (a.fitted K) t ∧
    a.residual K t = deriv (fun y => modelSurface t y (a.T t)) (a.z t) *
      (deriv a.z t - deriv h.zm t) := by
  obtain ⟨q, hr⟩ := h.domain.polynomial
  have hd := Closure.Motion.moving (X := a.z) (Y := a.T) (t := t) q h.smooth_z h.first.differentiableAt
  change HasDerivAt (fun y => modelSurface y (a.z y) (a.T y))
    (Closure.Motion.rate (t, a.z t, a.T t) q (deriv a.z t) (deriv a.T t)) t at hd
  rw [h.first.deriv, Closure.Motion.regular_rate q _ hr.ne', ← h.speed] at hd
  have hm := hd.congr_of_eventuallyEq h.fitted
  refine ⟨hm.differentiableAt, ?_⟩
  rw [Arc.residual, hm.deriv, h.fitted.eq_of_nhds]
  change modelSurface t (a.z t) (a.T t) / a.z t + Response.C t (a.z t) +
    deriv (fun y => modelSurface t y (a.T t)) (a.z t) * (deriv a.z t - deriv h.zm t) -
    (modelSurface t (a.z t) (a.T t) / a.z t + Response.C t (a.z t)) = _
  ring

theorem Model.sign (h : Model a K t σ) :
    DifferentiableAt ℝ (a.fitted K) t ∧ 0 ≤ σ * a.residual K t ∧
      (deriv a.z t ≠ deriv h.zm t → a.residual K t ≠ 0) := by
  obtain ⟨hc, he⟩ := h.toFixed.residual
  rw [he]
  exact ⟨hc, by rw [mul_left_comm]; exact mul_nonneg h.domain.slope.le h.ordered,
    fun hn => mul_ne_zero h.domain.slope.ne' (sub_ne_zero.mpr hn)⟩

/-- Local match on the graph that is constant in z below the pole. -/
structure Pole (a : Arc M E) (K : ℝ → ℝ → ℝ → ℝ) (t : ℝ) where
  zm : ℝ → ℝ
  smooth : DifferentiableAt ℝ zm t
  le : a.z t ≤ zm t
  below : zm t < zStar t
  above : TStar t < a.T t
  range : Closure.Chart.Ordinary (Real.exp (t / 2)) (Real.exp (-t / 2)) (zm t)
  at_pole : a.T t = range.Tb
  smooth_z : DifferentiableAt ℝ a.z t
  fitted : ∀ᶠ y in 𝓝 t, a.fitted K y = modelSurface y (zm y) (a.T y) ∨
    (a.z t = zm t ∧ a.fitted K y = modelSurface y (a.z y) (a.T y))
  first : HasDerivAt a.T (a.T t / (2 * a.z t) - Response.B t (a.z t)) t

private theorem deriv_join {F G Y : ℝ → ℝ} {r t : ℝ}
    (hf : HasDerivAt F r t) (hg : HasDerivAt G r t) (hv : F t = G t)
    (h : ∀ᶠ u in 𝓝 t, Y u = F u ∨ Y u = G u) : HasDerivAt Y r t := by
  let s := {u | Y u = F u}
  let v := {u | Y u = G u}
  have he : Y t = F t := (h.self_of_nhds).elim id (fun he => he.trans hv.symm)
  have h₁ : HasDerivWithinAt Y r s t := hf.hasDerivWithinAt.congr (fun _ hx => hx) he
  have h₂ : HasDerivWithinAt Y r v t := hg.hasDerivWithinAt.congr (fun _ hx => hx) (he.trans hv)
  exact (h₁.union h₂).hasDerivAt h

/-- The two smooth extensions at a pole have the same first derivative.
This argument permits any number of contacts with the pole graph. -/
theorem Pole.derivative (p : Pole a K t) (q : Closure.Motion.Match (t, p.zm t, a.T t))
    (he : q.c.coeff.a₁ = 0) :
    HasDerivAt (a.fitted K) (Closure.Motion.rate (t, p.zm t, a.T t) q (deriv p.zm t) (deriv a.T t)) t := by
  have h₁ := Closure.Motion.moving (X := p.zm) (Y := a.T) (t := t) q p.smooth p.first.differentiableAt
  by_cases hi : a.z t = p.zm t
  · have hpath : HasDerivAt (Closure.Motion.path a.z a.T) (1, deriv a.z t, deriv a.T t) t :=
      (hasDerivAt_id' t).prodMk (p.smooth_z.hasDerivAt.prodMk p.first.differentiableAt.hasDerivAt)
    have hs := ((Closure.Motion.response_smooth q).differentiableAt (by simp)).hasFDerivAt
    have hc : Closure.Motion.path a.z a.T t = (t, p.zm t, a.T t) := by rw [Closure.Motion.path, hi]
    have h₂ : HasDerivAt (fun y => modelSurface y (a.z y) (a.T y))
        (Closure.Motion.rate (t, p.zm t, a.T t) q (deriv p.zm t) (deriv a.T t)) t := by
      rw [← hc] at hs
      apply (hs.comp_hasDerivAt t hpath).congr_deriv
      rw [hc, Closure.Motion.differential q, Closure.Motion.rate, Closure.Motion.rate, he]
      simp
    have hv : modelSurface t (p.zm t) (a.T t) = modelSurface t (a.z t) (a.T t) := by rw [hi]
    exact deriv_join h₁ h₂ hv (p.fitted.mono (fun _ h => h.imp_right And.right))
  · apply h₁.congr_of_eventuallyEq
    exact p.fitted.mono (fun _ h => h.resolve_right (fun h => hi h.1))

theorem Pole.sign (p : Pole a K t) (ht : t ∈ Ioo 0 (a.τ E)) :
    DifferentiableAt ℝ (a.fitted K) t ∧ 0 ≤ a.residual K t := by
  let z := p.zm t
  let P := deriv (modelSurface t z) (a.T t)
  let d := deriv (a.fitted K) t - P * deriv a.T t
  have hdom := (p.range.range.mpr ⟨le_rfl, p.range.order.le⟩).1
  have h₁ := p.range.pole_eq
  rw [← p.at_pole] at hdom h₁
  have h := hdom.pole h₁
  have hval : a.fitted K t = modelSurface t z (a.T t) := by
    rcases p.fitted.self_of_nhds with h | ⟨he, h⟩
    · exact h
    · rwa [he] at h
  have hp : max 0 (2 * a.fitted K t / a.T t + z * Real.exp (t / 2)) < P := by
    rw [hval]
    exact h.2.1
  have hv : a.fitted K t = poleG t z (a.T t) := hval.trans h.2.2
  obtain ⟨m⟩ := hdom.exists_match
  let q : Closure.Motion.Match (t, z, a.T t) := m
  have hz : q.c.coeff.a₁ = 0 := by
    change m.c.coeff.a₁ = 0
    rwa [m.coeff_eq] at h₁
  have hf := p.derivative q hz
  change HasDerivAt (a.fitted K) (Closure.Motion.rate (t, z, a.T t) q (deriv p.zm t) (deriv a.T t)) t at hf
  have hs := Closure.Motion.pole_rate q (deriv p.zm t) (deriv a.T t) hz
  change modelSurface t z (a.T t) / z + Response.C t z +
    (deriv a.T t - (a.T t / (2 * z) - Response.B t z)) * P < _ at hs
  rw [← hval, ← hf.deriv] at hs
  have hd : HasDerivAt (a.fitted K) (d + P * (a.T t / (2 * a.z t) - Response.B t (a.z t))) t := by
    rw [← p.first.deriv, show d + P * deriv a.T t = deriv (a.fitted K) t from sub_add_cancel _ _]
    exact hf.differentiableAt.hasDerivAt
  have he : a.fitted K t / z + Response.C t z ≤ d + P * (a.T t / (2 * z) - Response.B t z) := by
    unfold d
    linarith only [hs]
  exact Arc.ordinary_pole ht p.le hd he p.below p.above hv hp.le

/-- The interior is compared with the affine edge at its measured
first response. The fitted asymmetry can move with time. -/
structure OrdinaryAffine (a : Arc M E) (K : ℝ → ℝ → ℝ → ℝ) (t : ℝ) where
  zm : ℝ → ℝ
  smooth : DifferentiableAt ℝ zm t
  le : a.z t ≤ zm t
  hit : Affine.Hit t (zm t) (a.T t)
  first : HasDerivAt a.T (a.T t / (2 * a.z t) - Response.B t (a.z t)) t
  fittedT : a.T =ᶠ[𝓝 t] fun y => Closure.Chart.Edge.affine.graph (y, zm y)
  fittedG : a.fitted K =ᶠ[𝓝 t] fun y => Closure.Chart.Edge.affine.G (y, zm y)

theorem OrdinaryAffine.sign (p : OrdinaryAffine a K t) (ht : t ∈ Ioo 0 (a.τ E)) :
    DifferentiableAt ℝ (a.fitted K) t ∧ 0 ≤ a.residual K t := by
  let z := p.zm t
  let P := Affine.slope t z
  let d := a.fitted K t / z + Response.C t z - P * (a.T t / (2 * z) - Response.B t z)
  have hfit : a.fitted K t = Closure.Chart.Edge.affine.G (t, z) := p.fittedG.eq_of_nhds
  obtain ⟨hT, hG⟩ := Affine.along p.hit p.smooth rfl
  have h₁ := (hT.congr_of_eventuallyEq p.fittedT).unique p.first
  have h₂ := hG.congr_of_eventuallyEq p.fittedG
  have hP : P * deriv (Affine.first t (Affine.code t)) z = deriv (Affine.second t (Affine.code t)) z :=
    div_mul_cancel₀ _ (Affine.first_neg p.hit).ne
  have hf : HasDerivAt (a.fitted K) (d + P * (a.T t / (2 * a.z t) - Response.B t (a.z t))) t := by
    apply h₂.congr_deriv
    unfold d
    rw [hfit, ← h₁]
    change Closure.Chart.Edge.affine.G (t, z) / z + Response.C t z +
      deriv (Affine.second t (Affine.code t)) z * _ = _
    rw [← hP]
    unfold z
    ring
  have he : a.fitted K t / z + Response.C t z ≤ d + P * (a.T t / (2 * z) - Response.B t z) :=
    (sub_add_cancel _ _).ge
  apply Arc.boundary ht p.le hf he
  rw [hfit]
  exact (Affine.bracket_of_hit p.hit (a.z_pos t ⟨ht.1, ht.2.le⟩)
    (p.le.trans_lt (Affine.code_data p.hit).2.1)).le

/-- The reflected right wing is compared with the ordinary
affine graph at its measured asymmetry. -/
structure ReflectedAffine (a : Arc M E) (K : ℝ → ℝ → ℝ → ℝ) (t : ℝ) where
  first : ℝ
  hit : Affine.Hit t (a.z t) first
  below : a.z t ≤ zStar t
  above : TStar t ≤ first
  fitted : a.fitted K =ᶠ[𝓝 t] fun y => Closure.Chart.Edge.affine.G (y, a.z y)
  smooth : DifferentiableAt ℝ a.z t
  ordered : Closure.Motion.velocity (t, a.z t, first) < deriv a.z t

theorem ReflectedAffine.sign (p : ReflectedAffine a K t) :
    DifferentiableAt ℝ (a.fitted K) t ∧ a.residual K t < 0 := by
  have hd := (Affine.along p.hit p.smooth rfl).2.congr_of_eventuallyEq p.fitted
  have hneg := Affine.second_neg p.hit p.below p.above
  refine ⟨hd.differentiableAt, ?_⟩
  rw [Arc.residual, hd.deriv, p.fitted.eq_of_nhds]
  linarith only [mul_neg_of_neg_of_pos hneg (sub_pos.mpr p.ordered)]

/-- Zero-force boundary of the comparison model. W is the force on
the tested arc, whose sign controls the transport residual. -/
structure ZeroForce (a : Arc M E) (K : ℝ → ℝ → ℝ → ℝ) (t σ : ℝ) where
  W : ℝ
  V : ℝ
  V_pos : 0 < V
  ordered : σ * W ≤ 0
  above : zStar t < a.z t
  below : a.z t < 1
  fit : a.fitted K =ᶠ[𝓝 t] fun y => zeroG y (a.z y)
  speed : HasDerivAt a.z ((1 - a.z t ^ 2) / 2 - 2 * a.z t * W / V) t

inductive Family where
  | ordinary
  | reflected

/-- Only the interior in the ordinary case and only the right wing in
the reflected case need an affine comparison. -/
inductive Branch (a : Arc M E) (K : ℝ → ℝ → ℝ → ℝ) (t : ℝ) : Family → ℝ → Prop where
  | model {c : Family} {σ : ℝ} (m : Model a K t σ) : Branch a K t c σ
  | pole (p : Pole a K t) : Branch a K t .ordinary 1
  | ordinaryAffine (p : OrdinaryAffine a K t) : Branch a K t .ordinary 1
  | reflectedAffine (p : ReflectedAffine a K t) : Branch a K t .reflected (-1)
  | zeroForce {σ : ℝ} (p : ZeroForce a K t σ) : Branch a K t .reflected σ

theorem Branch.sign {c : Family} (h : Branch a K t c σ) (ht : t ∈ Ioo 0 (a.τ E)) :
    DifferentiableAt ℝ (a.fitted K) t ∧ 0 ≤ σ * a.residual K t := by
  cases h with
  | model m => exact ⟨m.sign.1, m.sign.2.1⟩
  | pole p =>
    rw [one_mul]
    exact p.sign ht
  | ordinaryAffine p =>
    rw [one_mul]
    exact p.sign ht
  | reflectedAffine p =>
    obtain ⟨hd, hr⟩ := p.sign
    exact ⟨hd, by linarith only [hr]⟩
  | zeroForce p =>
    obtain ⟨hd, hr, _⟩ := Arc.zero_force_branch ht p.below p.above p.V_pos p.ordered p.fit p.speed
    exact ⟨hd, hr⟩

/-- The branch tests need hold only off a locally finite set. -/
structure Path (a : Arc M E) (K : ℝ → ℝ → ℝ → ℝ) (c : Family) (σ : ℝ) : Prop where
  cont : ContinuousOn (a.gap K σ) (Ioc 0 (a.τ E))
  initial : ∃ A : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), -A * t ^ 7 ≤ a.gap K σ t
  branches : ∀ l r : ℝ, 0 < l → l < r → r < a.τ E → ∃ J : Finset ℝ,
    ∀ t ∈ Ioo l r, t ∉ J → Branch a K t c σ

theorem Path.side {c : Family} (h : Path a K c σ) : Side a K σ := by
  refine ⟨h.cont, h.initial, ?_⟩
  intro l r hl hlr hr
  obtain ⟨J, hJ⟩ := h.branches l r hl hlr hr
  exact ⟨J, fun t ht hj => (hJ t ht hj).sign ⟨hl.trans ht.1, ht.2.trans hr⟩⟩

/-- The open model gives strictness if the fixed and measured asymmetry
rates at some match differ. No terminal strictness is assumed. -/
def StrictMatch (a : Arc M E) (K : ℝ → ℝ → ℝ → ℝ) (σ : ℝ) : Prop :=
  ∃ t ∈ Ioo 0 (a.τ E), ∃ h : Model a K t σ, deriv a.z t ≠ deriv h.zm t

theorem StrictMatch.nonidentity (h : StrictMatch a K σ) : Nonidentity a K := by
  obtain ⟨t, ht, m, he⟩ := h
  exact nonidentity_of_residual a ht (m.sign.2.2 he)

end Cubic

/-- The branch orders assumed in the direct cases of §12.7. Strictness
comes from the exterior or the left, respectively. -/
def BranchComparison (MI MO : ℝ → ℝ) (E : ℝ) : Prop :=
  ∃ (i : Cubic.Arc MI E) (o : Cubic.Arc MO E) (K : ℝ → ℝ → ℝ → ℝ),
    (Cubic.Path i K .ordinary 1 ∧ Cubic.Path o K .ordinary (-1) ∧ Cubic.StrictMatch o K (-1)) ∨
    (Cubic.Path i K .reflected 1 ∧ Cubic.Path o K .reflected (-1) ∧ Cubic.StrictMatch i K 1)

theorem BranchComparison.direct {MI MO : ℝ → ℝ} {E : ℝ} (h : BranchComparison MI MO E) :
    DirectComparison MI MO E := by
  obtain ⟨i, o, K, h⟩ := h
  rcases h with ⟨hi, ho, h⟩ | ⟨hi, ho, h⟩
  · exact ⟨i, o, K, hi.side, ho.side, Or.inr h.nonidentity⟩
  · exact ⟨i, o, K, hi.side, ho.side, Or.inl h.nonidentity⟩

/-- The conditional ordinary comparison in the subtraction order of
Theorem 4.8. The interface takes the contact through order two in the
same subtraction order. -/
theorem Cubic.ordinary {Mi Me : ℝ → ℝ} {E : ℝ}
    {i : Cubic.Arc Mi E} {e : Cubic.Arc Me E} {K : ℝ → ℝ → ℝ → ℝ}
    (hi : ContDiffAt ℝ 3 Mi E) (he : ContDiffAt ℝ 3 Me E)
    (hiK : Cubic.Path i K .ordinary 1) (heK : Cubic.Path e K .ordinary (-1))
    (hs : Cubic.StrictMatch e K (-1))
    (h0 : (Me - Mi) E = 0) (h1 : deriv (Me - Mi) E = 0)
    (h2 : iteratedDeriv 2 (Me - Mi) E = 0) :
    iteratedDeriv 3 (Me - Mi) E < 0 := by
  have h : BranchComparison Mi Me E := ⟨i, e, K, Or.inl ⟨hiK, heK, hs⟩⟩
  have hM : 0 < deriv Me E := by rw [e.energy.eq_of_nhds]; exact Real.exp_pos _
  have hneg : Mi - Me = -(Me - Mi) := (neg_sub _ _).symm
  have h0' : (Mi - Me) E = 0 := by rw [hneg, Pi.neg_apply, h0, neg_zero]
  have h1' : deriv (Mi - Me) E = 0 := by rw [hneg, deriv.neg, h1, neg_zero]
  have h2' : iteratedDeriv 2 (Mi - Me) E = 0 := by rw [hneg, iteratedDeriv_neg, h2, neg_zero]
  have hp := direct_positive h.direct hi he hM h0' h1' h2'
  rw [hneg, iteratedDeriv_neg, neg_pos] at hp
  exact hp

/-- The conditional reflected comparison in the subtraction order of
Theorem 4.11. -/
theorem Cubic.reflected {ML MR : ℝ → ℝ} {E : ℝ}
    {l : Cubic.Arc ML E} {r : Cubic.Arc MR E} {K : ℝ → ℝ → ℝ → ℝ}
    (hl : ContDiffAt ℝ 3 ML E) (hr : ContDiffAt ℝ 3 MR E)
    (hlK : Cubic.Path l K .reflected 1) (hrK : Cubic.Path r K .reflected (-1))
    (hs : Cubic.StrictMatch l K 1)
    (h0 : (ML - MR) E = 0) (h1 : deriv (ML - MR) E = 0)
    (h2 : iteratedDeriv 2 (ML - MR) E = 0) :
    0 < iteratedDeriv 3 (ML - MR) E := by
  have h : BranchComparison ML MR E := ⟨l, r, K, Or.inr ⟨hlK, hrK, hs⟩⟩
  have hM : 0 < deriv MR E := by rw [r.energy.eq_of_nhds]; exact Real.exp_pos _
  exact direct_positive h.direct hl hr hM h0 h1 h2

end FourCycles
