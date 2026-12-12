module

public import FourCycles.CubicProfiles
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-!
# Propagation of cubic velocity polynomials

The differential identities and regular model construction of Lemma 4.4.
Height derivatives and derivatives in elapsed flight time are kept distinct.
The existence of excursions from closure data, continuation to a pole and
the global parametrization of either comparison surface are separate steps.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace FourCycles.Cubic.Velocity

/-- A polynomial in signed velocity, with coefficients varying in height. -/
structure Coefficients where
  a₀ : ℝ → ℝ
  a₁ : ℝ → ℝ
  a₂ : ℝ → ℝ
  a₃ : ℝ

def Coefficients.value (p : Coefficients) (x v : ℝ) : ℝ :=
  p.a₀ x + p.a₁ x * v + p.a₂ x * v ^ 2 + p.a₃ * v ^ 3

def Coefficients.J (p : Coefficients) (x : ℝ) : ℝ := p.a₀ x / p.a₁ x ^ 2

/-- At a zero of W this identity imposes no division by a₁. -/
structure Propagates (p : Coefficients) (W : ℝ → ℝ) (x : ℝ) : Prop where
  force : p.a₀ x = W x * p.a₁ x
  constant : HasDerivAt p.a₀ (2 * p.a₂ x * W x) x
  linear : HasDerivAt p.a₁ (p.a₂ x + 3 * p.a₃ * W x) x
  quadratic : HasDerivAt p.a₂ (2 * p.a₃) x

variable {p : Coefficients} {W : ℝ → ℝ} {x v : ℝ}

theorem Coefficients.deriv_velocity (p : Coefficients) (x v : ℝ) :
    HasDerivAt (p.value x) (p.a₁ x + 2 * p.a₂ x * v + 3 * p.a₃ * v ^ 2) v := by
  have h := hasDerivAt_id' v
  apply (((((h.const_mul (p.a₁ x)).const_add (p.a₀ x)).add
    ((h.pow 2).const_mul (p.a₂ x))).add ((h.pow 3).const_mul p.a₃))).congr_deriv
  dsimp
  ring

theorem Propagates.deriv_height (h : Propagates p W x) (v : ℝ) :
    HasDerivAt (fun y => p.value y v)
      (2 * p.a₂ x * W x + (p.a₂ x + 3 * p.a₃ * W x) * v + 2 * p.a₃ * v ^ 2) x :=
  ((h.constant.add (h.linear.mul_const v)).add (h.quadratic.mul_const (v ^ 2))).add_const
    (p.a₃ * v ^ 3)

theorem Propagates.pde (h : Propagates p W x) (v : ℝ) :
    v * deriv (fun y => p.value y v) x = (v + W x) * deriv (p.value x) v - p.value x v := by
  rw [(h.deriv_height v).deriv, (p.deriv_velocity x v).deriv, Coefficients.value, h.force]
  ring

/-- Local conservation law for the return integral. -/
theorem Propagates.flux (h : Propagates p W x) (hne : p.value x v ≠ 0) :
    deriv (fun y => v / p.value y v) x = deriv (fun u => (u + W x) / p.value x u) v := by
  have hv := ((hasDerivAt_id' v).add_const (W x)).fun_div
    (p.deriv_velocity x v).differentiableAt.hasDerivAt hne
  have hx := (hasDerivAt_const x v).fun_div (h.deriv_height v).differentiableAt.hasDerivAt hne
  rw [hx.deriv, hv.deriv]
  rw [h.pde]
  ring

/-- The polynomial solves `f' = -f` in flight time. This also holds
at a regular turn with zero velocity. -/
theorem Propagates.along {X V : ℝ → ℝ} {t : ℝ}
    (h : Propagates p W (X t)) (hx : HasDerivAt X (V t) t)
    (hv : HasDerivAt V (-V t - W (X t)) t) :
    HasDerivAt (fun s => p.value (X s) (V s)) (-p.value (X t) (V t)) t := by
  have h0 := h.constant.comp t hx
  have h1 := (h.linear.comp t hx).mul hv
  have h2 := (h.quadratic.comp t hx).mul (hv.pow 2)
  have h3 := (hv.pow 3).const_mul p.a₃
  apply (((h0.add h1).add h2).add h3).congr_deriv
  unfold Coefficients.value
  dsimp
  rw [h.force]
  ring

/-- Exact endpoint relation, including a singular section when the
polynomial itself has a continuous endpoint value. -/
theorem propagation {X V : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn (fun t => p.value (X t) (V t)) (Icc a b))
    (hs : ∀ t ∈ Ioo a b, Propagates p W (X t) ∧
      HasDerivAt X (V t) t ∧ HasDerivAt V (-V t - W (X t)) t) :
    p.value (X b) (V b) = Real.exp (a - b) * p.value (X a) (V a) := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  let f := fun t => Real.exp t * p.value (X t) (V t)
  have h (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt f 0 t := by
    obtain ⟨hq, hx, hv⟩ := hs t ht
    apply ((Real.hasDerivAt_exp t).mul (hq.along hx hv)).congr_deriv
    ring
  obtain ⟨c, _, he⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hab
    (Real.continuous_exp.continuousOn.mul hc) h
  have heq := (eq_div_iff (sub_ne_zero.mpr hab.ne')).mp he
  rw [zero_mul] at heq
  rw [Real.exp_sub]
  unfold f at heq
  field_simp
  linarith only [heq]

/-- The coefficient ratio satisfies a Riccati equation. -/
theorem Propagates.ratio (h : Propagates p W x) (hne : p.a₁ x ≠ 0) :
    HasDerivAt p.J (-6 * p.a₃ * p.J x ^ 2) x := by
  apply (h.constant.div (h.linear.pow 2) (pow_ne_zero _ hne)).congr_deriv
  unfold Coefficients.J
  dsimp
  rw [h.force]
  field_simp
  ring

theorem force_deriv (h : ∀ᶠ y in 𝓝 x, Propagates p W y) (hne : p.a₁ x ≠ 0) :
    HasDerivAt W (p.J x * (p.a₂ x - 3 * p.a₃ * W x)) x := by
  have hx := h.self_of_nhds
  have he : W =ᶠ[𝓝 x] (p.a₀ / p.a₁) := by
    filter_upwards [h, hx.linear.continuousAt.eventually_ne hne] with y hy hn
    exact (eq_div_iff hn).mpr hy.force.symm
  apply ((hx.constant.div hx.linear hne).congr_of_eventuallyEq he).congr_deriv
  unfold Coefficients.J
  rw [hx.force]
  ring

theorem force_second (h : ∀ᶠ y in 𝓝 x, Propagates p W y) (hne : p.a₁ x ≠ 0) :
    HasDerivAt (deriv W) (9 * p.a₃ * p.J x * (2 / 9 - deriv W x)) x := by
  have hx := h.self_of_nhds
  have hW := force_deriv h hne
  have hd : deriv W =ᶠ[𝓝 x] fun y => p.J y * (p.a₂ y - 3 * p.a₃ * W y) := by
    filter_upwards [eventually_eventually_nhds.mpr h, hx.linear.continuousAt.eventually_ne hne]
      with y hy hn
    exact (force_deriv hy hn).deriv
  have ha := (hx.ratio hne).mul (hx.quadratic.sub (hW.const_mul (3 * p.a₃)))
  apply (ha.congr_of_eventuallyEq hd).congr_deriv
  rw [hW.deriv]
  dsimp
  ring

/-- Model slope with sign `-1` for ordinary and `1` for reflected. -/
def modelSlope (σ l j x : ℝ) := 2 / 9 + σ * (l * x + j) ^ (-(3 / 2 : ℝ))

theorem modelSlope_deriv {σ l j x : ℝ} (h : 0 < l * x + j) :
    HasDerivAt (modelSlope σ l j)
      (3 * l * (2 / 9 - modelSlope σ l j x) / (2 * (l * x + j))) x := by
  have hd := (((hasDerivAt_id' x).const_mul l).add_const j).rpow_const
    (p := -(3 / 2 : ℝ)) (Or.inl h.ne')
  apply ((hd.const_mul σ).const_add (2 / 9)).congr_deriv
  unfold modelSlope
  rw [Real.rpow_sub_one h.ne']
  field_simp
  ring

theorem modelSlope_power {l j x : ℝ} (h : 0 < l * x + j) :
    (2 / 9 - modelSlope (-1) l j x) ^ (-(2 / 3 : ℝ)) = l * x + j ∧
      Reflected.power (modelSlope 1 l j x) = l * x + j := by
  unfold modelSlope Reflected.power
  have he : ((l * x + j) ^ (-(3 / 2 : ℝ))) ^ (-(2 / 3 : ℝ)) = l * x + j := by
    rw [← Real.rpow_mul h.le]
    norm_num
  constructor <;> convert! he using 2 <;> ring

theorem model_curvature {l j : ℝ} (hh : 0 < l * x + j)
    (h : deriv W =ᶠ[𝓝 x] modelSlope (-1) l j) :
    iteratedDeriv 2 (Ordinary.power W) x = 0 := by
  have hc : Continuous (fun y : ℝ => l * y + j) := (continuous_const.mul continuous_id).add continuous_const
  have hp : Ordinary.power W =ᶠ[𝓝 x] (fun y => l * y + j) := by
    filter_upwards [h, hc.continuousAt.eventually (eventually_gt_nhds hh)] with y hy hp
    rw [Ordinary.power, hy, (modelSlope_power hp).1]
  rw [hp.iteratedDeriv_eq 2, iteratedDeriv_succ (n := 1), iteratedDeriv_one]
  have he : deriv (fun y => l * y + j) = fun _ => l := by
    funext y
    simp
  rw [he, deriv_const]

/-- The free constant A in (4.10) changes only the common scale of the
polynomial. Defining the coefficients this way allows W to vanish. -/
def construct (W : ℝ → ℝ) (σ l j A : ℝ) : Coefficients where
  a₀ := fun x => W x ^ 2 * (l * x + j) / A
  a₁ := fun x => W x * (l * x + j) / A
  a₂ := fun x => (modelSlope σ l j x * (l * x + j) + l * W x / 2) / A
  a₃ := l / (6 * A)

theorem construct_propagates {σ l j A : ℝ} (hf : 0 < l * x + j) (hA : 0 < A)
    (hW : HasDerivAt W (modelSlope σ l j x) x) :
    Propagates (construct W σ l j A) W x := by
  have h := ((hasDerivAt_id' x).const_mul l).add_const j
  have hd := modelSlope_deriv (σ := σ) hf
  constructor
  · unfold construct
    ring
  · apply (((hW.pow 2).mul h).div_const A).congr_deriv
    dsimp [construct]
    ring
  · apply ((hW.mul h).div_const A).congr_deriv
    dsimp [construct]
    ring
  · apply (((hd.mul h).add ((hW.const_mul l).div_const 2)).div_const A).congr_deriv
    dsimp [construct]
    field_simp
    ring

/-- The return integral for the fixed section polynomial. Use a signed
return velocity `n < 0` here. -/
def closure (f : ℝ → ℝ) (n p : ℝ) := ∫ v in n..p, v / f v

/-- Local implicit differentiation of the return integral (4.8).
Both endpoints vary and the polynomial is kept fixed. -/
theorem closure_energy {f L R : ℝ → ℝ} {E : ℝ}
    (hf : Continuous f) (hp : ∀ v ∈ uIcc (R E) (L E), f v ≠ 0)
    (hL : DifferentiableAt ℝ L E) (hR : DifferentiableAt ℝ R E)
    (hl : HasDerivAt (fun y => L y ^ 2 / 2) 1 E)
    (hc : ∀ᶠ y in 𝓝 E, closure f (R y) (L y) = 0) :
    HasDerivAt (fun y => R y ^ 2 / 2) (f (R E) / f (L E)) E := by
  have hr := hp _ (left_mem_uIcc : R E ∈ uIcc (R E) (L E))
  have hq := hp _ (right_mem_uIcc : L E ∈ uIcc (R E) (L E))
  let F := fun v => v / f v
  have hm : Measurable F := measurable_id.div hf.measurable
  have hu : ContinuousOn F (uIcc (R E) (L E)) := continuousOn_id.div hf.continuousOn hp
  have h := (intervalIntegral.integral_hasFDerivAt hu.intervalIntegrable
    hm.stronglyMeasurable.stronglyMeasurableAtFilter
    hm.stronglyMeasurable.stronglyMeasurableAtFilter
    (continuousAt_id.div hf.continuousAt hr) (continuousAt_id.div hf.continuousAt hq))
  have hd := h.comp_hasDerivAt E (hR.hasDerivAt.prodMk hL.hasDerivAt)
  change HasDerivAt (fun y => closure f (R y) (L y))
    (deriv L E * (L E / f (L E)) - deriv R E * (R E / f (R E))) E at hd
  have hh := hd.unique ((hasDerivAt_const E 0).congr_of_eventuallyEq hc)
  have h₁ := ((hL.hasDerivAt.pow 2).div_const 2).unique hl
  apply ((hR.hasDerivAt.pow 2).div_const 2).congr_deriv
  norm_num at h₁ ⊢
  field_simp at hh ⊢
  linarith only [hh, congrArg (fun x : ℝ => x * f (R E)) h₁]

/-- Velocity derivative with respect to kinetic energy. -/
def op (f : ℝ → ℝ) (v : ℝ) := deriv f v / v

def duration (f L R : ℝ → ℝ) (E : ℝ) :=
  Real.log (f (L E)) - Real.log (f (R E))

/-- Energy-parametrized endpoint motion at a regular section.
R is the signed return velocity. -/
structure Endpoints (f L R : ℝ → ℝ) (E : ℝ) : Prop where
  outgoing : 0 < L E
  returning : R E < 0
  initial : 0 < f (L E)
  terminal : 0 < f (R E)
  dL : HasDerivAt L (1 / L E) E
  dR : HasDerivAt R (f (R E) / (R E * f (L E))) E

variable {f L R : ℝ → ℝ} {E : ℝ}

theorem Endpoints.of_closure
    (hf : Continuous f) (hp : ∀ v ∈ uIcc (R E) (L E), 0 < f v)
    (hout : 0 < L E) (hret : R E < 0)
    (hL : DifferentiableAt ℝ L E) (hR : DifferentiableAt ℝ R E)
    (hl : HasDerivAt (fun y => L y ^ 2 / 2) 1 E)
    (hc : ∀ᶠ y in 𝓝 E, closure f (R y) (L y) = 0) : Endpoints f L R E := by
  have hinit := hp _ right_mem_uIcc
  have hterm := hp _ left_mem_uIcc
  have hr := closure_energy hf (fun v hv => (hp v hv).ne') hL hR hl hc
  refine ⟨hout, hret, hinit, hterm, hL.hasDerivAt.congr_deriv ?_, hR.hasDerivAt.congr_deriv ?_⟩
  · have hd := ((hL.hasDerivAt.pow 2).div_const 2).unique hl
    norm_num at hd
    field_simp
    linarith only [hd]
  · have hd := ((hR.hasDerivAt.pow 2).div_const 2).unique hr
    norm_num at hd
    field_simp [hret.ne] at hd ⊢
    linarith only [hd]

theorem Endpoints.duration_deriv (h : Endpoints f L R E) (hL : DifferentiableAt ℝ f (L E))
    (hR : DifferentiableAt ℝ f (R E)) :
    HasDerivAt (duration f L R) ((op f (L E) - op f (R E)) / f (L E)) E := by
  have hd := ((hL.hasDerivAt.comp E h.dL).log h.initial.ne').sub
    ((hR.hasDerivAt.comp E h.dR).log h.terminal.ne')
  apply hd.congr_deriv
  unfold op
  dsimp
  field_simp [h.initial.ne', h.terminal.ne', h.outgoing.ne', h.returning.ne]

private theorem op_differentiable {x : ℝ} (hx : x ≠ 0) (h : ContDiff ℝ 2 f) :
    DifferentiableAt ℝ (op f) x :=
  (h.differentiable_deriv_two x).div differentiableAt_id hx

/-- Formula (4.9). The two normalizations concern only the launch
under test. In a neighborhood the same section polynomial is used,
without imposing those normalizations on nearby launches. -/
theorem normalized_responses (hf : ContDiff ℝ 2 f)
    (he : ∀ᶠ x in 𝓝 E, Endpoints f L R x)
    (hl : L E ^ 2 - R E ^ 2 = 1) (hm : f (L E) = Real.exp (duration f L R E / 2)) :
    let τ := duration f L R
    let Q := Response.Q (τ E) (L E) (-R E)
    Response.T Q (deriv τ E) = op f (L E) - op f (R E) ∧
    Response.G Q (deriv τ E) (iteratedDeriv 2 τ E) =
      f (L E) * op (op f) (L E) - f (R E) * op (op f) (R E) -
        (op f (L E) ^ 2 - op f (R E) ^ 2) / 2 := by
  dsimp only
  have hd := hf.differentiable (by norm_num)
  have h := he.self_of_nhds
  have h₁ : deriv (duration f L R) =ᶠ[𝓝 E]
      fun y => (op f (L y) - op f (R y)) / f (L y) :=
    he.mono (fun x hx => (hx.duration_deriv (hd _) (hd _)).deriv)
  have hL := (op_differentiable h.outgoing.ne' hf).hasDerivAt.comp E h.dL
  have hR := (op_differentiable h.returning.ne hf).hasDerivAt.comp E h.dR
  have h₂ := (((hL.sub hR).div ((hd _).hasDerivAt.comp E h.dL) h.initial.ne').congr_of_eventuallyEq h₁)
  have hQ : Response.Q (duration f L R E) (L E) (-R E) = (f (L E))⁻¹ := by
    rw [Response.Q, neg_sq, hl, div_one, neg_div, Real.exp_neg, ← hm]
  rw [hQ, iteratedDeriv_succ (n := 1), iteratedDeriv_one, h₂.deriv, h₁.eq_of_nhds]
  constructor
  · unfold Response.T
    field_simp [h.initial.ne']
  · unfold Response.G
    dsimp only [Function.comp_apply, Pi.sub_apply]
    rw [show deriv f (L E) = op f (L E) * L E from (div_mul_cancel₀ _ h.outgoing.ne').symm]
    change _ = f (L E) * (deriv (op f) (L E) / L E) -
      f (R E) * (deriv (op f) (R E) / R E) - _
    field_simp [h.initial.ne', h.outgoing.ne', h.returning.ne]
    ring

end FourCycles.Cubic.Velocity
