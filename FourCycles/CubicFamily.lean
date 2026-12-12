module

public import FourCycles.CubicVariations
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

@[expose] public section

/-!
# Differentiating a family of closed section polynomials

The hypothesis is a local, continuously differentiable family with
positive section polynomial, fixed duration and fixed difference of
endpoint energies. The second response and the closure equation are
differentiated here with both endpoints in motion. No existence of
such a family for given response data is asserted.
-/

noncomputable section

namespace FourCycles.Cubic.Closure

open Set MeasureTheory Filter
open scoped Topology

/-- Differentiation on a compact parameter rectangle supplies a uniform majorant. -/
theorem parameter_deriv {F : ℝ × ℝ → ℝ} {s : ℝ} {h : ℝ → ℝ}
    (hr : ∀ᶠ t in 𝓝 s, ∀ x ∈ Icc 0 1, ContDiffAt ℝ 1 F (t, x))
    (hh : ∀ x ∈ Icc 0 1, HasDerivAt (fun t => F (t, x)) (h x) s) :
    HasDerivAt (fun t => ∫ x in (0 : ℝ)..1, F (t, x)) (∫ x in (0 : ℝ)..1, h x) s := by
  let g := fun y => fderiv ℝ F y (1, 0)
  have hg {y : ℝ × ℝ} (hy : ContDiffAt ℝ 1 F y) : ContinuousAt g y :=
    (hy.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  have hd {t x : ℝ} (hy : ContDiffAt ℝ 1 F (t, x)) :
      HasDerivAt (fun w => F (w, x)) (g (t, x)) t :=
    (hy.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
  obtain ⟨a, b, hs, hu⟩ := mem_nhds_iff_exists_Ioo_subset.mp hr
  obtain ⟨l, hal, hls⟩ := exists_between hs.1
  obtain ⟨r, hsr, hrb⟩ := exists_between hs.2
  have hne : Icc l r ∈ 𝓝 s := Icc_mem_nhds hls hsr
  have hk {t x : ℝ} (ht : t ∈ Icc l r) (hx : x ∈ Icc 0 1) : ContDiffAt ℝ 1 F (t, x) :=
    hu ⟨hal.trans_le ht.1, ht.2.trans_lt hrb⟩ x hx
  have hgs : ContinuousOn g (Icc l r ×ˢ Icc 0 1) := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    exact (hg (hk ht hx)).continuousWithinAt
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hgs
  have hi (t : ℝ) (ht : t ∈ Icc l r) : IntervalIntegrable (fun x => F (t, x)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    intro x hx
    exact ((hk ht hx).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hj : IntervalIntegrable (fun x => g (s, x)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    intro x hx
    exact ((hg (hr.self_of_nhds x hx)).comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hder : HasDerivAt (fun t => ∫ x in (0 : ℝ)..1, F (t, x))
      (∫ x in (0 : ℝ)..1, g (s, x)) s := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun t x => F (t, x)) (F' := fun t x => g (t, x)) (bound := fun _ => B)
      hne ?_ (hi s ⟨hls.le, hsr.le⟩) (intervalIntegrable_iff.mp hj).1 ?_
      intervalIntegrable_const ?_).2
    · filter_upwards [hne] with t ht
      exact (intervalIntegrable_iff.mp (hi t ht)).1
    · filter_upwards with x hx t ht
      rw [uIoc_of_le zero_le_one] at hx
      exact hB (t, x) ⟨ht, Ioc_subset_Icc_self hx⟩
    · filter_upwards with x hx t ht
      rw [uIoc_of_le zero_le_one] at hx
      exact hd (hk ht (Ioc_subset_Icc_self hx))
  apply hder.congr_deriv
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le zero_le_one] at hx
  exact (hd (hr.self_of_nhds x hx)).unique (hh x hx)

/-- Coefficients and endpoints varying in one scalar parameter.
The return velocity `R` is signed. -/
structure Family where
  L : ℝ → ℝ
  R : ℝ → ℝ
  a₀ : ℝ → ℝ
  a₁ : ℝ → ℝ
  a₂ : ℝ → ℝ
  a₃ : ℝ → ℝ

namespace Family

variable (a : Family)

def coeff (s : ℝ) : Variation := ⟨0, a.a₀ s, a.a₁ s, a.a₂ s, a.a₃ s⟩
def f (s v : ℝ) := a.a₀ s + a.a₁ s * v + a.a₂ s * v ^ 2 + a.a₃ s * v ^ 3
def g (s speed : ℝ) : Variation :=
  ⟨speed * a.a₁ s, deriv a.a₀ s + 2 * speed * a.a₂ s,
    deriv a.a₁ s + 3 * speed * a.a₃ s, deriv a.a₂ s, deriv a.a₃ s⟩

theorem coeff_value (s : ℝ) : (a.coeff s).value = a.f s := by
  funext v
  simp [Variation.value, coeff, f]

structure Smooth (s : ℝ) : Prop where
  L : ContDiffAt ℝ 1 a.L s
  R : ContDiffAt ℝ 1 a.R s
  a₀ : ContDiffAt ℝ 1 a.a₀ s
  a₁ : ContDiffAt ℝ 1 a.a₁ s
  a₂ : ContDiffAt ℝ 1 a.a₂ s
  a₃ : ContDiffAt ℝ 1 a.a₃ s

def Positive (s : ℝ) : Prop := ∀ v ∈ Icc (a.R s) (a.L s), 0 < a.f s v
def Closed (s : ℝ) : Prop := (∫ v in a.R s..a.L s, v / a.f s v) = 0
def T (s : ℝ) := (a.coeff s).D (a.L s) - (a.coeff s).D (a.R s)
def G (s : ℝ) := a.f s (a.L s) * (a.coeff s).DD (a.L s) -
  a.f s (a.R s) * (a.coeff s).DD (a.R s) -
  ((a.coeff s).D (a.L s) ^ 2 - (a.coeff s).D (a.R s) ^ 2) / 2

variable {s : ℝ}

private def change (s v u : ℝ) :=
  deriv a.a₀ s + deriv a.a₁ s * v + deriv a.a₂ s * v ^ 2 + deriv a.a₃ s * v ^ 3 +
    (a.a₁ s + 2 * a.a₂ s * v + 3 * a.a₃ s * v ^ 2) * u

private theorem change_along {V : ℝ → ℝ} {u : ℝ}
    (h : a.Smooth s) (hv : HasDerivAt V u s) :
    HasDerivAt (fun t => a.f t (V t)) (a.change s (V s) u) s := by
  have h₀ := (h.a₀.differentiableAt one_ne_zero).hasDerivAt
  have h₁ := (h.a₁.differentiableAt one_ne_zero).hasDerivAt
  have h₂ := (h.a₂.differentiableAt one_ne_zero).hasDerivAt
  have h₃ := (h.a₃.differentiableAt one_ne_zero).hasDerivAt
  apply (((h₀.add (h₁.mul hv)).add (h₂.mul (hv.pow 2))).add (h₃.mul (hv.pow 3))).congr_deriv
  unfold change
  dsimp
  ring

/-- Chain rule in an endpoint moving in energy at speed u. -/
theorem along {V : ℝ → ℝ} {u : ℝ} (h : a.Smooth s)
    (hv : HasDerivAt V (u / V s) s) (hn : V s ≠ 0) :
    HasDerivAt (fun t => a.f t (V t)) ((a.g s u).value (V s)) s ∧
    HasDerivAt (fun t => (a.coeff t).D (V t)) ((a.g s u).D (V s)) s ∧
    HasDerivAt (fun t => (a.coeff t).DD (V t)) ((a.g s u).DD (V s)) s := by
  have h₁ := (h.a₁.differentiableAt one_ne_zero).hasDerivAt
  have h₂ := (h.a₂.differentiableAt one_ne_zero).hasDerivAt
  have h₃ := (h.a₃.differentiableAt one_ne_zero).hasDerivAt
  refine ⟨?_, ?_, ?_⟩
  · apply (a.change_along h hv).congr_deriv
    unfold change g Variation.value
    field_simp
    ring
  · simp only [Variation.D, coeff, neg_zero, zero_div, zero_add]
    apply (((h₁.div hv hn).add (h₂.const_mul 2)).add ((h₃.const_mul 3).mul hv)).congr_deriv
    unfold g
    dsimp
    field_simp
    ring
  · simp only [Variation.DD, coeff, mul_zero, zero_div, zero_sub]
    apply (((h₁.div (hv.pow 3) (pow_ne_zero _ hn)).neg).add ((h₃.const_mul 3).div hv hn)).congr_deriv
    unfold g
    dsimp
    field_simp
    ring

def width (s : ℝ) := a.L s - a.R s
def V (s x : ℝ) := a.R s + a.width s * x
def rate (s x : ℝ) := deriv a.R s + (deriv a.L s - deriv a.R s) * x
def J (q : ℝ × ℝ) := a.width q.1 * (a.V q.1 q.2 / a.f q.1 (a.V q.1 q.2))

theorem V_mem {x : ℝ} (hord : a.R s ≤ a.L s) (hx : x ∈ Icc 0 1) :
    a.V s x ∈ Icc (a.R s) (a.L s) := by
  have hp := sub_nonneg.mpr hord
  unfold V width
  constructor
  · linarith only [mul_nonneg hp hx.1]
  · linarith only [mul_le_mul_of_nonneg_left hx.2 hp]

theorem integral_V (s : ℝ) (f : ℝ → ℝ) :
    (∫ x in (0 : ℝ)..1, a.width s * f (a.V s x)) = ∫ v in a.R s..a.L s, f v := by
  rw [intervalIntegral.integral_const_mul]
  simpa only [V, width, smul_eq_mul, mul_zero, mul_one, add_zero, add_sub_cancel] using
    (intervalIntegral.smul_integral_comp_add_mul (a := (0 : ℝ)) (b := 1) f (a.width s) (a.R s))

theorem smooth_near (h : a.Smooth s) : ∀ᶠ t in 𝓝 s, a.Smooth t := by
  filter_upwards [h.L.eventually (by simp), h.R.eventually (by simp), h.a₀.eventually (by simp),
    h.a₁.eventually (by simp), h.a₂.eventually (by simp), h.a₃.eventually (by simp)]
    with t hl hr h₀ h₁ h₂ h₃
  exact ⟨hl, hr, h₀, h₁, h₂, h₃⟩

theorem J_smooth {x : ℝ} (hs : a.Smooth s) (hf : a.f s (a.V s x) ≠ 0) :
    ContDiffAt ℝ 1 a.J (s, x) := by
  have hp := hs.L.comp (s, x) contDiffAt_fst
  have hn := hs.R.comp (s, x) contDiffAt_fst
  have h₀ := hs.a₀.comp (s, x) contDiffAt_fst
  have h₁ := hs.a₁.comp (s, x) contDiffAt_fst
  have h₂ := hs.a₂.comp (s, x) contDiffAt_fst
  have h₃ := hs.a₃.comp (s, x) contDiffAt_fst
  have hv : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => a.V q.1 q.2) (s, x) :=
    hn.add ((hp.sub hn).mul contDiffAt_snd)
  have he : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => a.f q.1 (a.V q.1 q.2)) (s, x) :=
    ((h₀.add (h₁.mul hv)).add (h₂.mul (hv.pow 2))).add (h₃.mul (hv.pow 3))
  exact (hp.sub hn).mul (hv.div he hf)

private def flux (s u x : ℝ) := (a.V s x * a.rate s x - u) / a.f s (a.V s x)
private def flux' (s u x : ℝ) :=
  ((a.width s * a.rate s x + a.V s x * (deriv a.L s - deriv a.R s)) * a.f s (a.V s x) -
    (a.V s x * a.rate s x - u) * (a.a₁ s + 2 * a.a₂ s * a.V s x + 3 * a.a₃ s * a.V s x ^ 2) *
      a.width s) / a.f s (a.V s x) ^ 2
private def charge (s u x : ℝ) :=
  a.width s * ((a.g s u).weighted (a.V s x) / a.f s (a.V s x) ^ 2)

private theorem flux_deriv {x u : ℝ} (hf : a.f s (a.V s x) ≠ 0) :
    HasDerivAt (a.flux s u) (a.flux' s u x) x := by
  have hv : HasDerivAt (a.V s) (a.width s) x := by
    simpa only [mul_one] using! (((hasDerivAt_id' x).const_mul (a.width s)).const_add (a.R s))
  have hr : HasDerivAt (a.rate s) (deriv a.L s - deriv a.R s) x := by
    simpa only [mul_one] using! (((hasDerivAt_id' x).const_mul (deriv a.L s - deriv a.R s)).const_add
      (deriv a.R s))
  have he : HasDerivAt (fun y => a.f s (a.V s y))
      ((a.a₁ s + 2 * a.a₂ s * a.V s x + 3 * a.a₃ s * a.V s x ^ 2) * a.width s) x := by
    apply ((((hv.const_mul (a.a₁ s)).const_add (a.a₀ s)).add
      ((hv.pow 2).const_mul (a.a₂ s))).add ((hv.pow 3).const_mul (a.a₃ s))).congr_deriv
    dsimp
    ring
  apply (((hv.mul hr).sub_const u).fun_div he hf).congr_deriv
  unfold flux'
  dsimp
  ring

private theorem J_deriv {x u : ℝ} (hs : a.Smooth s) (hf : a.f s (a.V s x) ≠ 0) :
    HasDerivAt (fun t => a.J (t, x)) (a.flux' s u x - a.charge s u x) s := by
  have hr := (hs.R.differentiableAt one_ne_zero).hasDerivAt
  have hw : HasDerivAt a.width (deriv a.L s - deriv a.R s) s :=
    (hs.L.differentiableAt one_ne_zero).hasDerivAt.sub hr
  have hv : HasDerivAt (fun t => a.V t x) (a.rate s x) s := hr.add (hw.mul_const x)
  apply (hw.mul (hv.fun_div (a.change_along hs hv) hf)).congr_deriv
  unfold flux' charge change Variation.weighted g
  dsimp
  field_simp
  ring

/-- The integral of `v g / f²` vanishes. Passing to a fixed interval
makes the motion of the endpoints a flux term. Its primitive vanishes
at both ends because their energy derivatives agree. -/
theorem closure_deriv {u : ℝ} (hs : a.Smooth s) (hord : a.R s < a.L s)
    (hp : ∀ᶠ t in 𝓝 s, a.Positive t) (hc : ∀ᶠ t in 𝓝 s, a.Closed t)
    (hL : a.L s * deriv a.L s = u) (hR : a.R s * deriv a.R s = u) :
    (∫ v in a.R s..a.L s, (a.g s u).weighted v / a.f s v ^ 2) = 0 := by
  have hh : ∀ᶠ t in 𝓝 s, ∀ x ∈ Icc 0 1, ContDiffAt ℝ 1 a.J (t, x) := by
    filter_upwards [a.smooth_near hs, hp, hs.R.continuousAt.eventually_lt hs.L.continuousAt hord]
      with t ht hpf hlt x hx
    exact a.J_smooth ht (hpf _ (a.V_mem hlt.le hx)).ne'
  have hk (x : ℝ) (hx : x ∈ Icc 0 1) : a.f s (a.V s x) ≠ 0 :=
    (hp.self_of_nhds _ (a.V_mem hord.le hx)).ne'
  have hd := parameter_deriv hh (fun x hx => a.J_deriv (u := u) hs (hk x hx))
  have hz : (fun t => ∫ x in (0 : ℝ)..1, a.J (t, x)) =ᶠ[𝓝 s] (fun _ => 0) := by
    filter_upwards [hc] with t ht
    exact (a.integral_V t (fun v => v / a.f t v)).trans ht
  have hzero := hd.unique ((hasDerivAt_const s 0).congr_of_eventuallyEq hz)
  have hne (x : ℝ) (hx : x ∈ Icc 0 1) : a.f s (a.V s x) ^ 2 ≠ 0 := pow_ne_zero _ (hk x hx)
  have hv : Continuous (a.V s) := by unfold V; fun_prop
  have hr : Continuous (a.rate s) := by unfold rate; fun_prop
  have he : Continuous (a.f s) := by unfold f; fun_prop
  have hg : Continuous (a.g s u).weighted := by unfold Variation.weighted; fun_prop
  have h₁ : IntervalIntegrable (a.flux' s u) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    unfold flux'
    fun_prop (disch := assumption)
  have h₂ : IntervalIntegrable (a.charge s u) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    unfold charge
    fun_prop (disch := assumption)
  have hflux : (∫ x in (0 : ℝ)..1, a.flux' s u x) = a.flux s u 1 - a.flux s u 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ h₁
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    exact a.flux_deriv (hk x hx)
  have hb : a.flux s u 1 - a.flux s u 0 = 0 := by simp [flux, rate, V, width, hL, hR]
  rw [intervalIntegral.integral_sub h₁ h₂, hflux, hb, zero_sub, neg_eq_zero] at hzero
  exact (a.integral_V s (fun v => (a.g s u).weighted v / a.f s v ^ 2)).symm.trans hzero

/-- A normalized family at fixed duration passing through the section
datum `c`. The two energy endpoints need not be fixed. -/
structure Through (s : ℝ) {z : ℝ} (c : Coordinates z) : Prop where
  smooth : a.Smooth s
  outgoing : a.L s = c.p
  returning : a.R s = -c.n
  polynomial : a.coeff s = c.coeff
  positive : ∀ᶠ t in 𝓝 s, a.Positive t
  closed : ∀ᶠ t in 𝓝 s, a.Closed t
  normalized : (fun t => a.L t ^ 2 - a.R t ^ 2) =ᶠ[𝓝 s] fun _ => 1
  fixedL : (fun t => a.f t (a.L t)) =ᶠ[𝓝 s] fun _ => c.E
  fixedR : (fun t => a.f t (a.R t)) =ᶠ[𝓝 s] fun _ => c.M

variable {a} {z u t : ℝ} {c : Coordinates z}

theorem Through.value (h : a.Through s c) : a.f s = c.f := by
  rw [← a.coeff_value s, h.polynomial, c.coeff_value]

theorem Through.base (h : a.Through s c) :
    c.Positive ∧ c.Closed ∧ a.T s = c.T ∧ a.G s = c.G := by
  have h₁ := h.positive.self_of_nhds
  have h₂ := h.closed.self_of_nhds
  unfold Positive at h₁
  unfold Closed at h₂
  rw [h.outgoing, h.returning, h.value] at h₁ h₂
  refine ⟨h₁, h₂, ?_, ?_⟩
  · rw [T, h.polynomial, h.outgoing, h.returning]
    rfl
  · rw [G, h.polynomial, h.outgoing, h.returning, h.value, c.end_values.1, c.end_values.2]
    rfl

/-- Linearization for any direction in the two response parameters. -/
theorem Through.linearized (h : a.Through s c) (hu : HasDerivAt (fun y => a.R y ^ 2 / 2) u s)
    (ht : HasDerivAt a.T t s) :
    c.Linearized (a.g s u) u t ∧ HasDerivAt a.G (c.S (a.g s u) - t * c.coeff.D (-c.n)) s := by
  have hL := (h.smooth.L.differentiableAt one_ne_zero).hasDerivAt
  have hR := (h.smooth.R.differentiableAt one_ne_zero).hasDerivAt
  have hpl : 0 < a.L s := h.outgoing.symm ▸ c.p_pos
  have hmi : a.R s < 0 := h.returning.symm ▸ neg_neg_of_pos c.n_pos
  have hU : a.R s * deriv a.R s = u := by
    have he := ((hR.pow 2).div_const 2).unique hu
    norm_num at he
    linarith only [he]
  have hV : a.L s * deriv a.L s = u := by
    have he := ((hL.pow 2).sub (hR.pow 2)).unique
      ((hasDerivAt_const s 1).congr_of_eventuallyEq h.normalized)
    norm_num at he
    linarith only [he, hU]
  have hr := hR.congr_deriv ((eq_div_iff hmi.ne).mpr (mul_comm _ _ |>.trans hU))
  have hl := hL.congr_deriv ((eq_div_iff hpl.ne').mpr (mul_comm _ _ |>.trans hV))
  obtain ⟨fl, dl, ddl⟩ := a.along h.smooth hl hpl.ne'
  obtain ⟨fr, dr, ddr⟩ := a.along h.smooth hr hmi.ne
  have hLF := (hasDerivAt_const s c.E).congr_of_eventuallyEq h.fixedL
  have hRF := (hasDerivAt_const s c.M).congr_of_eventuallyEq h.fixedR
  have hfirst := (dl.sub dr).unique ht
  rw [h.outgoing, h.returning] at hfirst
  constructor
  · refine ⟨?_, ?_, ?_, hfirst, ?_⟩
    · rw [← h.polynomial]
      rfl
    · rw [← h.outgoing, ← (a.g s u).regular hpl.ne', fl.unique hLF, mul_zero]
    · rw [← h.returning, ← (a.g s u).regular hmi.ne, fr.unique hRF, mul_zero]
    · unfold Coordinates.moment
      rw [← h.outgoing, ← h.returning, ← h.value]
      exact a.closure_deriv h.smooth (hmi.trans hpl) h.positive h.closed hV hU
  · apply (((hLF.mul ddl).sub (hRF.mul ddr)).sub (((dl.pow 2).sub (dr.pow 2)).div_const 2)).congr_deriv
    dsimp
    rw [h.polynomial, h.outgoing, h.returning, h.value, c.end_values.1, c.end_values.2, ← hfirst]
    unfold Coordinates.S Coordinates.T
    ring

/-- Formula (4.18) with an arbitrary parameter velocity. -/
theorem Through.derivative (h : a.Through s c)
    (hu : HasDerivAt (fun y => a.R y ^ 2 / 2) u s) (ht : HasDerivAt a.T t s) :
    HasDerivAt a.G
      (-u * (2 * (c.p + c.n) * c.a₀ * c.d ^ 4 * c.coeff.a₁ / (c.p * c.n)) * c.w.secondRatio +
        t * (c.a₀ * c.d ^ 2 * c.w.firstRatio)) s := by
  obtain ⟨hl, hd⟩ := h.linearized hu ht
  exact hd.congr_deriv (c.linearized_response h.base.1 h.base.2.1 hl)

/-- The basic change of variable from the asymmetry to the return energy. -/
theorem terminal_deriv {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun y : ℝ => (1 - y) ^ 2 / (8 * y)) (-(1 - z ^ 2) / (8 * z ^ 2)) z := by
  have hy := hasDerivAt_id' z
  apply (((hy.const_sub 1).pow 2).div (hy.const_mul 8) (by positivity)).congr_deriv
  dsimp
  field_simp
  ring

end Family

/-- A smooth family at fixed duration and first response, parametrized
by asymmetry. The response G on this family agrees with the fitted
second response as a germ. -/
structure AlongZ (z T : ℝ) (Γ : ℝ → ℝ) where
  c : Coordinates z
  a : Family
  through : a.Through z c
  energy : (fun y => a.R y ^ 2 / 2) =ᶠ[𝓝 z] fun y => (1 - y) ^ 2 / (8 * y)
  first : a.T =ᶠ[𝓝 z] fun _ => T
  second : Γ =ᶠ[𝓝 z] a.G

theorem AlongZ.derivative {z T : ℝ} {Γ : ℝ → ℝ} (f : AlongZ z T Γ) :
    HasDerivAt Γ ((1 - z ^ 2) / (8 * z ^ 2) *
      (2 * (f.c.p + f.c.n) * f.c.a₀ * f.c.d ^ 4 * f.c.coeff.a₁ / (f.c.p * f.c.n)) *
        f.c.w.secondRatio) z := by
  have h := f.through.derivative ((Family.terminal_deriv f.c.z_pos).congr_of_eventuallyEq f.energy)
    ((hasDerivAt_const z T).congr_of_eventuallyEq f.first)
  simpa only [neg_div, neg_neg, zero_mul, add_zero] using h.congr_of_eventuallyEq f.second

theorem AlongZ.pos {z T : ℝ} {Γ : ℝ → ℝ} (f : AlongZ z T Γ) (h₁ : 0 < f.c.coeff.a₁) :
    0 < deriv Γ z := by
  obtain ⟨hf, hc, _⟩ := f.through.base
  let q : Regular z (deriv Γ z) :=
    ⟨f.c.w, f.c.admissible hf, (f.c.closed_iff hf).mp hc, f.c.z_pos, f.c.z_lt_one,
      f.c.a₀, f.c.coeff.a₁, f.c.d, f.c.p, f.c.n, f.c.a₀_pos, h₁, f.c.d_pos,
      f.c.p_pos, f.c.n_pos, f.derivative.deriv⟩
  exact q.pos

theorem AlongZ.flat {z T : ℝ} {Γ : ℝ → ℝ} (f : AlongZ z T Γ) (hb : f.c.b = 3 * z) :
    HasDerivAt Γ 0 z := by
  have h₁ : f.c.coeff.a₁ = 0 := by simp [Coordinates.coeff, hb]
  simpa only [h₁, mul_zero, zero_div, zero_mul] using f.derivative

/-- Variation in T with z and duration fixed. Smooth continuation
at an endpoint of the family is an explicit hypothesis. -/
structure AlongT (z T : ℝ) (Γ : ℝ → ℝ) where
  c : Coordinates z
  a : Family
  through : a.Through T c
  energy : a.R =ᶠ[𝓝 T] fun _ => -c.n
  first : a.T =ᶠ[𝓝 T] fun y => y
  second : Γ =ᶠ[𝓝 T] a.G

theorem AlongT.derivative {z T : ℝ} {Γ : ℝ → ℝ} (f : AlongT z T Γ) :
    HasDerivAt Γ (f.c.a₀ * f.c.d ^ 2 * f.c.w.firstRatio) T := by
  have he : (fun y => f.a.R y ^ 2 / 2) =ᶠ[𝓝 T] fun _ => (-f.c.n) ^ 2 / 2 := by
    filter_upwards [f.energy] with y hy
    rw [hy]
  have h := f.through.derivative ((hasDerivAt_const T _).congr_of_eventuallyEq he)
    ((hasDerivAt_id' T).congr_of_eventuallyEq f.first)
  simpa only [neg_zero, zero_mul, one_mul, zero_add] using h.congr_of_eventuallyEq f.second

theorem AlongT.lower {z T : ℝ} {Γ : ℝ → ℝ} (f : AlongT z T Γ) :
    4 * f.c.a₀ * f.c.d ^ 2 < deriv Γ T := by
  obtain ⟨hf, hc, _⟩ := f.through.base
  have h := (f.c.w.ratios (f.c.admissible hf) ((f.c.closed_iff hf).mp hc)).2
  rw [f.derivative.deriv]
  linarith only [mul_lt_mul_of_pos_left h (mul_pos f.c.a₀_pos (pow_pos f.c.d_pos 2))]

/-- The stronger pole estimate of Proposition 4.5. -/
theorem AlongT.pole {z T : ℝ} {Γ : ℝ → ℝ} (f : AlongT z T Γ) (hb : f.c.b = 3 * z) :
    max 0 (2 * Γ T / T + z * f.c.E) < deriv Γ T := by
  obtain ⟨hf, hc, hT, hG⟩ := f.through.base
  have hw : f.c.w.b = 3 * z := by
    have hm := f.c.mirror
    rw [hb] at hm
    nlinarith only [hm, f.c.z_pos, f.c.w.b_pos]
  have hT' : f.c.T = T := hT.symm.trans f.first.eq_of_nhds
  have hG' : f.c.G = Γ T := hG.symm.trans f.second.eq_of_nhds.symm
  have hv := f.c.pole_identity hb
  rw [hT', hG'] at hv
  let q : Pole z (Γ T) T f.c.E (deriv Γ T) :=
    ⟨f.c.w, f.c.admissible hf, (f.c.closed_iff hf).mp hc, hw, f.c.z_pos, f.c.z_lt_one,
      f.c.a₀, f.c.d, f.c.a₀_pos, f.c.d_pos, f.derivative.deriv, hv⟩
  exact q.lower

end FourCycles.Cubic.Closure
