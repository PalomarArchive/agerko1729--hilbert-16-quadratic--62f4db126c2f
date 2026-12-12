module

public import FourCycles.JacobiLimit
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section

/-!
# The two Jacobi columns of Lemma 15.2

Elapsed time is denoted by `s`. The two columns solve the linear equation
with damping one. Their difference is the velocity. The Wronskian and
column positivity results require only continuity at the endpoints.
-/

noncomputable section

namespace FourCycles.Jacobi

open Set Filter MeasureTheory
open scoped Topology

/-- Wronskian with the integrating factor for damping one. -/
def wr (U V : ℝ → ℝ) (s : ℝ) : ℝ := Real.exp s * (U s * deriv V s - deriv U s * V s)

/-- Lagrange's identity. The second column may have an inhomogeneous term. -/
theorem wronskian_deriv {U V : ℝ → ℝ} {s a b : ℝ}
    (hu : DifferentiableAt ℝ U s) (hv : DifferentiableAt ℝ V s)
    (huu : HasDerivAt (deriv U) (-deriv U s - a * U s) s)
    (hvv : HasDerivAt (deriv V) (-deriv V s - a * V s + b) s) :
    HasDerivAt (wr U V) (Real.exp s * U s * b) s := by
  convert! (Real.hasDerivAt_exp s).mul ((hu.hasDerivAt.mul hvv).sub (huu.mul hv.hasDerivAt)) using 1
  simp only [Pi.sub_apply, Pi.mul_apply]
  ring

/-- Ordinary turn, column data, and the positive Wronskian at the turn.
The identification of these columns with variations of a trajectory is
a separate hypothesis in applications. -/
structure Columns where
  t : ℝ
  τ : ℝ
  U : ℝ → ℝ
  V : ℝ → ℝ
  a : ℝ → ℝ
  turn : τ ∈ Ioo 0 t
  uCont : ContinuousOn U (Icc 0 t)
  vCont : ContinuousOn V (Icc 0 t)
  uDiff : ∀ s ∈ Ioo 0 t, DifferentiableAt ℝ U s
  vDiff : ∀ s ∈ Ioo 0 t, DifferentiableAt ℝ V s
  uEq : ∀ s ∈ Ioo 0 t, HasDerivAt (deriv U) (-deriv U s - a s * U s) s
  vEq : ∀ s ∈ Ioo 0 t, HasDerivAt (deriv V) (-deriv V s - a s * V s) s
  launch : V 0 = 0
  finish : U t = 0
  outgoing : ∀ s ∈ Ico 0 τ, V s < U s
  returning : ∀ s ∈ Ioc τ t, U s < V s
  atTurn : U τ = V τ
  ordinary : deriv U τ < deriv V τ
  positive : 0 < wr U V τ

namespace Columns

variable (C : Columns)

def ρ : ℝ := wr C.U C.V C.τ

def Y (s : ℝ) := C.U s + C.V s

def r (s : ℝ) := C.V s / C.Y s

def rate (s : ℝ) := C.ρ * Real.exp (-s) / C.Y s ^ 2

theorem wronskian {s : ℝ} (hs : s ∈ Ioo 0 C.t) : wr C.U C.V s = C.ρ := by
  have hd : ∀ s ∈ Ioo 0 C.t, HasDerivAt (wr C.U C.V) 0 s := by
    intro x hx
    simpa using wronskian_deriv (b := 0) (C.uDiff x hx) (C.vDiff x hx) (C.uEq x hx)
      (by simpa using C.vEq x hx)
  have hh : ∀ x y, x ∈ Ioo 0 C.t → y ∈ Ioo 0 C.t → x < y → wr C.U C.V x = wr C.U C.V y := by
    intro x y hx hy hxy
    have hd' := fun z (hz : z ∈ Icc x y) => hd z ⟨hx.1.trans_le hz.1, hz.2.trans_lt hy.2⟩
    obtain ⟨u, _, hu⟩ := exists_hasDerivAt_eq_slope _ (fun _ => 0) hxy
      (fun z hz => (hd' z hz).continuousAt.continuousWithinAt)
      (fun z hz => hd' z (Ioo_subset_Icc_self hz))
    rw [eq_div_iff (sub_pos.mpr hxy).ne', zero_mul] at hu
    linarith
  rcases lt_trichotomy s C.τ with h | rfl | h
  · exact hh s C.τ hs C.turn h
  · rfl
  · exact (hh C.τ s C.turn hs h).symm

private theorem determinant {s : ℝ} (hs : s ∈ Ioo 0 C.t) :
    C.U s * deriv C.V s - deriv C.U s * C.V s = C.ρ * Real.exp (-s) := by
  rw [← C.wronskian hs, wr, Real.exp_neg]
  field_simp

/-- Off the turn both column to velocity ratios are increasing. -/
theorem velocity_deriv {s : ℝ} (hs : s ∈ Ioo 0 C.t) (hn : C.U s ≠ C.V s) :
    HasDerivAt (C.V / (C.U - C.V)) (C.ρ * Real.exp (-s) / (C.U s - C.V s)^2) s ∧
    HasDerivAt (C.U / (C.U - C.V)) (C.ρ * Real.exp (-s) / (C.U s - C.V s)^2) s := by
  have a := (C.uDiff s hs).hasDerivAt
  have b := (C.vDiff s hs).hasDerivAt
  have hh : (C.U - C.V) s ≠ 0 := sub_ne_zero.mpr hn
  rw [← C.determinant hs]
  constructor
  · convert! b.div (a.sub b) hh using 1
    simp only [Pi.sub_apply]
    ring
  · convert! a.div (a.sub b) hh using 1
    simp only [Pi.sub_apply]
    ring

theorem columns_pos {s : ℝ} (hs : s ∈ Ioo 0 C.t) : 0 < C.U s ∧ 0 < C.V s := by
  have hp : 0 < C.ρ := C.positive
  rcases lt_trichotomy s C.τ with ht | rfl | ht
  · have hv := C.outgoing s ⟨hs.1.le, ht⟩
    have hsub : Icc (0 : ℝ) s ⊆ Icc 0 C.t := Icc_subset_Icc_right hs.2.le
    have hc : ContinuousOn (C.V / (C.U - C.V)) (Icc 0 s) :=
      (C.vCont.mono hsub).div ((C.uCont.sub C.vCont).mono hsub)
        (fun x hx => (sub_pos.mpr (C.outgoing x ⟨hx.1, hx.2.trans_lt ht⟩)).ne')
    have hm : StrictMonoOn (C.V / (C.U - C.V)) (Icc 0 s) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc
      rw [interior_Icc]
      intro x hx
      have hvel := C.outgoing x ⟨hx.1.le, hx.2.trans ht⟩
      rw [(C.velocity_deriv ⟨hx.1, hx.2.trans hs.2⟩ hvel.ne').1.deriv]
      exact div_pos (mul_pos hp (Real.exp_pos _)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hvel.ne'))
    have hh := hm ⟨le_rfl, hs.1.le⟩ ⟨hs.1.le, le_rfl⟩ hs.1
    simp only [Pi.div_apply, Pi.sub_apply, C.launch, zero_div] at hh
    have h := (div_pos_iff_of_pos_right (sub_pos.mpr hv)).mp hh
    exact ⟨h.trans hv, h⟩
  · have hd := C.determinant C.turn
    rw [C.atTurn] at hd
    have hh : 0 < C.V C.τ * (deriv C.V C.τ - deriv C.U C.τ) := by
      nlinarith only [hd, mul_pos hp (Real.exp_pos (-C.τ))]
    have h := pos_of_mul_pos_left hh (sub_nonneg.mpr C.ordinary.le)
    exact ⟨C.atTurn.symm ▸ h, h⟩
  · have hv := C.returning s ⟨ht, hs.2.le⟩
    have hsub : Icc s C.t ⊆ Icc (0 : ℝ) C.t := Icc_subset_Icc_left hs.1.le
    have hc : ContinuousOn (C.U / (C.U - C.V)) (Icc s C.t) :=
      (C.uCont.mono hsub).div ((C.uCont.sub C.vCont).mono hsub)
        (fun x hx => (sub_neg.mpr (C.returning x ⟨ht.trans_le hx.1, hx.2⟩)).ne)
    have hm : StrictMonoOn (C.U / (C.U - C.V)) (Icc s C.t) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc
      rw [interior_Icc]
      intro x hx
      have hvel := C.returning x ⟨ht.trans hx.1, hx.2.le⟩
      rw [(C.velocity_deriv ⟨hs.1.trans hx.1, hx.2⟩ hvel.ne).2.deriv]
      exact div_pos (mul_pos hp (Real.exp_pos _)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hvel.ne))
    have hh := hm ⟨le_rfl, hs.2.le⟩ ⟨hs.2.le, le_rfl⟩ hs.2
    simp only [Pi.div_apply, Pi.sub_apply, C.finish, zero_div] at hh
    rw [div_lt_iff_of_neg (sub_neg.mpr hv), zero_mul] at hh
    exact ⟨hh, hh.trans hv⟩


theorem t_pos : 0 < C.t := C.turn.1.trans C.turn.2

theorem launch_pos : 0 < C.U 0 := by simpa [C.launch] using C.outgoing 0 ⟨le_rfl, C.turn.1⟩

theorem finish_pos : 0 < C.V C.t := by simpa [C.finish] using C.returning C.t ⟨C.turn.2, le_rfl⟩

theorem y_pos {s : ℝ} (hs : s ∈ Icc 0 C.t) : 0 < C.Y s := by
  rcases eq_or_lt_of_le hs.1 with rfl | h₀
  · simpa [Y, C.launch] using C.launch_pos
  rcases eq_or_lt_of_le hs.2 with rfl | h₁
  · simpa [Y, C.finish] using C.finish_pos
  obtain ⟨hu, hv⟩ := C.columns_pos ⟨h₀, h₁⟩
  exact add_pos hu hv

theorem r_start : C.r 0 = 0 := by simp [r, C.launch]

theorem r_end : C.r C.t = 1 := by simp [r, Y, C.finish, C.finish_pos.ne']

theorem r_turn : C.r C.τ = 1/2 := by
  rw [r, Y, C.atTurn]
  have hh := (C.columns_pos C.turn).2
  field_simp
  ring

theorem rate_pos {s : ℝ} (hs : s ∈ Icc 0 C.t) : 0 < C.rate s :=
  div_pos (mul_pos C.positive (Real.exp_pos _)) (pow_pos (C.y_pos hs) _)

theorem r_deriv {s : ℝ} (hs : s ∈ Ioo 0 C.t) : HasDerivAt C.r (C.rate s) s := by
  have hu := (C.uDiff s hs).hasDerivAt
  have hv := (C.vDiff s hs).hasDerivAt
  convert! hv.div (hu.add hv) (C.y_pos (Ioo_subset_Icc_self hs)).ne' using 1
  simp only [rate, Y, Pi.add_apply, ← C.determinant hs]
  ring

theorem r_cont : ContinuousOn C.r (Icc 0 C.t) :=
  C.vCont.div (C.uCont.add C.vCont) (fun _ hs => (C.y_pos hs).ne')

theorem rate_cont : ContinuousOn C.rate (Icc 0 C.t) := by
  have h : Continuous (fun s : ℝ => C.ρ * Real.exp (-s)) := by fun_prop
  exact h.continuousOn.div ((C.uCont.add C.vCont).pow 2)
    (fun _ hs => pow_ne_zero 2 (C.y_pos hs).ne')

/-- The Jacobi coordinate is strictly increasing from zero to one. -/
theorem r_strictMono : StrictMonoOn C.r (Icc 0 C.t) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) C.r_cont
  rw [interior_Icc]
  intro s hs
  rw [(C.r_deriv hs).deriv]
  exact C.rate_pos (Ioo_subset_Icc_self hs)

theorem r_image : C.r '' Icc 0 C.t = Icc 0 1 := by
  apply Subset.antisymm
  · rintro _ ⟨s, hs, rfl⟩
    have h₀ := C.r_strictMono.monotoneOn ⟨le_rfl, C.t_pos.le⟩ hs hs.1
    have h₁ := C.r_strictMono.monotoneOn hs ⟨C.t_pos.le, le_rfl⟩ hs.2
    exact ⟨C.r_start ▸ h₀, C.r_end ▸ h₁⟩
  · simpa [C.r_start, C.r_end] using intermediate_value_Icc C.t_pos.le C.r_cont

theorem r_image_open : C.r '' Ioo 0 C.t = Ioo 0 1 := by
  apply Subset.antisymm
  · rintro _ ⟨s, hs, rfl⟩
    have h₀ := C.r_strictMono ⟨le_rfl, C.t_pos.le⟩ (Ioo_subset_Icc_self hs) hs.1
    have h₁ := C.r_strictMono (Ioo_subset_Icc_self hs) ⟨C.t_pos.le, le_rfl⟩ hs.2
    exact ⟨C.r_start ▸ h₀, C.r_end ▸ h₁⟩
  · intro x hx
    have hm : x ∈ C.r '' Icc 0 C.t := C.r_image.symm ▸ Ioo_subset_Icc_self hx
    obtain ⟨s, hs, he⟩ := hm
    refine ⟨s, ⟨hs.1.lt_of_ne ?_, hs.2.lt_of_ne ?_⟩, he⟩
    · rintro rfl
      exact hx.1.ne (C.r_start.symm.trans he)
    · rintro rfl
      exact hx.2.ne (he.symm.trans C.r_end)

theorem velocity {s : ℝ} (hs : s ∈ Icc 0 C.t) : C.U s - C.V s = (1 - 2*C.r s) * C.Y s := by
  have hy := (C.y_pos hs).ne'
  unfold r
  field_simp
  unfold Y
  ring


/-- A rate expressed in the new coordinate and the force curvature `b = W''`
expressed in elapsed time. -/
structure Rate (J Z b : ℝ → ℝ) : Prop where
  eqRate : ∀ s ∈ Icc 0 C.t, J (C.r s) = C.rate s
  diff₀ : ∀ y ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ J y
  diff₁ : ∀ y ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (deriv J) y
  diff₂ : ∀ y ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (deriv (deriv J)) y
  chain : ∀ s ∈ Ioo 0 C.t, HasDerivAt C.a (b s * (C.U s - C.V s)) s
  eqCurvature : ∀ s ∈ Ioo 0 C.t, Z (C.r s) = 2 * b s * C.Y s / J (C.r s)^2

private theorem Y_deriv {s : ℝ} (hs : s ∈ Ioo 0 C.t) :
    HasDerivAt C.Y (deriv C.U s + deriv C.V s) s :=
  (C.uDiff s hs).hasDerivAt.add (C.vDiff s hs).hasDerivAt

def invariant (J : ℝ → ℝ) (y : ℝ) :=
  1/4 + J y * deriv (deriv J) y / 2 - (deriv J y)^2 / 4

namespace Rate

variable {C} {J Z b : ℝ → ℝ}

theorem rate_start (h : C.Rate J Z b) : J 0 = C.ρ / (C.U 0)^2 := by
  simpa [C.r_start, rate, Y, C.launch] using h.eqRate 0 ⟨le_rfl, C.t_pos.le⟩

theorem rate_end (h : C.Rate J Z b) : J 1 = C.ρ * Real.exp (-C.t) / (C.V C.t)^2 := by
  simpa [C.r_end, rate, Y, C.finish] using h.eqRate C.t ⟨C.t_pos.le, le_rfl⟩

theorem pos (h : C.Rate J Z b) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 0 < J x := by
  rw [← C.r_image] at hx
  obtain ⟨s, hs, rfl⟩ := hx
  rw [h.eqRate s hs]
  exact C.rate_pos hs

private theorem basic (h : C.Rate J Z b) {s : ℝ} (hs : s ∈ Icc 0 C.t) :
    J (C.r s) * C.Y s^2 = C.ρ * Real.exp (-s) := by
  rw [h.eqRate s hs, rate, div_mul_cancel₀ _ (pow_ne_zero _ (C.y_pos hs).ne')]

theorem log_derivative (h : C.Rate J Z b) {s : ℝ} (hs : s ∈ Ioo 0 C.t) :
    2 * (deriv C.U s + deriv C.V s) = -(1 + deriv J (C.r s)) * C.Y s := by
  have hy : C.r s ∈ Ioo (0 : ℝ) 1 := by rw [← C.r_image_open]; exact ⟨s, hs, rfl⟩
  have hJ := (h.diff₀ _ hy).hasDerivAt.comp s (C.r_deriv hs)
  have ha := hJ.mul ((C.Y_deriv hs).pow 2)
  have hb := ((hasDerivAt_id s).neg.exp).const_mul C.ρ
  have he : (fun s => J (C.r s) * C.Y s^2) =ᶠ[𝓝 s] fun s => C.ρ * Real.exp (-s) := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with x hx
    exact h.basic (Ioo_subset_Icc_self hx)
  have hd := ha.unique (hb.congr_of_eventuallyEq he)
  simp only [Pi.pow_apply, Function.comp_apply, Pi.neg_apply, id_eq] at hd
  rw [← h.eqRate s (Ioo_subset_Icc_self hs)] at hd
  have hn : J (C.r s) * C.Y s ≠ 0 :=
    (mul_pos (h.pos (Ioo_subset_Icc_self hy)) (C.y_pos (Ioo_subset_Icc_self hs))).ne'
  apply mul_left_cancel₀ hn
  linear_combination hd + h.basic (Ioo_subset_Icc_self hs)

/-- Equation (15.2), the force slope expressed through the Jacobi rate. -/
theorem slope (h : C.Rate J Z b) {s : ℝ} (hs : s ∈ Ioo 0 C.t) :
    C.a s = invariant J (C.r s) := by
  have hy : C.r s ∈ Ioo (0 : ℝ) 1 := by rw [← C.r_image_open]; exact ⟨s, hs, rfl⟩
  have hJ := (h.diff₁ _ hy).hasDerivAt.comp s (C.r_deriv hs)
  have ha := ((C.uEq s hs).add (C.vEq s hs)).const_mul 2
  have hb := (hJ.const_add 1).neg.mul (C.Y_deriv hs)
  have he : (fun s => 2 * (deriv C.U s + deriv C.V s)) =ᶠ[𝓝 s]
      fun s => -(1 + deriv J (C.r s)) * C.Y s := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with x hx
    exact h.log_derivative hx
  have hd := ha.unique (hb.congr_of_eventuallyEq he)
  simp only [Function.comp_apply, Pi.neg_apply] at hd
  rw [← h.eqRate s (Ioo_subset_Icc_self hs)] at hd
  apply mul_left_cancel₀ (C.y_pos (Ioo_subset_Icc_self hs)).ne'
  have hl := h.log_derivative hs
  unfold invariant
  unfold Y at hd hl ⊢
  linear_combination - hd / 2 + (deriv J (C.r s) - 1) / 4 * hl


private theorem invariant_deriv (h : C.Rate J Z b) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (invariant J) (J y * deriv (deriv (deriv J)) y / 2) y := by
  have h₀ := (h.diff₀ y hy).hasDerivAt
  have h₁ := (h.diff₁ y hy).hasDerivAt
  have h₂ := (h.diff₂ y hy).hasDerivAt
  convert! (((h₀.mul h₂).div_const 2).const_add (1/4)).sub ((h₁.pow 2).div_const 4) using 1
  ring

/-- Differentiating the invariant gives the third-derivative identity on the
entire open flight, including the turn. -/
theorem curvature (h : C.Rate J Z b) (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (deriv (deriv J)) ((1 - 2*y) * Z y) y := by
  have hm : y ∈ C.r '' Ioo 0 C.t := C.r_image_open.symm ▸ hy
  obtain ⟨s, hs, rfl⟩ := hm
  have he : C.a =ᶠ[𝓝 s] invariant J ∘ C.r := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
    exact h.slope hr
  have hd := (h.chain s hs).unique
    (((h.invariant_deriv hy).comp s (C.r_deriv hs)).congr_of_eventuallyEq he)
  rw [C.velocity (Ioo_subset_Icc_self hs), ← h.eqRate s (Ioo_subset_Icc_self hs)] at hd
  have hn := (h.pos (Ioo_subset_Icc_self hy)).ne'
  convert! (h.diff₂ _ hy).hasDerivAt using 1
  rw [h.eqCurvature s hs]
  field_simp
  linear_combination 2 * hd

/-- Combining the coordinate proof with the singular truncation estimates yields
the complete single-flight law used by the envelope argument. -/
theorem flight (h : C.Rate J Z b) {tE tEE : ℝ}
    (a : Truncations J Z tE tEE) (ht : tE ≠ 0)
    (hc : ContinuousOn J (Icc 0 1)) (hz : ContinuousOn Z (Ioo 0 1)) : Flight J Z tE tEE :=
  a.flight ht hc hz h.diff₀ h.diff₁ h.curvature


private theorem kernel (h : C.Rate J Z b) {s : ℝ} (hs : s ∈ Ioo 0 C.t) :
    Real.exp s * C.U s * (-b s * C.V s^2) =
      -(C.ρ / 2) * (rawWeight Z (C.r s) * C.rate s) := by
  have hs' := Ioo_subset_Icc_self hs
  have hY := (C.y_pos hs').ne'
  have hJ : J (C.r s) ≠ 0 := by rw [h.eqRate s hs']; exact (C.rate_pos hs').ne'
  have hrho : C.ρ = Real.exp s * J (C.r s) * (C.Y s)^2 := by
    rw [mul_assoc, h.basic hs', Real.exp_neg]
    field_simp
  rw [← h.eqRate s hs', hrho, rawWeight, h.eqCurvature s hs]
  have hv : C.V s = C.r s * C.Y s := by rw [r, div_mul_cancel₀ _ hY]
  have hu : C.U s = (1 - C.r s) * C.Y s := by rw [sub_mul, one_mul, ← hv, Y, add_sub_cancel_right]
  rw [hu, hv]
  field_simp

/-- The inhomogeneous column is the derivative of the second Jacobi column
with respect to total duration. Its normalized Wronskian data encode the
moving right endpoint used in Lemma 15.3. -/
structure Variation (C : Columns) (J b X : ℝ → ℝ) (tE tEE : ℝ) : Prop where
  diff : ∀ s ∈ Ioo 0 C.t, DifferentiableAt ℝ X s
  ode : ∀ s ∈ Ioo 0 C.t,
    HasDerivAt (deriv X) (-deriv X s - C.a s * X s + (-b s * C.V s^2)) s
  cont : ContinuousOn (wr C.U X) (Icc 0 C.t)
  left : wr C.U X 0 = C.ρ * (-tEE / tE^2 - J 0)
  right : wr C.U X C.t = C.ρ * ((1 + deriv J 1)/2)

/-- Apply Green's identity and change variables to the Jacobi coordinate. -/
theorem green (h : C.Rate J Z b) {X : ℝ → ℝ} {tE tEE : ℝ}
    (hv : Variation C J b X tE tEE) (hz : ContinuousOn Z (Icc 0 1)) :
    2 * (1/2 + tEE / tE^2) = -2 * J 0 - deriv J 1 - ∫ x in (0 : ℝ)..1, rawWeight Z x := by
  have hrw : ContinuousOn (rawWeight Z) (Icc 0 1) := by
    have hc : Continuous (fun x : ℝ => x^2 * (1-x)) := by fun_prop
    exact hc.continuousOn.mul hz
  let K := fun s => (rawWeight Z ∘ C.r) s * C.rate s
  have hK : ContinuousOn K (Icc 0 C.t) :=
    (hrw.comp C.r_cont (by rw [← C.r_image]; exact mapsTo_image _ _)).mul C.rate_cont
  have hsub : (∫ s in (0 : ℝ)..C.t, K s) = ∫ x in (0 : ℝ)..1, rawWeight Z x := by
    have hs := C.t_pos.le
    have h₁ : ContinuousOn C.r (uIcc 0 C.t) := by rw [uIcc_of_le hs]; exact C.r_cont
    have h₂ : ∀ s ∈ Ioo (min 0 C.t) (max 0 C.t), HasDerivWithinAt C.r (C.rate s) (Ioi s) s := by
      rw [min_eq_left hs, max_eq_right hs]
      exact fun _ hx => (C.r_deriv hx).hasDerivWithinAt
    have h₃ : ContinuousOn C.rate (uIcc 0 C.t) := by rw [uIcc_of_le hs]; exact C.rate_cont
    have h₄ : ContinuousOn (rawWeight Z) (C.r '' uIcc 0 C.t) := by
      rw [uIcc_of_le hs, C.r_image]
      exact hrw
    simpa only [C.r_start, C.r_end] using intervalIntegral.integral_comp_mul_deriv'' h₁ h₂ h₃ h₄
  have hd : ∀ s ∈ Ioo 0 C.t, HasDerivAt (wr C.U X) (-(C.ρ / 2) * K s) s := by
    intro s hs
    rw [show -(C.ρ / 2) * K s = _ from (h.kernel hs).symm]
    exact wronskian_deriv (C.uDiff s hs) (hv.diff s hs) (C.uEq s hs) (hv.ode s hs)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le C.t_pos.le hv.cont hd
    ((hK.intervalIntegrable_of_Icc C.t_pos.le).const_mul _)
  rw [intervalIntegral.integral_const_mul, hsub, hv.left, hv.right] at he
  have hρ : C.ρ ≠ 0 := C.positive.ne'
  apply mul_left_cancel₀ hρ
  linear_combination -2 * he


private theorem extend {t : ℝ} (ht : 0 < t) {f g : ℝ → ℝ}
    (hc : ContinuousOn f (Icc 0 t)) (hc' : ContinuousOn g (Icc 0 t))
    (hfg : EqOn f g (Ioo 0 t)) : EqOn f g (Icc 0 t) :=
  hfg.of_subset_closure hc hc' Ioo_subset_Icc_self (by rw [closure_Ioo ht.ne])

/-- The boundary conditions at the moving end and at launch give the
normalized Wronskian values. The launch identity is the duration derivative
of `p p_t = 1/t_E`. -/
theorem variation (h : C.Rate J Z b) {X : ℝ → ℝ} {tE tEE : ℝ}
    (hU : ContinuousOn (deriv C.U) (Icc 0 C.t)) (hV : ContinuousOn (deriv C.V) (Icc 0 C.t))
    (hJ : ContinuousOn (deriv J) (Icc 0 1))
    (hX : ContinuousOn X (Icc 0 C.t)) (hXd : ContinuousOn (deriv X) (Icc 0 C.t))
    (hd : ∀ s ∈ Ioo 0 C.t, DifferentiableAt ℝ X s)
    (hdd : ∀ s ∈ Ioo 0 C.t,
      HasDerivAt (deriv X) (-deriv X s - C.a s * X s + (-b s * C.V s^2)) s)
    (hx₀ : X 0 = 0) (hxt : X C.t = -(deriv C.U C.t + deriv C.V C.t))
    (hp : C.U 0 * deriv X 0 + (deriv C.V 0)^2 = -C.ρ * (tEE / tE^2)) :
    Variation C J b X tE tEE := by
  have h₀ : (0 : ℝ) ∈ Icc 0 C.t := ⟨le_rfl, C.t_pos.le⟩
  have ht : C.t ∈ Icc 0 C.t := ⟨C.t_pos.le, le_rfl⟩
  have hw : EqOn (wr C.U C.V) (fun _ => C.ρ) (Icc 0 C.t) :=
    extend C.t_pos (Real.continuous_exp.continuousOn.mul ((C.uCont.mul hV).sub (hU.mul C.vCont)))
      continuousOn_const (fun _ hs => C.wronskian hs)
  have hcJ := hJ.comp C.r_cont (by rw [← C.r_image]; exact mapsTo_image _ _)
  have hl : EqOn (fun s => 2 * (deriv C.U s + deriv C.V s))
      (fun s => -(1 + deriv J (C.r s)) * C.Y s) (Icc 0 C.t) :=
    extend C.t_pos (continuousOn_const.mul (hU.add hV))
      ((continuousOn_const.add hcJ).neg.mul (C.uCont.add C.vCont)) (fun _ hs => h.log_derivative hs)
  refine ⟨hd, hdd,
    Real.continuous_exp.continuousOn.mul ((C.uCont.mul hXd).sub (hU.mul hX)), ?_, ?_⟩
  · have hd₀ : C.U 0 * deriv C.V 0 = C.ρ := by simpa [wr, C.launch] using hw h₀
    have hq : (deriv C.V 0)^2 = C.ρ * J 0 := by
      have hn := C.launch_pos.ne'
      rw [h.rate_start, ← hd₀]
      field_simp
    simp only [wr, hx₀, Real.exp_zero, mul_zero, sub_zero, one_mul]
    rw [hq] at hp
    linear_combination hp
  · have hlt := hl ht
    have hwt := hw ht
    simp only [C.r_end, Y, C.finish, zero_add] at hlt
    simp only [wr, C.finish, zero_mul, zero_sub] at hwt
    rw [wr, C.finish, hxt, ← hwt]
    linear_combination (Real.exp C.t * deriv C.U C.t / 2) * hlt

/-- A regular cut with third derivatives continuous up to its section
satisfies the hypotheses of the regular rearrangement theorem. -/
theorem regularFlight (h : C.Rate J Z b) {X : ℝ → ℝ} {tE tEE : ℝ}
    (hv : Variation C J b X tE tEE) (hz : ContinuousOn Z (Icc 0 1))
    (h₀ : ∀ y ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ J y)
    (h₁ : ∀ y ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (deriv J) y)
    (h₂ : ∀ y ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (deriv (deriv J)) y)
    (h₃ : ContinuousOn (deriv (deriv (deriv J))) (Icc 0 1)) :
    RegularFlight J Z tE tEE := by
  have hg : Continuous (fun y : ℝ => 1 - 2*y) := by fun_prop
  have hh : EqOn (deriv (deriv (deriv J))) (fun y : ℝ => (1 - 2*y)*Z y) (Icc 0 1) :=
    extend (by norm_num) h₃ (hg.continuousOn.mul hz) (fun x hx => (h.curvature x hx).deriv)
  refine ⟨h₀, h₁, ?_, hz, h.green hv hz⟩
  intro y hy
  have hd := (h₂ y hy).hasDerivAt
  rwa [hh hy] at hd

end Rate

end Columns

end FourCycles.Jacobi
