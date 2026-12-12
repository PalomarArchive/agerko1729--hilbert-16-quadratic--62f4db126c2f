module

public import FourCycles.JacobiCoordinates
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

/-!
# Endpoint estimates in §15

The curvature bound on the truncated flights gives both differentiated
endpoint estimates used in the integrations by parts of Lemma 15.3.
-/

noncomputable section

namespace FourCycles
namespace Jacobi

open Set Filter MeasureTheory
open scoped Topology

private theorem pole_upper {f d : ℝ → ℝ} {K p : ℝ}
    (hp : 0 < p) (hK : 0 ≤ K) (hc : f (1/2) = 0)
    (hd : ∀ x ∈ Ioc (0 : ℝ) (1/2), HasDerivAt f (d x) x)
    (hb : ∀ x ∈ Ioc (0 : ℝ) (1/2), -(K * x^(-p-1)) ≤ d x)
    {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) (1/2)) : f x ≤ K/p * x^(-p) := by
  let F := fun x : ℝ => f x - K/p * x^(-p)
  have hu : ∀ y ∈ Ioc (0 : ℝ) (1/2), HasDerivAt F (d y + K * y^(-p-1)) y := by
    intro y hy
    have hy' := Real.hasDerivAt_rpow_const (p := -p) (Or.inl hy.1.ne')
    convert! (hd y hy).sub (hy'.const_mul (K/p)) using 1
    field_simp
    ring
  have hm : MonotoneOn F (Ioc (0 : ℝ) (1/2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc _ _)
      (fun y hy => (hu y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hu y (interior_subset hy)).differentiableAt.differentiableWithinAt)
    intro y hy
    rw [(hu y (interior_subset hy)).deriv]
    linarith only [hb y (interior_subset hy)]
  have h := hm hx (show (1/2 : ℝ) ∈ Ioc 0 (1/2) by norm_num) hx.2
  have hh : 0 ≤ K/p * (1/2 : ℝ)^(-p) := by positivity
  unfold F at h
  rw [hc] at h
  linarith

private theorem pole_abs {f d : ℝ → ℝ} {K p : ℝ}
    (hp : 0 < p) (hK : 0 ≤ K) (hc : f (1/2) = 0)
    (hd : ∀ x ∈ Ioc (0 : ℝ) (1/2), HasDerivAt f (d x) x)
    (hb : ∀ x ∈ Ioc (0 : ℝ) (1/2), |d x| ≤ K * x^(-p-1))
    {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) (1/2)) : |f x| ≤ K/p * x^(-p) := by
  have hh := pole_upper (f := -f) (d := -d) hp hK (by simp only [Pi.neg_apply, hc, neg_zero])
    (fun y hy => (hd y hy).neg) (fun y hy => neg_le_neg (le_of_abs_le (hb y hy))) hx
  exact abs_le.mpr ⟨neg_le.mp hh, pole_upper hp hK hc hd (fun y hy => (abs_le.mp (hb y hy)).1) hx⟩

/-- Integrating a power bound in either direction from the turn. -/
theorem integrate_pole {f d : ℝ → ℝ} {K p : ℝ}
    (hp : 0 < p) (hK : 0 ≤ K) (hc : f (1/2) = 0)
    (hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt f (d x) x)
    (hb : ∀ x ∈ Ioo (0 : ℝ) 1, |d x| ≤ K * min x (1-x)^(-p-1)) :
    ∀ x ∈ Ioo (0 : ℝ) 1, |f x| ≤ K/p * min x (1-x)^(-p) := by
  intro x hx
  rcases le_total x (1/2) with hl | hr
  · rw [min_eq_left (by linarith)]
    have hsub : Ioc (0 : ℝ) (1/2) ⊆ Ioo 0 1 := fun y hy => ⟨hy.1, by linarith [hy.2]⟩
    refine pole_abs hp hK hc (fun y hy => hd y (hsub hy)) ?_ ⟨hx.1, hl⟩
    intro y hy
    simpa only [min_eq_left (show y ≤ 1-y by linarith [hy.2])] using hb y (hsub hy)
  · rw [min_eq_right (by linarith)]
    have hsub : ∀ y ∈ Ioc (0 : ℝ) (1/2), 1-y ∈ Ioo (0 : ℝ) 1 :=
      fun y hy => ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hh := pole_abs (f := fun y => f (1-y)) (d := fun y => -d (1-y))
      hp hK (by simpa only [show (1 : ℝ)-1/2 = 1/2 by norm_num] using hc) (by
        intro y hy
        convert! (hd _ (hsub y hy)).comp y ((hasDerivAt_id y).const_sub 1) using 1
        simp) (by
        intro y hy
        have hv := hb _ (hsub y hy)
        rw [sub_sub_cancel, min_eq_right (by linarith [hy.2])] at hv
        simpa only [abs_neg] using hv)
      (show 1-x ∈ Ioc (0 : ℝ) (1/2) by constructor <;> linarith [hx.2])
    simpa only [sub_sub_cancel] using hh

/-- Explicit differentiated bounds for the Taylor gap, singular only at the two endpoints. -/
theorem gap_poles {f Z : ℝ → ℝ} (h : CurvatureData f Z) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ x ∈ Ioo (0 : ℝ) 1, |Z x| ≤ K * min x (1-x)^(-(5/2 : ℝ))) :
    (∀ x ∈ Ioo (0 : ℝ) 1, |deriv (deriv (gap f)) x| ≤ 2*K/3 * min x (1-x)^(-(3/2 : ℝ))) ∧
    (∀ x ∈ Ioo (0 : ℝ) 1, |deriv (gap f) x| ≤ 4*K/3 * min x (1-x)^(-(1/2 : ℝ))) := by
  have h₂ := integrate_pole (p := 3/2) (by norm_num) hK h.second h.slope (by
    intro x hx
    have ha : |1-2*x| ≤ (1 : ℝ) := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
    rw [abs_mul, show -(3/2 : ℝ) - 1 = -(5/2 : ℝ) by norm_num]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans (hb x hx))
  rw [show K/(3/2) = 2*K/3 by ring] at h₂
  refine ⟨h₂, ?_⟩
  have h₁ := integrate_pole (p := 1/2) (by norm_num) (show 0 ≤ 2*K/3 by positivity)
    h.tangent (fun x hx => (h.diff₁ x hx).hasDerivAt) (by
      rw [show -(1/2 : ℝ) - 1 = -(3/2 : ℝ) by norm_num]
      exact h₂)
  rwa [show 2*K/3/(1/2) = 4*K/3 by ring] at h₁


theorem pole_decay {u K : ℝ} {F : ℝ → ℝ} {l : Filter ℝ}
    (hl : l ≤ 𝓝 u) (hnear : ∀ᶠ x in l, x ∈ Ioo (0 : ℝ) 1 ∧ |x-u| = min x (1-x))
    (n : ℕ) (hb : ∀ x ∈ Ioo (0 : ℝ) 1, |F x| ≤ K * min x (1-x) ^ (1/2 - (n : ℝ))) :
    Tendsto (fun x => (x-u)^n * F x) l (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => K * |x-u| ^ (1/2 : ℝ)) l (𝓝 0) := by
    have hc : Continuous (fun x : ℝ => K * |x-u| ^ (1/2 : ℝ)) := by fun_prop (disch := positivity)
    have hh := (hc.tendsto u).mono_left hl
    simpa using hh
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (.of_forall fun x => norm_nonneg _) ?_ ht
  filter_upwards [hnear] with x hx
  have hm : 0 < min x (1-x) := lt_min hx.1.1 (sub_pos.mpr hx.1.2)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, hx.2]
  calc
    _ ≤ min x (1-x)^n * (K * min x (1-x) ^ (1/2 - (n : ℝ))) :=
      mul_le_mul_of_nonneg_left (hb x hx.1) (pow_nonneg hm.le _)
    _ = _ := by rw [mul_left_comm, ← Real.rpow_natCast, ← Real.rpow_add hm, add_sub_cancel]

private theorem endpoint_decay {f Z : ℝ → ℝ} (h : CurvatureData f Z) {K u : ℝ}
    (hK : 0 ≤ K) (hb : ∀ x ∈ Ioo (0 : ℝ) 1, |Z x| ≤ K * min x (1-x)^(-(5/2 : ℝ)))
    {l : Filter ℝ} (hl : l ≤ 𝓝 u) (hu : u ∈ Icc (0 : ℝ) 1) (hval : f u = 0)
    (hn : ∀ᶠ x in l, x ∈ Ioo (0 : ℝ) 1 ∧ |x-u| = min x (1-x)) :
    EndpointDecay f u l := by
  obtain ⟨h₂, h₁⟩ := gap_poles h hK hb
  refine ⟨?_, ?_, ?_⟩
  · rw [← hval]
    refine (h.cont u hu).mono_left ?_
    exact le_inf hl (le_principal_iff.mpr (hn.mono fun _ hx => Ioo_subset_Icc_self hx.1))
  · have hh := pole_decay (F := deriv (gap f)) (K := 4*K/3) hl hn 1 (by
      convert! h₁ using 3
      norm_num)
    simpa only [pow_one] using hh
  · refine pole_decay (K := 2*K/3) hl hn 2 ?_
    convert! h₂ using 3
    norm_num

/-- Both singular boundary limits used in (15.3) from the curvature pole estimate. -/
theorem both_endpoints {f Z : ℝ → ℝ} (h : CurvatureData f Z) {K : ℝ}
    (hK : 0 ≤ K) (hb : ∀ x ∈ Ioo (0 : ℝ) 1, |Z x| ≤ K * min x (1-x)^(-(5/2 : ℝ)))
    (h₀ : f 0 = 0) (h₁ : f 1 = 0) :
    EndpointDecay f 0 (𝓝[>] 0) ∧ EndpointDecay f 1 (𝓝[<] 1) := by
  constructor
  · refine endpoint_decay h hK hb nhdsWithin_le_nhds (by norm_num) h₀ ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1/2 by norm_num)] with x hx
    refine ⟨⟨hx.1, by linarith [hx.2]⟩, ?_⟩
    rw [sub_zero, abs_of_pos hx.1, min_eq_left (by linarith [hx.2])]
  · refine endpoint_decay h hK hb nhdsWithin_le_nhds (by norm_num) h₁ ?_
    filter_upwards [Ioo_mem_nhdsLT (show (1/2 : ℝ) < 1 by norm_num)] with x hx
    refine ⟨⟨by linarith [hx.1], hx.2⟩, ?_⟩
    rw [abs_of_neg (sub_neg.mpr hx.2), neg_sub, min_eq_right (by linarith [hx.1])]

theorem Truncations.pole {J Z : ℝ → ℝ} {tE tEE : ℝ} (a : Truncations J Z tE tEE)
    (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : |Z x| ≤ a.C * min x (1-x)^(-(5/2 : ℝ)) := by
  apply le_of_tendsto (a.curvatureLim x hx).abs
  filter_upwards [a.bound, self_mem_nhdsWithin] with ε hε he
  have hm := lt_min hx.1 (sub_pos.mpr hx.2)
  exact (hε x hx).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hm (le_add_of_nonneg_left he.le) (by norm_num)) a.C_nonneg)


/-- Analytic estimate and single-flight identity at a singular section.
They may be obtained either from regular truncations or from the
outgoing and returning Wronskians separately. -/
structure GreenBounds (J Z : ℝ → ℝ) (tE tEE : ℝ) where
  flight : Flight J Z tE tEE
  C : ℝ
  C_nonneg : 0 ≤ C
  pole : ∀ x ∈ Ioo (0 : ℝ) 1, |Z x| ≤ C * min x (1-x)^(-(5/2 : ℝ))

def GreenBounds.ofTruncations {C : Columns} {J Z b : ℝ → ℝ} {tE tEE : ℝ}
    (h : C.Rate J Z b) (t : Truncations J Z tE tEE) (ht : 0 < tE)
    (hj : ContinuousOn J (Icc 0 1)) (hz : ContinuousOn Z (Ioo 0 1)) :
    GreenBounds J Z tE tEE :=
  ⟨h.flight t ht.ne' hj hz, t.C, t.C_nonneg, t.pole⟩

/-- The original singular flight with the normalized variation and
endpoint bounds. -/
structure SingularFlight (tE tEE : ℝ) where
  C : Columns
  J : ℝ → ℝ
  Z : ℝ → ℝ
  b : ℝ → ℝ
  rate : C.Rate J Z b
  jCont : ContinuousOn J (Icc 0 1)
  zCont : ContinuousOn Z (Ioo 0 1)
  green : GreenBounds J Z tE tEE
  tE_pos : 0 < tE
  wronskian : C.ρ = 1 / tE

variable {tE tiEE teEE : ℝ}

theorem SingularFlight.flight (i : SingularFlight tE tiEE) : Flight i.J i.Z tE tiEE :=
  i.green.flight

/-- The two slopes straddle one quarter, and the exterior turn data and
excess satisfy the numerical bounds of Lemmas 15.9 and 15.12. -/
structure ColumnEstimates (i : SingularFlight tE tiEE) (e : SingularFlight tE teEE) where
  κ : ℝ
  kappaSq : κ ^ 2 = 1 / 128
  kappaPos : 0 < κ
  nPos : 0 < -deriv e.J (1/2)
  nBound : -deriv e.J (1/2) < 5/12
  mBound : -deriv e.J (1/2) + 2 * κ < 4 * e.J (1/2)
  exteriorSlope : κ ^ 2 ≤ 1/4 - e.C.a e.C.τ
  interiorSlope : 1/4 < i.C.a i.C.τ
  excess : deriv (i.J - e.J) (1/2) < 3 * (1/6 - κ)^2

theorem ColumnEstimates.turnBounds {i : SingularFlight tE tiEE} {e : SingularFlight tE teEE}
    (h : ColumnEstimates i e) : Nonempty (TurnBounds (i.J - e.J)) := by
  have hc : (1/2 : ℝ) ∈ Ioo 0 1 := by norm_num
  have hn := (e.rate.pos (Ioo_subset_Icc_self hc)).ne'
  have hi := i.rate.slope i.C.turn
  have he := e.rate.slope e.C.turn
  rw [i.C.r_turn, Columns.invariant] at hi
  rw [e.C.r_turn, Columns.invariant] at he
  have hd : deriv (i.J - e.J) (1/2) = deriv i.J (1/2) - deriv e.J (1/2) :=
    ((i.rate.diff₀ _ hc).hasDerivAt.sub (e.rate.diff₀ _ hc).hasDerivAt).deriv
  have hdd : deriv (deriv (i.J - e.J)) (1/2) =
      deriv (deriv i.J) (1/2) - deriv (deriv e.J) (1/2) := by
    apply HasDerivAt.deriv
    refine ((i.rate.diff₁ _ hc).hasDerivAt.sub (e.rate.diff₁ _ hc).hasDerivAt).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hc.1 hc.2] with x hx
    exact ((i.rate.diff₀ x hx).hasDerivAt.sub (e.rate.diff₀ x hx).hasDerivAt).deriv
  refine ⟨⟨4 * e.J (1/2), -deriv e.J (1/2), i.J (1/2) / e.J (1/2) - 1,
    1/4 - e.C.a e.C.τ, i.C.a i.C.τ - 1/4, h.κ, deriv (deriv e.J) (1/2),
    h.kappaSq, h.kappaPos, h.nPos, h.nBound, h.mBound, h.exteriorSlope,
    sub_pos.mpr h.interiorSlope, h.excess, ?_, ?_, ?_⟩⟩
  · rw [Pi.sub_apply]
    field_simp
  · rw [he]
    ring
  · rw [hd, hdd, hi, add_sub_cancel]
    field_simp
    ring

/-- Data still needed from the physical orbit and the comparisons in §§14–15.
The endpoint rates, endpoint decay and Taylor integral are consequences. -/
structure ColumnPair (d3 : ℝ) where
  tE : ℝ
  tiEE : ℝ
  teEE : ℝ
  i : SingularFlight tE tiEE
  e : SingularFlight tE teEE
  duration : d3 = Real.exp (-e.C.t) * (tiEE - teEE)
  time : i.C.t = e.C.t
  launch : i.C.U 0 = e.C.U 0
  finish : i.C.V i.C.t = e.C.V e.C.t
  turnOrder : e.Z (1/2) < i.Z (1/2)
  estimates : e.J (1/2) < i.J (1/2) → Nonempty (ColumnEstimates i e)
  halfTests : ∀ σ (hσ : σ = -1 ∨ σ = 1), HalfTest (i.flight.half σ hσ) (e.flight.half σ hσ)

theorem ColumnPair.criterion {d3 : ℝ} (p : ColumnPair d3) : JacobiEnvelopeCriterion d3 := by
  have h₀ : p.i.J 0 = p.e.J 0 := by
    rw [p.i.rate.rate_start, p.e.rate.rate_start, p.launch, p.i.wronskian, p.e.wronskian]
  have h₁ : p.i.J 1 = p.e.J 1 := by
    rw [p.i.rate.rate_end, p.e.rate.rate_end, p.finish, p.time, p.i.wronskian, p.e.wronskian]
  have hc := flight_curvature p.i.flight p.e.flight
  have hK := add_nonneg p.i.green.C_nonneg p.e.green.C_nonneg
  have hb : ∀ x ∈ Ioo (0 : ℝ) 1, |(p.i.Z - p.e.Z) x| ≤
      (p.i.green.C + p.e.green.C) * min x (1-x)^(-(5/2 : ℝ)) := by
    intro x hx
    rw [Pi.sub_apply, add_mul]
    exact (abs_sub _ _).trans (add_le_add (p.i.green.pole x hx) (p.e.green.pole x hx))
  obtain ⟨hl, hr⟩ := both_endpoints hc hK hb (sub_eq_zero.mpr h₀) (sub_eq_zero.mpr h₁)
  refine ⟨⟨p.i.J, p.e.J, p.i.Z, p.e.Z, p.e.C.t, p.tE, p.tiEE, p.teEE,
    p.i.flight, p.e.flight, p.i.tE_pos, p.duration, h₀, h₁, p.turnOrder,
    hl, hr, ?_, p.halfTests⟩⟩
  intro h
  obtain ⟨b⟩ := p.estimates h
  exact b.turnBounds

/-- The high-slope conclusion of Theorem 15.18 for a matched column pair
satisfying the stated truncation and comparison conditions. -/
theorem ColumnPair.sign {d3 : ℝ} (p : ColumnPair d3) : d3 < 0 :=
  jacobi_envelope_sign p.criterion

end Jacobi
end FourCycles
