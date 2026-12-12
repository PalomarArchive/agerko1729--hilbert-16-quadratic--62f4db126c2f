module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import FourCycles.CubicOrders

@[expose] public section

/-!
# Rate order for ordinary cubic models

This module gives the direct comparisons in terms of earlier profile
orders. In the ordinary case the extra geometric hypothesis is the
component property for asymmetries of §3. In the reflected case the
inputs concern the initial entry, normalized forces at stationary
matches, and boundary branches.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace FourCycles
namespace Cubic
namespace Ordinary

/-- Above the comparison slope 2/9 the inhomogeneous coefficient of
the first response variation increases with asymmetry. -/
theorem B_deriv_pos {u t : ℝ} (hu : 0 < u) (hu' : u < 1)
    (hs : 0 < zStar t) (hle : zStar t ≤ u) : 0 < deriv (Response.B t) u := by
  have hm : 0 < 1 - u := sub_pos.mpr hu'
  have he := Real.exp_pos (t / 2)
  have hc : (1 - u) ^ 3 * Real.exp (t / 2) ^ 2 ≤ (1 + u) ^ 3 := by
    rw [pow_two, ← Real.exp_add, add_halves]
    calc
      _ ≤ (1 - zStar t) ^ 3 * Real.exp t := by gcongr
      _ = (1 + zStar t) ^ 3 := (zStar_cube t).symm
      _ ≤ _ := by gcongr
  have hd : Real.exp (t / 2) / (1 + u) ^ 3 ≤ Real.exp (-t / 2) / (1 - u) ^ 3 := by
    rw [neg_div, Real.exp_neg]
    field_simp
    linarith only [hc]
  rw [(Quarter.B_deriv t hu hu').deriv]
  have hh := mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ 1 + 3 * u)
  have hp : 0 < Real.exp (t / 2) / (1 + u) ^ 3 := by positivity
  simp only [div_eq_mul_inv] at hh hp ⊢
  linarith only [hh, hp]

/-- The coefficient of the asymmetry gap in the first variation
comparison is positive on the ordinary data range. -/
theorem coefficient_pos {v z t T : ℝ} (hv : 0 < v) (hvz : v ≤ z) (hz : z < 1)
    (hvs : v ≤ zStar t) (ht : TStar t ≤ T) :
    0 < dd (Response.B t) v z + T / (2 * v * z) := by
  have hs := hv.trans_le hvs
  have hss := zStar_lt_one t
  have hz0 := hv.trans_le hvz
  have hT : 0 < T := lt_of_lt_of_le (by unfold TStar; positivity) ht
  have he := Real.exp_pos (t / 2)
  obtain ⟨u, hu, heq⟩ := dd_eq_deriv hvz (fun u hu =>
    (Quarter.B_deriv t (hv.trans_le hu.1) (hu.2.trans_lt hz)).differentiableAt)
  have hu0 := hv.trans_le hu.1
  have hu1 := hu.2.trans_lt hz
  rw [heq]
  rcases le_or_gt (zStar t) (1 / 3) with hsmall | hlarge
  · have hp : 0 < deriv (Response.B t) u := by
      rcases le_total u (zStar t) with h | h
      · exact (B_lower t hu0 hu1).2 (h.trans hsmall)
      · exact B_deriv_pos hu0 hu1 hs h
    positivity
  · have hpoly : 0 < 24 * zStar t - (1 + zStar t) ^ 3 := by
      have hh := pow_lt_pow_left₀ (show 1 + zStar t < 2 by linarith)
        (by positivity) (by decide : (3 : ℕ) ≠ 0)
      linarith only [hh, hlarge]
    have h1 : zStar t * Real.exp (t / 2) < TStar t := by
      unfold TStar
      apply (lt_div_iff₀ (by positivity)).mpr
      linarith only [mul_pos (mul_pos hs he) hpoly]
    have h2 : Real.exp (t / 2) / 2 < T / (2 * v * z) := by
      apply (lt_div_iff₀ (by positivity)).mpr
      linarith only [h1, ht, mul_le_mul_of_nonneg_right hvs he.le,
        mul_lt_mul_of_pos_left hz (mul_pos hv he)]
    linarith only [h2, (B_lower t hu0 hu1).1]

/-- The first variation discrepancy on two fixed profiles. -/
theorem first_gap {t z₁ z₂ : ℝ} {T₁ T₂ : ℝ → ℝ} (h₁ : 0 < z₁) (h₂ : 0 < z₂)
    (hT₁ : HasDerivAt T₁ (T₁ t / (2 * z₁) - Response.B t z₁) t)
    (hT₂ : HasDerivAt T₂ (T₂ t / (2 * z₂) - Response.B t z₂) t) :
    HasDerivAt (T₁ - T₂)
      (1 / (2 * z₂) * (T₁ t - T₂ t) +
        (z₂ - z₁) * (dd (Response.B t) z₁ z₂ + T₁ t / (2 * z₁ * z₂))) t := by
  apply (hT₁.sub hT₂).congr_deriv
  have h := dd_mul (Response.B t) z₁ z₂
  field_simp
  linear_combination -2 * z₁ * z₂ * h

/-- Data of two profiles up to a common positive testing time s. If
a positive component of z₂−z₁ ends at that time, it started at zero.
Only this instance of the component property of §3 is needed. -/
structure Test (z₁ T₁ z₂ T₂ : ℝ → ℝ) (s : ℝ) : Prop where
  left : ∀ t ∈ Ioo 0 s, 0 < z₁ t ∧ z₁ t ≤ zStar t ∧ TStar t ≤ T₁ t
  right : ∀ t ∈ Ioo 0 s, 0 < z₂ t ∧ z₂ t < 1
  response₁ : ∀ t ∈ Ioo 0 s, HasDerivAt T₁ (T₁ t / (2 * z₁ t) - Response.B t (z₁ t)) t
  response₂ : ∀ t ∈ Ioo 0 s, HasDerivAt T₂ (T₂ t / (2 * z₂ t) - Response.B t (z₂ t)) t
  singular : Singular.HasRegularPart 3 (fun t => 1 / (2 * z₂ t)) s
  cont : ContinuousOn (T₁ - T₂) (Ioc 0 s)
  initial : ∃ c : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), -c * t ^ 4 ≤ T₁ t - T₂ t
  component : (∀ᶠ t in 𝓝[<] s, z₁ t < z₂ t) → ∀ t ∈ Ioo 0 s, z₁ t < z₂ t

variable {z₁ T₁ z₂ T₂ : ℝ → ℝ} {s : ℝ}

/-- Strict speed separation up to the match is incompatible with matched
first variations. The singular integration has pole residue three. -/
theorem Test.first_lt (h : Test z₁ T₁ z₂ T₂ s) (hs : 0 < s)
    (hz : ∀ t ∈ Ioo 0 s, z₁ t < z₂ t) : T₂ s < T₁ s := by
  let a := fun t => 1 / (2 * z₂ t)
  have hd (t : ℝ) (ht : t ∈ Ioo 0 s) :
      DifferentiableAt ℝ (T₁ - T₂) t ∧ a t * (T₁ - T₂) t < deriv (T₁ - T₂) t := by
    obtain ⟨h₁, hu, hT⟩ := h.left t ht
    obtain ⟨h₂, hv⟩ := h.right t ht
    have hp := coefficient_pos h₁ (hz t ht).le hv hu hT
    have hf := first_gap h₁ h₂ (h.response₁ t ht) (h.response₂ t ht)
    refine ⟨hf.differentiableAt, ?_⟩
    rw [hf.deriv]
    exact lt_add_of_pos_right _ (mul_pos (sub_pos.mpr (hz t ht)) hp)
  have hY : Singular.Growth 3 a (T₁ - T₂) s := by
    refine ⟨h.cont, h.initial, ?_⟩
    intro l r hl _ hr
    exact ⟨∅, fun t ht _ => ⟨(hd t ⟨hl.trans ht.1, ht.2.trans hr⟩).1,
      (hd t ⟨hl.trans ht.1, ht.2.trans hr⟩).2.le⟩⟩
  obtain ⟨t, h₁, h₂⟩ := exists_between hs
  have ht : t ∈ Ioo 0 s := ⟨h₁, h₂⟩
  exact sub_pos.mp ((hY.compare hs h.singular).2
    (Singular.exists_ne_zero_of_defect_pos ht (hd t ht).2))

/-- Rate order (4.20) at a regular simultaneous match. -/
theorem Test.order (h : Test z₁ T₁ z₂ T₂ s) (hs : 0 < s)
    (hd₁ : DifferentiableAt ℝ z₁ s) (hd₂ : DifferentiableAt ℝ z₂ s)
    (hz : z₁ s = z₂ s) (hT : T₁ s = T₂ s) : deriv z₁ s ≤ deriv z₂ s := by
  by_contra! hn
  have hd : 0 < deriv (z₁ - z₂) s := by
    rw [(hd₁.hasDerivAt.sub hd₂.hasDerivAt).deriv]
    exact sub_pos.mpr hn
  have he := eventually_nhdsWithin_sign_eq_of_deriv_pos hd (sub_eq_zero.mpr hz)
  have hlt : ∀ᶠ t in 𝓝[<] s, z₁ t < z₂ t := by
    filter_upwards [self_mem_nhdsWithin, he.filter_mono nhdsWithin_le_nhds] with t ht he
    rw [sign_neg (sub_neg.mpr ht), sign_eq_neg_one_iff] at he
    exact sub_neg.mp he
  exact (h.first_lt hs (h.component hlt)).ne' hT

variable {M : ℝ → ℝ} {E : ℝ} {a : Arc M E} {K : ℝ → ℝ → ℝ → ℝ} {σ t : ℝ}

/-- The same two fixed-profile tests in §4.3, with sides ordered as (model,
interior) or (exterior, model). -/
def Tested (p : Fixed a K t) (σ : ℝ) : Prop :=
  (σ = 1 ∧ Test p.zm p.Tm a.z a.T t) ∨
    (σ = -1 ∧ Test a.z a.T p.zm p.Tm t)

def Tested.model {p : Fixed a K t} (h : Tested p σ) (ht : 0 < t) : Model a K t σ where
  toFixed := p
  ordered := by
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · have ho := h.order ht p.smooth_zm p.smooth_z p.zm_eq p.Tm_eq
      linarith only [ho]
    · have ho := h.order ht p.smooth_z p.smooth_zm p.zm_eq.symm p.Tm_eq.symm
      linarith only [ho]

/-- Transformed slope of an ordinary force with slope below 2/9. -/
def power (W : ℝ → ℝ) (y : ℝ) := (2 / 9 - deriv W y) ^ (-(2 / 3 : ℝ))

/-- Local height, speed and normalized force at an open regular match.
The four equations are (4.2) and the height and speed equations of §3. -/
structure Sample (z : ℝ → ℝ) (t : ℝ) where
  height : ℝ → ℝ
  speed : ℝ → ℝ
  W : ℝ → ℝ
  R : ℝ → ℝ
  z_bounds : ∀ᶠ x in 𝓝 t, 0 < z x ∧ z x < 1
  pos : 0 < speed t
  z_eq : ∀ᶠ x in 𝓝 t, HasDerivAt z (Reflected.rate z R x) x
  R_eq : ∀ᶠ x in 𝓝 t, HasDerivAt R (-(1 - z x ^ 2) * deriv W (height x) / 4 - R x ^ 2) x
  speed_eq : HasDerivAt speed (R t * speed t) t
  height_eq : ∀ᶠ x in 𝓝 t, HasDerivAt height (-speed x * (1 - z x ^ 2) / 4) x
  height_smooth : ContDiffAt ℝ 2 height t
  power_smooth : ContDiffAt ℝ 2 (power W) (height t)

variable {z zm : ℝ → ℝ}

/-- Agreement of the z trajectories recovers the normalized force and
the sampled force slopes. Heights need not be equal. -/
theorem Sample.recover (p : Sample z t) (q : Sample zm t) (he : z =ᶠ[𝓝 t] zm) :
    p.R =ᶠ[𝓝 t] q.R ∧ power p.W ∘ p.height =ᶠ[𝓝 t] power q.W ∘ q.height := by
  have hr : p.R =ᶠ[𝓝 t] q.R := by
    filter_upwards [he, he.deriv, p.z_eq, q.z_eq, p.z_bounds] with x hx hd hp hq hb
    rw [hp.deriv, hq.deriv] at hd
    unfold Reflected.rate at hd
    rw [← hx] at hd
    apply mul_left_cancel₀ hb.1.ne'
    linarith only [hd]
  refine ⟨hr, ?_⟩
  filter_upwards [he, hr, hr.deriv, p.R_eq, q.R_eq, p.z_bounds] with x hx hr' hd hp hq hb
  rw [hp.deriv, hq.deriv, ← hx, ← hr'] at hd
  have hpos : 0 < 1 - z x ^ 2 := by nlinarith only [hb.1, hb.2]
  have hs : deriv p.W (p.height x) = deriv q.W (q.height x) := by
    apply mul_left_cancel₀ hpos.ne'
    linarith only [hd]
  simp only [Function.comp_apply, power, hs]

/-- The sign of curvature in height can be read directly in elapsed
time. The two legs are allowed different height scales. -/
theorem Sample.curvature (p : Sample z t) :
    deriv p.height t ≠ 0 ∧
    iteratedDeriv 2 (power p.W ∘ p.height) t - deriv (power p.W ∘ p.height) t *
      (p.R t - 2 * z t * deriv z t / (1 - z t ^ 2)) =
        iteratedDeriv 2 (power p.W) (p.height t) * deriv p.height t ^ 2 := by
  have hb := p.z_bounds.self_of_nhds
  have hs : 0 < 1 - z t ^ 2 := by nlinarith only [hb.1, hb.2]
  have he := p.height_eq.self_of_nhds
  have hz := p.z_eq.self_of_nhds.differentiableAt.hasDerivAt
  have hh : deriv p.height =ᶠ[𝓝 t] fun x => -p.speed x * (1 - z x ^ 2) / 4 :=
    p.height_eq.mono (fun _ h => h.deriv)
  have hd : iteratedDeriv 2 p.height t =
      deriv p.height t * (p.R t - 2 * z t * deriv z t / (1 - z t ^ 2)) := by
    have h := ((p.speed_eq.neg.mul ((hz.pow 2).const_sub 1)).div_const 4).congr_of_eventuallyEq hh
    rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one, h.deriv, he.deriv]
    dsimp
    field_simp
    ring
  constructor
  · rw [he.deriv]
    exact (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos p.pos) hs) (by norm_num)).ne
  · rw [iteratedDeriv_comp_two p.power_smooth p.height_smooth,
      deriv_comp t (p.power_smooth.differentiableAt (by norm_num))
        (p.height_smooth.differentiableAt (by norm_num)), hd]
    ring

/-- A strictly concave transformed exterior slope cannot reproduce the
z trajectory of an affine-power model on an open interval. -/
theorem Sample.different (p : Sample z t) (q : Sample zm t)
    (hp : iteratedDeriv 2 (power p.W) (p.height t) < 0)
    (hq : iteratedDeriv 2 (power q.W) (q.height t) = 0) :
    ¬ z =ᶠ[𝓝 t] zm := by
  intro he
  obtain ⟨hr, hh⟩ := p.recover q he
  obtain ⟨hn, h⟩ := p.curvature
  rw [he.eq_of_nhds, he.deriv_eq, hr.eq_of_nhds, hh.iteratedDeriv_eq 2, hh.deriv_eq,
    q.curvature.2, hq, zero_mul] at h
  exact (mul_neg_of_neg_of_pos hp (sq_pos_of_ne_zero hn)).ne h.symm

/-- On the open exterior surface local uniqueness applies to the model
rates in z and T. A fixed comparison model cannot reproduce the actual
z trajectory on a neighborhood of that match. -/
structure Separation (a : Arc M E) (K : ℝ → ℝ → ℝ → ℝ) where
  t : ℝ
  interior : t ∈ Ioo 0 (a.τ E)
  frozen : Fixed a K t
  exterior : Sample a.z t
  model : Sample frozen.zm t
  concave : iteratedDeriv 2 (power exterior.W) (exterior.height t) < 0
  affine : iteratedDeriv 2 (power model.W) (model.height t) = 0
  velocity : ℝ → ℝ × ℝ → ℝ × ℝ
  region : ℝ → Set (ℝ × ℝ)
  bound : NNReal
  lipschitz : ∀ᶠ y in 𝓝 t, LipschitzOnWith bound (velocity y) (region y)
  fixed : ∀ᶠ y in 𝓝 t, HasDerivAt (fun u => (frozen.zm u, frozen.Tm u))
    (velocity y (frozen.zm y, frozen.Tm y)) y ∧ (frozen.zm y, frozen.Tm y) ∈ region y
  moving : ∀ᶠ y in 𝓝 t, (a.z y, a.T y) ∈ region y ∧
    ∃ p : Fixed a K y, Tested p (-1) ∧
      velocity y (a.z y, a.T y) = (deriv p.zm y, deriv a.T y)

/-- If the rates agreed at every open exterior match, the actual path
would be a solution of the fixed-model ODE, violating local separation. -/
theorem Separation.strict (p : Separation a K) : StrictMatch a K (-1) := by
  by_contra h
  let u := fun x => (a.z x, a.T x)
  let v := fun x => (p.frozen.zm x, p.frozen.Tm x)
  have hu : ∀ᶠ x in 𝓝 p.t, HasDerivAt u (p.velocity x (u x)) x ∧ u x ∈ p.region x := by
    filter_upwards [p.moving, isOpen_Ioo.mem_nhds p.interior] with x hm hx
    obtain ⟨hi, m, ht, hv⟩ := hm
    have he : deriv a.z x = deriv m.zm x := by
      by_contra hn
      exact h ⟨x, hx, ht.model hx.1, hn⟩
    refine ⟨?_, hi⟩
    change HasDerivAt u (p.velocity x (a.z x, a.T x)) x
    rw [hv, ← he]
    exact m.smooth_z.hasDerivAt.prodMk m.first.differentiableAt.hasDerivAt
  have h0 : u p.t = v p.t := Prod.ext p.frozen.zm_eq.symm p.frozen.Tm_eq.symm
  have he := ODE_solution_unique_of_eventually p.lipschitz hu p.fixed h0
  exact p.exterior.different p.model p.concave p.affine (he.mono (fun x hx => congrArg Prod.fst hx))

/-- Ordinary models and the two interior edges cover open time up to
locally finitely many joins. -/
structure Cover (a : Arc M E) (K : ℝ → ℝ → ℝ → ℝ) (σ : ℝ) : Prop where
  cont : ContinuousOn (a.gap K σ) (Ioc 0 (a.τ E))
  initial : ∃ A : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), -A * t ^ 7 ≤ a.gap K σ t
  pieces : ∀ l r : ℝ, 0 < l → l < r → r < a.τ E → ∃ J : Finset ℝ,
    ∀ t ∈ Ioo l r, t ∉ J → (∃ m : Fixed a K t, Tested m σ) ∨
      (σ = 1 ∧ (Nonempty (Pole a K t) ∨ Nonempty (OrdinaryAffine a K t)))

theorem Cover.path (h : Cover a K σ) : Path a K .ordinary σ := by
  refine ⟨h.cont, h.initial, ?_⟩
  intro l r hl hlr hr
  obtain ⟨J, hJ⟩ := h.pieces l r hl hlr hr
  refine ⟨J, ?_⟩
  intro t ht hj
  rcases hJ t ht hj with ⟨m, hm⟩ | ⟨rfl, hedge⟩
  · exact .model (hm.model (hl.trans ht.1))
  rcases hedge with p | p
  · obtain ⟨p⟩ := p
    exact .pole p
  · obtain ⟨p⟩ := p
    exact .ordinaryAffine p

theorem comparison {Mi Me : ℝ → ℝ} {i : Arc Mi E} {e : Arc Me E}
    (hi : Cover i K 1) (he : Cover e K (-1)) (hs : Separation e K) :
    BranchComparison Mi Me E :=
  ⟨i, e, K, Or.inl ⟨hi.path, he.path, hs.strict⟩⟩

end Ordinary
end Cubic

/-- The direct alternatives of §12.7, with the speed-rate inequalities
deduced from profile comparisons in §4.3. -/
def ProfileComparison (MI MO : ℝ → ℝ) (E : ℝ) : Prop :=
  ∃ (i : Cubic.Arc MI E) (o : Cubic.Arc MO E) (K : ℝ → ℝ → ℝ → ℝ),
    (Cubic.Ordinary.Cover i K 1 ∧ Cubic.Ordinary.Cover o K (-1) ∧
      Nonempty (Cubic.Ordinary.Separation o K)) ∨
    (Cubic.Reflected.Cover i K 1 ∧ Cubic.Reflected.Cover o K (-1) ∧
      ∃ t ∈ Ioo 0 (i.τ E), Nonempty (Cubic.Reflected.Region i K 1 t))

theorem ProfileComparison.branches {MI MO : ℝ → ℝ} {E : ℝ} (h : ProfileComparison MI MO E) :
    BranchComparison MI MO E := by
  obtain ⟨i, o, K, h⟩ := h
  rcases h with ⟨hi, ho, ⟨hs⟩⟩ | ⟨hi, ho, hs⟩
  · exact Cubic.Ordinary.comparison hi ho hs
  · exact Cubic.Reflected.comparison hi ho hs

theorem ProfileComparison.direct {MI MO : ℝ → ℝ} {E : ℝ} (h : ProfileComparison MI MO E) :
    DirectComparison MI MO E := h.branches.direct

end FourCycles
