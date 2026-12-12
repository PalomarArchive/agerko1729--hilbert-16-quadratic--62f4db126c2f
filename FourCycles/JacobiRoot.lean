module

public import FourCycles.JacobiPositive

@[expose] public section

/-!
# Differentiating the comparison functions (Lemma 15.7)

The height profile `M` may be the inverse fifth root of the
curvature or its replacement near the turn. Its logarithmic derivative
in height is `d`. Derivatives of the comparison function `Q` use
the signed distance `σ(r-1/2)` from the turn.
-/

noncomputable section

namespace FourCycles.Jacobi

open Set Filter
open scoped Topology

variable {tE tiEE teEE : ℝ}

namespace SingularFlight

variable (i : SingularFlight tE tiEE)

def xOf (σ s : ℝ) := σ * (i.C.r s - 1/2)

theorem xOf_deriv {s : ℝ} (σ : ℝ) (hs : s ∈ Ioo 0 i.C.t) :
    HasDerivAt (i.xOf σ) (σ * i.J (i.C.r s)) s := by
  rw [i.rate.eqRate _ (Ioo_subset_Icc_self hs)]
  exact ((i.C.r_deriv hs).sub_const _).const_mul σ

theorem speed_rate {s W : ℝ} (hs : s ∈ Ioo 0 i.C.t) (h : HasDerivAt i.vel (-i.vel s-W) s) :
    i.vel s * deriv i.J (i.C.r s) = i.vel s + 2*W - 4*i.J (i.C.r s)*i.C.Y s := by
  have ha := (((i.C.r_deriv hs).const_mul 2).const_sub 1).mul
    ((i.C.uDiff _ hs).hasDerivAt.add (i.C.vDiff _ hs).hasDerivAt)
  have he : i.vel =ᶠ[𝓝 s] fun z => (1 - 2*i.C.r z) * i.C.Y z := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with z hz
    exact i.C.velocity (Ioo_subset_Icc_self hz)
  have hd := h.unique (ha.congr_of_eventuallyEq he)
  rw [← i.rate.eqRate _ (Ioo_subset_Icc_self hs)] at hd
  have hv : i.vel s = (1 - 2*i.C.r s) * i.C.Y s := he.self_of_nhds
  have h' := i.rate.log_derivative hs
  change -i.vel s - W = -(2 * i.J (i.C.r s)) * i.C.Y s + (1 - 2*i.C.r s) *
    (deriv i.C.U s + deriv i.C.V s) at hd
  linear_combination 2*hd + (1-2*i.C.r s)*h' + (1+deriv i.J (i.C.r s))*hv

/-- The logarithmic derivative of `Q` along the original trajectory. -/
theorem root_first {σ s d : ℝ} {Q ω M : ℝ → ℝ} (hs : s ∈ Ioo 0 i.C.t)
    (hw : HasDerivAt ω (i.vel s) s) (hM : HasDerivAt M (M (ω s) * d) (ω s))
    (hQ : DifferentiableAt ℝ Q (i.xOf σ s))
    (h : Q ∘ i.xOf σ =ᶠ[𝓝 s] fun u => Real.exp (u/10) * Real.sqrt (i.J (i.C.r u)) * M (ω u)) :
    σ * i.J (i.C.r s) * deriv Q (i.xOf σ s) =
      Q (i.xOf σ s) * (1/10 + deriv i.J (i.C.r s)/2 + d*i.vel s) := by
  have hr : i.C.r s ∈ Ioo (0:ℝ) 1 := by rw [← i.C.r_image_open]; exact ⟨s, hs, rfl⟩
  have hp := i.rate.pos (Ioo_subset_Icc_self hr)
  have hJ := (i.rate.diff₀ _ hr).hasDerivAt.comp s (i.C.r_deriv hs)
  have hR : HasDerivAt (fun u => Real.sqrt (i.J (i.C.r u)))
      (Real.sqrt (i.J (i.C.r s)) * deriv i.J (i.C.r s) / 2) s := by
    convert! hJ.sqrt hp.ne' using 1
    simp only [Function.comp_apply, ← i.rate.eqRate _ (Ioo_subset_Icc_self hs)]
    have he := (Real.sqrt_pos.2 hp).ne'
    field_simp
    rw [Real.sq_sqrt hp.le, mul_comm]
  have hd := (hQ.hasDerivAt.comp s (i.xOf_deriv σ hs)).unique
    (((((hasDerivAt_id s).div_const 10).exp.mul hR).mul (hM.comp s hw)).congr_of_eventuallyEq h)
  have hh := h.self_of_nhds
  simp only [Function.comp_apply, Pi.mul_apply, id_eq] at hd hh
  rw [hh]
  linear_combination hd

end SingularFlight


/-- Smooth comparison data near one visit. Time and height derivatives
are kept separate. At the turn the formulas still hold with velocity zero. -/
structure RootData (i : SingularFlight tE tiEE) (σ x : ℝ) where
  s : ℝ
  time : s ∈ Ioo 0 i.C.t
  atPoint : i.xOf σ s = x
  orientation : σ^2 = 1
  Q : ℝ → ℝ
  M : ℝ → ℝ
  ω : ℝ → ℝ
  d : ℝ → ℝ
  W : ℝ
  positive : 0 < M (ω s)
  speed : HasDerivAt i.vel (-i.vel s - W) s
  height : ∀ᶠ u in 𝓝 s, HasDerivAt ω (i.vel u) u
  slope : ∀ᶠ u in 𝓝 s, HasDerivAt M (M (ω u) * d (ω u)) (ω u)
  slopeDiff : DifferentiableAt ℝ d (ω s)
  model : Q ∘ i.xOf σ =ᶠ[𝓝 s] fun u => Real.exp (u/10) * Real.sqrt (i.J (i.C.r u)) * M (ω u)
  diff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ Q y
  secondDiff : DifferentiableAt ℝ (deriv Q) x

namespace RootData

variable {i : SingularFlight tE tiEE} {e : SingularFlight tE teEE} {σ x : ℝ}
  (a : RootData i σ x)

def r := i.C.r a.s

def v := i.vel a.s

def l := i.C.a a.s

def y := a.ω a.s

def test := a.l - 6/25 - (a.W + 4*a.v/5)*a.d a.y + a.v^2 * (a.d a.y ^ 2 + deriv a.d a.y)

theorem coordinate : a.r = point σ x := by
  have hx := a.atPoint
  unfold r point
  unfold SingularFlight.xOf at hx
  linear_combination σ*hx - (i.C.r a.s-1/2)*a.orientation

theorem mem : a.r ∈ Ioo (0:ℝ) 1 := by rw [← i.C.r_image_open]; exact ⟨_, a.time, rfl⟩

theorem rate_pos : 0 < i.J a.r := i.rate.pos (Ioo_subset_Icc_self a.mem)

theorem value : a.Q x = Real.exp (a.s/10) * Real.sqrt (i.J a.r) * a.M a.y := by
  simpa only [Function.comp_apply, a.atPoint, r, y] using a.model.self_of_nhds

theorem pos : 0 < a.Q x := by
  rw [a.value]
  exact mul_pos (mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr a.rate_pos)) a.positive

theorem eq_first : (fun u => σ*i.J (i.C.r u)*deriv a.Q (i.xOf σ u)) =ᶠ[𝓝 a.s]
      fun u => a.Q (i.xOf σ u) * (1/10 + deriv i.J (i.C.r u)/2 + a.d (a.ω u)*i.vel u) := by
  have ht : Tendsto (i.xOf σ) (𝓝 a.s) (𝓝 x) := by
    simpa only [a.atPoint] using (i.xOf_deriv σ a.time).continuousAt.tendsto
  filter_upwards [Ioo_mem_nhds a.time.1 a.time.2, a.height, a.slope, ht.eventually a.diff,
    eventually_eventually_nhds.mpr a.model] with u hu hω hM hQ hm
  exact i.root_first hu hω hM hQ hm

theorem first : σ*i.J a.r * deriv a.Q x =
    a.Q x * (1/10 + deriv i.J a.r/2 + a.d a.y*a.v) := by
  simpa only [a.atPoint, r, y, v] using a.eq_first.self_of_nhds

/-- The Jacobi comparison identity of Lemma 15.7. The last two
terms use `M'/M = d` and `M''/M = d² + d'`. -/
theorem second : i.J a.r ^ 2 * deriv (deriv a.Q) x = a.Q x * a.test := by
  have hr := i.C.r_deriv a.time
  rw [← i.rate.eqRate _ (Ioo_subset_Icc_self a.time)] at hr
  have hx := i.xOf_deriv σ a.time
  have hJ := (i.rate.diff₀ _ a.mem).hasDerivAt.comp a.s hr
  have hJ' := (i.rate.diff₁ _ a.mem).hasDerivAt.comp a.s hr
  have hQ : HasDerivAt a.Q (deriv a.Q x) (i.xOf σ a.s) := by
    rw [a.atPoint]; exact a.diff.self_of_nhds.hasDerivAt
  have hQ' : HasDerivAt (deriv a.Q) (deriv (deriv a.Q) x) (i.xOf σ a.s) := by
    rw [a.atPoint]; exact a.secondDiff.hasDerivAt
  have hD := a.slopeDiff.hasDerivAt.comp a.s a.height.self_of_nhds
  have h₁ := (hJ.const_mul σ).mul (hQ'.comp a.s hx)
  have h₂ := (hQ.comp a.s hx).mul (((hJ'.div_const 2).const_add (1/10)).add (hD.mul a.speed))
  have hd := h₁.unique (h₂.congr_of_eventuallyEq a.eq_first)
  have hf := a.first
  unfold test l
  rw [i.rate.slope a.time]
  simp only [Function.comp_apply, Pi.add_apply, Pi.mul_apply, a.atPoint, Columns.invariant,
    r, y, v] at hd hf ⊢
  linear_combination hd + (1/10 - deriv i.J (i.C.r a.s)/2 + a.d (a.ω a.s)*i.vel a.s)*hf -
    i.J (i.C.r a.s)^2 * deriv (deriv a.Q) x * a.orientation

end RootData


namespace RootData

variable {i : SingularFlight tE tiEE} {e : SingularFlight tE teEE} {σ x : ℝ}
  (a : RootData i σ x) (b : RootData e σ x)

theorem velocity : a.v = (1-2*point σ x)*i.C.Y a.s := by
  rw [← a.coordinate]
  exact i.C.velocity (Ioo_subset_Icc_self a.time)

theorem same_sign (hx : x ≠ 0) : 0 < a.v * b.v := by
  have hσ : σ ≠ 0 := by intro hn; simpa [hn] using a.orientation
  have he : 1 - 2 * point σ x = -2 * σ * x := by unfold point; ring
  have hn : 1 - 2 * point σ x ≠ 0 := by rw [he]; positivity
  have h₁ := i.C.y_pos (Ioo_subset_Icc_self a.time)
  have h₂ := e.C.y_pos (Ioo_subset_Icc_self b.time)
  rw [a.velocity, b.velocity, mul_mul_mul_comm]
  exact mul_pos (mul_self_pos.mpr hn) (mul_pos h₁ h₂)

/-- On one open leg the fraction on the left separates into a
logarithmic derivative and a term independent of the flight. -/
theorem log_leg (hv : a.v ≠ 0) :
    (3/5 + a.W/a.v + a.d a.y*a.v) / i.J a.r =
      σ * (deriv a.Q x / a.Q x) + 2/(1-2*point σ x) := by
  have hs : a.v * deriv i.J a.r = a.v + 2*a.W - 4*i.J a.r*i.C.Y a.s :=
    i.speed_rate a.time a.speed
  have hh : 1-2*point σ x ≠ 0 := left_ne_zero_of_mul (a.velocity ▸ hv)
  have h₁ : 3/5 + a.W/a.v = 1/10 + deriv i.J a.r/2 + 2*i.J a.r/(1-2*point σ x) := by
    have he : 2*i.J a.r/(1-2*point σ x) = 2*i.J a.r*i.C.Y a.s/a.v := by
      rw [div_eq_div_iff hh hv, a.velocity]
      ring
    rw [he]
    field_simp
    linarith only [hs]
  have h₂ : σ * (deriv a.Q x / a.Q x) = (1/10 + deriv i.J a.r/2 + a.d a.y*a.v) / i.J a.r := by
    rw [← mul_div_assoc, div_eq_div_iff a.pos.ne' a.rate_pos.ne']
    linear_combination a.first
  rw [h₁, h₂]
  have hp := a.rate_pos.ne'
  field_simp
  ring

theorem stationary (hx : x ≠ 0) (hd : deriv (a.Q/b.Q) x = 0)
    (he : 0 ≤ b.d b.y) (hr : -5*b.W/3 < b.v) : -a.d a.y*a.v^2 < a.W + 3*a.v/5 := by
  have hh := (a.diff.self_of_nhds.hasDerivAt.div b.diff.self_of_nhds.hasDerivAt b.pos.ne').deriv
  rw [hd, eq_div_iff (pow_ne_zero _ b.pos.ne'), zero_mul] at hh
  have heq : deriv a.Q x / a.Q x = deriv b.Q x / b.Q x := by
    rw [div_eq_div_iff a.pos.ne' b.pos.ne']
    linarith only [hh]
  have hv := a.same_sign b hx
  apply stationary_test hv a.rate_pos b.rate_pos he hr
  rw [neg_mul, sub_neg_eq_add, a.log_leg (left_ne_zero_of_mul hv.ne'),
    b.log_leg (right_ne_zero_of_mul hv.ne'), heq]

theorem ratio_second (hd : deriv (a.Q/b.Q) x = 0) (hpos : 0 < a.test) (hneg : b.test ≤ 0) :
    0 < deriv (deriv (a.Q/b.Q)) x := by
  have hn : ∀ᶠ y in 𝓝 x, b.Q y ≠ 0 := b.diff.self_of_nhds.continuousAt.eventually_ne b.pos.ne'
  have hprod : a.Q =ᶠ[𝓝 x] a.Q/b.Q * b.Q := by
    filter_upwards [hn] with u hu
    exact (div_mul_cancel₀ _ hu).symm
  have hdiff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (a.Q/b.Q) y := by
    filter_upwards [hn, a.diff, b.diff] with y hn ha hb
    exact ha.div hb hn
  have hdiff' : DifferentiableAt ℝ (deriv (a.Q/b.Q)) x := by
    have h : deriv (a.Q/b.Q) =ᶠ[𝓝 x] (deriv a.Q*b.Q - a.Q*deriv b.Q) / b.Q^2 := by
      filter_upwards [hn, a.diff, b.diff] with y hn ha hb
      exact (ha.hasDerivAt.div hb.hasDerivAt hn).deriv
    exact (((a.secondDiff.mul b.diff.self_of_nhds).sub (a.diff.self_of_nhds.mul b.secondDiff)).div
      (b.diff.self_of_nhds.pow 2) (pow_ne_zero 2 b.pos.ne')).congr_of_eventuallyEq h
  exact ratio_second_pos hprod hdiff b.diff hdiff' b.secondDiff (div_pos a.pos b.pos) b.pos hd
    (pos_of_mul_pos_right (a.second.symm ▸ mul_pos a.pos hpos) (sq_nonneg _))
    (nonpos_of_mul_nonpos_right (b.second.symm ▸ mul_nonpos_of_nonneg_of_nonpos b.pos.le hneg)
      (sq_pos_of_pos b.rate_pos))

end RootData


/-- The two square estimates in Lemma 14.2. -/
theorem exterior_square {r x : ℝ} (hr : r ≤ 5/3) (hx : 0 < x) :
    -(1/100) ≤ x*(1-4*r/5+r^2*x) ∧ (x-3/25)/3 ≤ x*(1-4*r/5+r^2*x) := by
  rcases le_total x (6/25) with h | h
  · have hz : 0 ≤ 4/5 - (r+5/3)*x := by
      nlinarith only [h, mul_nonneg (sub_nonneg.mpr hr) hx.le]
    have hj := mul_nonneg (mul_nonneg hx.le (sub_nonneg.mpr hr)) hz
    constructor
    · nlinarith only [hj, sq_nonneg (x-3/50)]
    · nlinarith only [hj, sq_nonneg (x-3/25)]
  · have hj := sq_nonneg (r*x-2/5)
    constructor <;> nlinarith only [hj, h]

/-- The pointwise inequalities for one of the three deficit profiles
in Lemma 14.2. Here `Y = W/(ZL)` and the coordinate `w` increases
from the section. -/
structure ProfileBounds (l l₀ w Y Y₀ d F : ℝ) : Prop where
  reference : l₀ < 31/128
  order : l < l₀
  position : 0 < w
  density : 0 < Y
  perturbation : Y₀-Y ≤ w*(l₀-l)*(1+(25/6)^2*(l₀-l))
  dPos : 0 < d
  dBound : w*d < 2
  FBound : d < 2*F
  tangent : 0 < 3*(6/25-l₀)*F+d*(Y₀*F-3/25)

theorem ProfileBounds.negative {l l₀ w Y Y₀ d F r : ℝ}
    (p : ProfileBounds l l₀ w Y Y₀ d F) (hr : r ≤ 5/3) :
    l - 6/25 - d*Y*(1-4*r/5+r^2*(Y*F)) < 0 := by
  have hf : 0 < F := by linarith only [p.dPos, p.FBound]
  obtain ⟨h₁, h₂⟩ := exterior_square hr (mul_pos p.density hf)
  apply neg_of_mul_neg_left _ hf.le
  rcases le_or_gt l (11/50) with h | h
  · nlinarith only [p.FBound, mul_le_mul_of_nonneg_right h hf.le,
      mul_le_mul_of_nonneg_left h₁ p.dPos.le]
  have hl : 0 < l₀ - l := sub_pos.mpr p.order
  have he : 1+(25/6)^2*(l₀-l) < 3/2 := by linarith only [p.reference, h]
  have hg : d*(Y₀-Y) < 3*(l₀-l) := by
    calc
      _ ≤ d * (w*(l₀-l)*(1+(25/6)^2*(l₀-l))) := mul_le_mul_of_nonneg_left p.perturbation p.dPos.le
      _ = w*d*((l₀-l)*(1+(25/6)^2*(l₀-l))) := by ring
      _ < 2*((l₀-l)*(1+(25/6)^2*(l₀-l))) := mul_lt_mul_of_pos_right p.dBound (by positivity)
      _ < 3*(l₀-l) := by nlinarith only [mul_lt_mul_of_pos_left he hl]
  nlinarith only [mul_lt_mul_of_pos_right hg hf, p.tangent, mul_le_mul_of_nonneg_left h₂ p.dPos.le]

namespace RootData

variable {i : SingularFlight tE tiEE} {e : SingularFlight tE teEE} {σ x : ℝ}
  (a : RootData i σ x) (b : RootData e σ x)

theorem profile_negative {l₀ w Y₀ A d F : ℝ} (hA : 0 < A) (hv : -5*b.W/3 < b.v)
    (p : ProfileBounds b.l l₀ w (b.W/A) Y₀ d F) :
    b.l - 6/25 - (b.W+4*b.v/5)*(d/A) + b.v^2*(-d*F/A^2) < 0 := by
  have hW := (div_pos_iff_of_pos_right hA).mp p.density
  have hr : -b.v/b.W ≤ 5/3 := (div_le_iff₀ hW).mpr (by linarith only [hv])
  convert! p.negative hr using 1
  field_simp
  ring

/-- The weighted curvature terms. The equations for the first two
logarithmic derivatives come from differentiating the deficit profile
decomposition, with `A = ZL`. -/
structure ExteriorBounds where
  l₀ : ℝ
  w : ℝ
  Y₀ : ℝ
  A : ℝ
  weight : Fin 3 → ℝ
  d : Fin 3 → ℝ
  F : Fin 3 → ℝ
  density : 0 < A
  nonneg : ∀ j, 0 ≤ weight j
  total : ∑ j, weight j = 1
  profiles : ∀ j, ProfileBounds b.l l₀ w (b.W/A) Y₀ (d j) (F j)
  first : b.d b.y = ∑ j, weight j * (d j / A)
  next : deriv b.d b.y = 5*(b.d b.y)^2 - ∑ j, weight j * (6*(d j/A)^2 + d j*F j/A^2)

namespace ExteriorBounds

variable {b} (p : b.ExteriorBounds)

private theorem weighted_pos {q : Fin 3 → ℝ} (hq : ∀ j, 0 < q j) :
    0 < ∑ j, p.weight j * q j := by
  have hh : ∃ j, 0 < p.weight j := by
    by_contra! hn
    have hh := Finset.sum_nonpos (s := Finset.univ) fun j _ => hn j
    rw [p.total] at hh
    linarith
  obtain ⟨j, hj⟩ := hh
  exact Finset.sum_pos' (fun r _ => mul_nonneg (p.nonneg r) (hq r).le)
    ⟨j, Finset.mem_univ j, mul_pos hj (hq j)⟩

include p

theorem slope : 0 < b.d b.y := by
  rw [p.first]
  exact p.weighted_pos (fun j => div_pos (p.profiles j).dPos p.density)


/-- The favorable variance term of Lemma 14.2. -/
theorem variance : b.test = ∑ j, p.weight j *
    (b.l - 6/25 - (b.W+4*b.v/5)*(p.d j/p.A) + b.v^2*(-p.d j*p.F j/p.A^2)
      - 6*b.v^2*(p.d j/p.A-b.d b.y)^2) := by
  let c := b.l - 6/25 - 6*b.v^2*(b.d b.y)^2
  let k := 12*b.v^2*b.d b.y - (b.W+4*b.v/5)
  let f := fun j => 6*(p.d j/p.A)^2 + p.d j*p.F j/p.A^2
  calc
    _ = c * (∑ j, p.weight j) + k * (∑ j, p.weight j * (p.d j / p.A))
        - b.v^2 * ∑ j, p.weight j * f j := by
      rw [p.total, ← p.first]
      unfold test c k f
      rw [p.next]
      ring
    _ = _ := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      unfold c k f
      ring

theorem negative (h : -5*b.W/3 < b.v) : b.test < 0 := by
  rw [p.variance, ← neg_pos, ← Finset.sum_neg_distrib]
  simp only [← mul_neg]
  apply p.weighted_pos
  intro j
  have he := b.profile_negative p.density h (p.profiles j)
  have hv : 0 ≤ 6*b.v^2*(p.d j/p.A-b.d b.y)^2 := by positivity
  linarith only [he, hv]

end ExteriorBounds

/-- Either the stationary-point test applies, or the interior
profile is replaced by the logarithmic derivative `-ξ/W`. -/
inductive InteriorBounds : Prop
  | original (D S α : ℝ) (away : x ≠ 0) (sign : 0 < D)
      (logSlope : a.d a.y = -D) (second : D^2 + deriv a.d a.y = S*D^2)
      (parameter : α < 1) (coeff : 0 < S + 1 - α)
      (disc : (1+3*α)^2/100 < (a.l-6/25+α*D*a.W)*(S+1-α))
  | modified (ξ ξ' : ℝ) (value : ξ = 9/5*(1/4-a.l)) (pos : 0 < ξ) (falls : ξ' < 0)
      (force : 0 < a.W) (logSlope : a.d a.y = -ξ / a.W)
      (second : deriv a.d a.y = (ξ*a.l-ξ'*a.W)/a.W^2)
  | flat (slope : 1/4 ≤ a.l) (logSlope : a.d a.y = 0) (second : 0 ≤ deriv a.d a.y)

theorem InteriorBounds.positive {a : RootData i σ x} {b : RootData e σ x}
    (p : a.InteriorBounds) (hd : deriv (a.Q/b.Q) x = 0) (he : 0 ≤ b.d b.y)
    (hr : -5*b.W/3 < b.v) : 0 < a.test := by
  cases p with
  | original D S α hx hD hd₁ hd₂ hα hc hdisc =>
    have hvel := a.stationary b hx hd he hr
    rw [hd₁, neg_neg] at hvel
    have hh := interior_test hD hα hc hdisc hvel
    unfold interiorExpression at hh
    unfold test
    rw [hd₁, neg_sq, hd₂]
    linarith only [hh]
  | modified ξ ξ' hvalue hpos hf hW h₁ h₂ =>
    have hy : 0 < -ξ'*a.W/ξ^2 := div_pos (mul_pos (neg_pos.mpr hf) hW) (sq_pos_of_pos hpos)
    convert! replacement_positive (x := ξ*a.v/a.W) hvalue hpos hy using 1
    unfold test
    rw [h₁, h₂]
    field_simp
    ring
  | flat hs h₁ h₂ =>
    unfold test
    rw [h₁]
    nlinarith only [hs, mul_nonneg (sq_nonneg a.v) h₂]

/-- For smooth comparison functions the differential equations
and the profile tests exclude a local maximum. -/
theorem smooth_test {H : ℝ → ℝ} (hi : a.InteriorBounds) (he : b.ExteriorBounds)
    (hr : -5*b.W/3 < b.v) (h : H =ᶠ[𝓝 x] a.Q / b.Q) :
    Nonempty (LocalComparison H x) ∧ (deriv H x = 0 → 0 < deriv (deriv H) x) := by
  have hh : deriv H x = 0 → 0 < deriv (deriv H) x := by
    rw [h.deriv.deriv_eq, h.deriv_eq]
    intro hd
    exact a.ratio_second b hd (hi.positive hd he.slope.le hr) (he.negative hr).le
  have hc : ContinuousAt H x :=
    (a.diff.self_of_nhds.continuousAt.div b.diff.self_of_nhds.continuousAt b.pos.ne').congr_of_eventuallyEq h
  exact ⟨⟨⟨H, H, EventuallyEq.rfl, EventuallyEq.rfl, rfl, rfl, hc, le_rfl, fun _ => hh⟩⟩, hh⟩

end RootData


namespace RootData

variable {i : SingularFlight tE tiEE} {e : SingularFlight tE teEE} {σ x : ℝ}
  (a a' : RootData i σ x) (b : RootData e σ x)

theorem same_time : a.s = a'.s := by
  apply i.C.r_strictMono.injOn (Ioo_subset_Icc_self a.time) (Ioo_subset_Icc_self a'.time)
  exact a.coordinate.trans a'.coordinate.symm

/-- Across a join outward travel reverses height on both legs. -/
theorem jump (hx : 0 < x) (he : a.Q x = a'.Q x) (hd : a'.d a'.y ≤ a.d a.y) :
    deriv (a.Q/b.Q) x ≤ deriv (a'.Q/b.Q) x := by
  have hv : σ*a.v < 0 := by
    have h : σ*a.v = -2*x*i.C.Y a.s := by
      rw [a.velocity]
      unfold point
      linear_combination -2*x*i.C.Y a.s*a.orientation
    rw [h]
    exact mul_neg_of_neg_of_pos (by linarith only [hx]) (i.C.y_pos (Ioo_subset_Icc_self a.time))
  have ht := a'.first
  have hr : a'.r = a.r := a'.coordinate.trans a.coordinate.symm
  have hvel : a'.v = a.v := congrArg i.vel (a'.same_time a)
  rw [hr, hvel, ← he] at ht
  have hh : i.J a.r * (deriv a'.Q x - deriv a.Q x) =
      a.Q x * ((σ*a.v) * (a'.d a'.y - a.d a.y)) := by
    linear_combination σ * (ht - a.first) - i.J a.r * (deriv a'.Q x - deriv a.Q x) * a.orientation
  have hle : deriv a.Q x ≤ deriv a'.Q x := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ a.rate_pos
    rw [hh]
    exact mul_nonneg a.pos.le (mul_nonneg_of_nonpos_of_nonpos hv.le (sub_nonpos.mpr hd))
  have hb := b.diff.self_of_nhds.hasDerivAt
  rw [(a.diff.self_of_nhds.hasDerivAt.div hb b.pos.ne').deriv,
    (a'.diff.self_of_nhds.hasDerivAt.div hb b.pos.ne').deriv, he]
  exact div_le_div_of_nonneg_right
    (sub_le_sub_right (mul_le_mul_of_nonneg_right hle b.pos.le) _) (sq_nonneg _)

/-- Two horizontal one-sided tangents at a join force the two
logarithmic height derivatives to agree. -/
theorem jump_zero (hx : 0 < x) (he : a.Q x = a'.Q x)
    (hl : deriv (a.Q/b.Q) x = 0) (hr : deriv (a'.Q/b.Q) x = 0) : a'.d a'.y = a.d a.y := by
  have hb := b.diff.self_of_nhds.hasDerivAt
  have h₁ := (a.diff.self_of_nhds.hasDerivAt.div hb b.pos.ne').deriv
  have h₂ := (a'.diff.self_of_nhds.hasDerivAt.div hb b.pos.ne').deriv
  rw [hl, eq_div_iff (pow_ne_zero _ b.pos.ne'), he] at h₁
  rw [hr, eq_div_iff (pow_ne_zero _ b.pos.ne')] at h₂
  have eq : deriv a.Q x = deriv a'.Q x := by
    apply mul_right_cancel₀ b.pos.ne'
    linarith only [h₁, h₂]
  have ht := a'.first
  have hr' : a'.r = a.r := a'.coordinate.trans a.coordinate.symm
  have hvel : a'.v = a.v := congrArg i.vel (a'.same_time a)
  rw [hr', hvel, ← he, ← eq, a.first] at ht
  have hd := mul_left_cancel₀ a.pos.ne' ht.symm
  exact mul_right_cancel₀ (left_ne_zero_of_mul (a.same_sign b hx.ne').ne') (add_left_cancel hd)

/-- A smooth visit, a continuous join, or an upward derivative jump.
The tests on the right suffice in all three cases. -/
theorem joined_test {H : ℝ → ℝ} (hx : 0 < x) (hd : a'.d a'.y ≤ a.d a.y)
    (hi : a'.d a'.y = a.d a.y → a'.InteriorBounds) (he : b.ExteriorBounds) (hr : -5*b.W/3 < b.v)
    (hl : H =ᶠ[𝓝[<] x] a.Q/b.Q) (hr' : H =ᶠ[𝓝[>] x] a'.Q/b.Q)
    (h₁ : H x = a.Q x/b.Q x) (h₂ : H x = a'.Q x/b.Q x) :
    Nonempty (LocalComparison H x) := by
  have hh := (div_left_inj' b.pos.ne').mp (h₁.symm.trans h₂)
  exact ⟨⟨_, _, hl, hr', h₁, h₂, a'.diff.self_of_nhds.continuousAt.div
    b.diff.self_of_nhds.continuousAt b.pos.ne', a.jump a' b hx hh hd,
    fun hl hr' => (a'.smooth_test b (hi (a.jump_zero a' b hx hh hl hr')) he hr EventuallyEq.rfl).2 hr'⟩⟩

/-- The curvature normalization, including the modified branch. -/
theorem fifth : a.Q x ^5 * i.Z a.r = 2 * Real.sqrt (1/tE) * (a.M a.y ^5 * i.b a.s) := by
  have hs := Ioo_subset_Icc_self a.time
  have hy := i.C.y_pos hs
  have hj := a.rate_pos
  have h₁ : Real.exp (a.s/10)^5 = Real.exp (a.s/2) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have h₂ : Real.sqrt (i.J a.r)^5 = i.J a.r ^2 * Real.sqrt (i.J a.r) := by
    rw [show Real.sqrt (i.J a.r)^5 = (Real.sqrt (i.J a.r)^2)^2 * Real.sqrt (i.J a.r) by ring,
      Real.sq_sqrt hj.le]
  have h₃ : Real.exp (a.s/2) * Real.sqrt (i.J a.r) * i.C.Y a.s = Real.sqrt (1/tE) := by
    have hE := i.tE_pos
    apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt hj.le, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul,
      show (2:ℕ)*(a.s/2) = a.s by ring, r, i.rate.eqRate _ hs, Columns.rate, i.wronskian, Real.exp_neg]
    field_simp
  have hZ : i.Z a.r = 2*i.b a.s*i.C.Y a.s/i.J a.r^2 := i.rate.eqCurvature _ a.time
  rw [a.value, mul_pow, mul_pow, h₁, h₂, hZ, ← h₃]
  field_simp

theorem curvature_ratio {k : ℝ} (hi : (k*a.M a.y)^5*i.b a.s = 1)
    (he : b.M b.y^5*e.b b.s = 1) :
    (k*(a.Q x/b.Q x))^5 * i.Z (point σ x) = e.Z (point σ x) := by
  have h₁ := a.fifth
  have h₂ := b.fifth
  rw [he, mul_one, b.coordinate] at h₂
  rw [a.coordinate] at h₁
  have hn := b.pos.ne'
  field_simp
  linear_combination k^5*h₁ - h₂ + 2*Real.sqrt (1/tE)*hi

end RootData


namespace RootData

variable {i : SingularFlight tE tiEE} {e : SingularFlight tE teEE} {σ : ℝ}
  (a : RootData i σ 0) (b : RootData e σ 0)

theorem turn_first : deriv a.Q 0 =
    σ * a.Q 0 * (1/10 + deriv i.J (1/2)/2) / i.J (1/2) := by
  have hv : a.v = 0 := by rw [a.velocity]; unfold point; ring
  have hr : a.r = 1/2 := by simpa [point] using a.coordinate
  have hh := a.first
  have hp := a.rate_pos
  rw [hr] at hp
  rw [hr, hv, mul_zero, add_zero] at hh
  rw [eq_div_iff hp.ne']
  linear_combination σ * hh - deriv a.Q 0 * i.J (1/2) * a.orientation

theorem tangent {H : ℝ → ℝ} (h : H =ᶠ[𝓝 0] a.Q/b.Q) :
    e.J (1/2) * B i e 1 0 * deriv H 0 = H 0 * (σ * turnTest i e) := by
  have hp : 0 < e.J (1/2) := e.rate.pos (by norm_num)
  have hq : 0 < i.J (1/2) := i.rate.pos (by norm_num)
  have hB : 0 < B i e 1 0 := by
    simp only [B, FourCycles.Jacobi.coordinate, mul_zero, add_zero, e.C.r_turn]
    exact Real.sqrt_pos.mpr (div_pos hq hp)
  have hb : i.J (1/2) = (B i e 1 0)^2 * e.J (1/2) :=
    (div_eq_iff hp.ne').mp (b₀_sq i e 1).symm
  have he := b.pos.ne'
  rw [h.deriv_eq, h.self_of_nhds, Pi.div_apply,
    (a.diff.self_of_nhds.hasDerivAt.div b.diff.self_of_nhds.hasDerivAt he).deriv,
    a.turn_first, b.turn_first, turnTest, b₀_deriv, hb]
  field_simp
  ring

end RootData


/-- The smooth extension on the right of a visit, and on the left
when the interior comparison meets a join. -/
structure RootVisit (i : SingularFlight tE tiEE) (e : SingularFlight tE teEE)
    (σ x k : ℝ) (H : ℝ → ℝ) where
  inner : RootData i σ x
  outer : RootData e σ x
  exterior : outer.ExteriorBounds
  speed : -5*outer.W/3 < outer.v
  outerRoot : outer.M outer.y ^ 5 * e.b outer.s = 1
  innerRoot : (k*inner.M inner.y)^5 * i.b inner.s = 1
  positive : 0 < k
  value : H x = inner.Q x / outer.Q x
  test : (H =ᶠ[𝓝 x] inner.Q/outer.Q) ∧ inner.InteriorBounds ∨
    0 < x ∧ ∃ left : RootData i σ x, (H =ᶠ[𝓝[<] x] left.Q/outer.Q) ∧
      (H =ᶠ[𝓝[>] x] inner.Q/outer.Q) ∧ H x = left.Q x/outer.Q x ∧
      inner.d inner.y ≤ left.d left.y ∧ (inner.d inner.y = left.d left.y → inner.InteriorBounds)

namespace RootVisit

variable {i : SingularFlight tE tiEE} {e : SingularFlight tE teEE}
  {σ x k : ℝ} {H : ℝ → ℝ} (p : RootVisit i e σ x k H)

include p

theorem ratio_pos : 0 < H x := by rw [p.value]; exact div_pos p.inner.pos p.outer.pos

theorem curvature_pos : 0 < i.Z (point σ x) := by
  have hb : 0 < i.b p.inner.s :=
    pos_of_mul_pos_right (p.innerRoot.symm ▸ zero_lt_one)
      (pow_pos (mul_pos p.positive p.inner.positive) _).le
  rw [← p.inner.coordinate, RootData.r, i.rate.eqCurvature _ p.inner.time]
  exact div_pos (mul_pos (mul_pos (by norm_num) hb) (i.C.y_pos (Ioo_subset_Icc_self p.inner.time)))
    (sq_pos_of_pos p.inner.rate_pos)

theorem ratio : (k*H x)^5 * i.Z (point σ x) = e.Z (point σ x) := by
  rw [p.value]
  exact p.inner.curvature_ratio p.outer p.innerRoot p.outerRoot

theorem comparison : Nonempty (LocalComparison H x) := by
  rcases p.test with ⟨hh, hi⟩ | ⟨hx, left, hl, hr, hval, hd, ht⟩
  · exact (p.inner.smooth_test p.outer hi p.exterior p.speed hh).1
  · exact left.joined_test p.inner p.outer hx hd ht p.exterior p.speed hl hr hval p.value

omit p

theorem turn (p : RootVisit i e σ 0 k H) :
    ContinuousAt H 0 ∧ (deriv H 0 = 0 → 0 < deriv (deriv H) 0) ∧
    e.J (1/2)*B i e 1 0*deriv H 0 = H 0*(σ*turnTest i e) := by
  rcases p.test with ⟨hh, hi⟩ | ⟨hf, _⟩
  · exact ⟨(p.inner.diff.self_of_nhds.continuousAt.div
      p.outer.diff.self_of_nhds.continuousAt p.outer.pos.ne').congr_of_eventuallyEq hh,
      (p.inner.smooth_test p.outer hi p.exterior p.speed hh).2, p.inner.tangent p.outer hh⟩
  · exact (lt_irrefl _ hf).elim

end RootVisit

/-- The geometric inputs on one leg. The last three fields constrain
the force slope and curvature past its first minimum. -/
structure RootLeg (i : SingularFlight tE tiEE) (e : SingularFlight tE teEE)
    (σ : ℝ) where
  H : ℝ → ℝ
  k : ℝ → ℝ
  a : ℝ
  b : ℝ
  stop : ℝ
  near : 0 < a
  cuts : a < b
  last : b < 1/2
  stopLow : b ≤ stop
  stopHigh : stop ≤ 1/2
  cont : ContinuousOn H (Ico 0 b)
  visits : ∀ x ∈ Ico 0 b, Nonempty (RootVisit i e σ x (k x) H)
  scale : MonotoneOn k (Icc 0 a)
  unchanged : ∀ x ∈ Ico a b, k x = 1
  high : ∀ x ∈ Icc 0 a, deficitAt i (point σ x) ≤ e.δ
  minimum : ∀ x ∈ Ico b (1/2), deficitAt i (point σ x) ≤ deficitAt i (point σ b)
  negative : ∀ x ∈ Icc b stop, x < 1/2 → i.Z (point σ x) ≤ 0
  higher : ∀ x ∈ Ioo stop (1/2), deficitAt i (point σ x) ≤ deficitAt e (point σ x)

namespace RootLeg

variable {i : SingularFlight tE tiEE} {e : SingularFlight tE teEE}
  {σ : ℝ} (p : RootLeg i e σ) (hs : σ = -1 ∨ σ = 1)
  (ext : ∀ r ∈ Ioo (0:ℝ) 1, 0 ≤ e.Z r)

theorem at_turn : Nonempty (RootVisit i e σ 0 (p.k 0) p.H) :=
  p.visits _ ⟨le_rfl, p.near.trans p.cuts⟩

theorem scale_bound {x : ℝ} (hx : x ∈ Ico 0 p.b) : p.k x ≤ 1 := by
  rcases le_total x p.a with h | h
  · exact (p.scale ⟨hx.1, h⟩ ⟨p.near.le, le_rfl⟩ h).trans_eq (p.unchanged _ ⟨le_rfl, p.cuts⟩)
  · exact (p.unchanged x ⟨h, hx.2⟩).le

theorem scale_mono : MonotoneOn p.k (Ioo 0 p.b) := by
  intro x hx y hy hxy
  rcases le_total y p.a with h | h
  · exact p.scale ⟨hx.1.le, hxy.trans h⟩ ⟨hy.1.le, h⟩ hxy
  · rw [p.unchanged _ ⟨h, hy.2⟩]
    exact p.scale_bound (Ioo_subset_Ico_self hx)

include ext in
theorem late {x : ℝ} (hx : x ∈ Icc p.b p.stop) (h : x < 1/2) :
    (e.leg σ hs).F₃ x ≤ (i.leg σ hs).F₃ x := by
  have hz := (p.near.trans p.cuts).trans_le hx.1
  have hm : point σ x ∈ Ioo (0:ℝ) 1 := by
    unfold point
    rcases hs with rfl | rfl <;> constructor <;> linarith only [hz, h]
  exact mul_le_mul_of_nonpos_left ((p.negative _ hx h).trans (ext _ hm)) (by linarith only [hz])

def modified : ModifiedRatio (i.leg σ hs) (e.leg σ hs) where
  H := p.H
  a := p.a
  b := p.b
  start := p.near
  cuts := p.cuts.le
  last := p.last
  near := by
    intro x hx
    rw [e.discriminant_leg, leg_excess]
    linarith only [p.high x hx]
  middle := by
    intro x hx hh
    have hpos := p.near.trans_le hx.1
    obtain ⟨v⟩ := p.visits x ⟨hpos.le, hx.2⟩
    have hrat := v.ratio
    rw [p.unchanged x hx, one_mul] at hrat
    have hu := mul_le_mul_of_nonneg_right (one_le_pow₀ hh (n := 5)) v.curvature_pos.le
    rw [one_mul, hrat] at hu
    exact mul_le_mul_of_nonpos_left hu (by linarith only [hpos])
  atMin := p.late hs ext ⟨le_rfl, p.stopLow⟩ p.last
  outer := by
    intro x hx
    rw [leg_excess, leg_excess]
    linarith only [p.minimum _ hx]
  cont := p.cont
  atTurn := by obtain ⟨v⟩ := p.at_turn; exact v.turn.1
  second := by obtain ⟨v⟩ := p.at_turn; exact v.turn.2.1
  tests := by
    intro x hx
    obtain ⟨v⟩ := p.visits _ (Ioo_subset_Ico_self hx)
    exact v.comparison

def shape : RisingShape (p.modified hs ext) where
  scale := p.k
  positive := by
    intro x hx
    obtain ⟨v⟩ := p.visits _ (Ioo_subset_Ico_self hx)
    exact ⟨v.positive, v.ratio_pos⟩
  bound := fun _ hx => p.scale_bound (Ioo_subset_Ico_self hx)
  monotone := p.scale_mono
  interior := by
    intro x hx
    obtain ⟨v⟩ := p.visits _ (Ioo_subset_Ico_self hx)
    exact mul_neg_of_neg_of_pos (by linarith only [hx.1]) v.curvature_pos
  ratio := by
    intro x hx
    obtain ⟨v⟩ := p.visits _ (Ioo_subset_Ico_self hx)
    change (p.k x * p.H x)^5 * (-2*x*i.Z (point σ x)) = -2*x*e.Z (point σ x)
    rw [← v.ratio]
    ring
  stop := p.stop
  late := fun _ hx => p.late hs ext (Ico_subset_Icc_self hx) (hx.2.trans_le p.stopHigh)
  highSlope := by
    intro x hx
    rw [leg_excess, leg_excess]
    linarith only [p.higher _ hx]

end RootLeg


/-- Assemble the two legs of the modified ratio from the differential
tests and projected slope inequalities. For the switch case one still
needs the outgoing `stop` to equal the endpoint. -/
structure RootComparison (i : SingularFlight tE tiEE) (e : SingularFlight tE teEE) where
  arc : ExteriorArc e.C.τ e.δ
  exterior : ∀ r ∈ Ioo (0:ℝ) 1, 0 ≤ e.Z r
  leg : ∀ σ, σ = -1 ∨ σ = 1 → RootLeg i e σ
  common : ∀ σ hs, (leg σ hs).H 0 = (leg 1 (Or.inr rfl)).H 0

namespace RootComparison

variable {i : SingularFlight tE tiEE} {e : SingularFlight tE teEE}
  (p : RootComparison i e)

def comparison : TurnComparison i e where
  arc := p.arc
  m := fun σ hs => (p.leg σ hs).modified hs p.exterior
  common := p.common
  pos := by
    obtain ⟨v⟩ := (p.leg 1 (Or.inr rfl)).at_turn
    simpa [point] using v.curvature_pos
  mPos := by
    intro σ hs
    obtain ⟨v⟩ := (p.leg σ hs).at_turn
    exact v.ratio_pos
  dominates := by
    intro σ hs
    let l := p.leg σ hs
    change e.Z (1/2) ≤ (l.H 0)^5 * i.Z (1/2)
    obtain ⟨v⟩ := l.at_turn
    have he := v.ratio
    have hb := l.scale_bound ⟨le_rfl, l.near.trans l.cuts⟩
    have ht := mul_le_of_le_one_left v.ratio_pos.le hb
    have hm := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg v.positive.le v.ratio_pos.le) ht 5) v.curvature_pos.le
    rw [he] at hm
    simpa [point] using hm
  tangent := by
    intro σ hs
    obtain ⟨v⟩ := (p.leg σ hs).at_turn
    exact v.turn.2.2

def shape (σ : ℝ) (hs : σ = -1 ∨ σ = 1) : RisingShape (p.comparison.m σ hs) :=
  (p.leg σ hs).shape hs p.exterior

end RootComparison


/-- Specialize the profile test to the common exterior slope and
force formulas of Lemma 14.1. The remaining four inequalities on
`d,F` are the polynomial tests in Lemma 14.2. -/
theorem Residues.profile (p : Residues) {D σ l l₀ Y Y₀ d F : ℝ}
    (domain : ProjectedDomain D σ p.j p.w) (clip : (p.H+p.m)*p.w ≤ p.m)
    (reference : l₀ = refSlope D σ p.j p.w) (slope : l₀-l = p.slopeLoss D)
    (force : Y-Y₀ = p.displacement) (positive : 0 < Y)
    (dPos : 0 < d) (dBound : p.w*d < 2) (fBound : d < 2*F)
    (tangent : 0 < 3*(6/25-l₀)*F+d*(Y₀*F-3/25)) : ProfileBounds l l₀ p.w Y Y₀ d F := by
  have ht := p.slope_bound domain.jBound clip
  rw [← slope] at ht
  have h := p.force_loss ht
  rw [← force] at h
  exact ⟨reference.trans_lt (refSlope_margin domain), sub_pos.mp (p.shift ht), p.wPos, positive,
    by linarith only [h], dPos, dBound, fBound, tangent⟩

end FourCycles.Jacobi
