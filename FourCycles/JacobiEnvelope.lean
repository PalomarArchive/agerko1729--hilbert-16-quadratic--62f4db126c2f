module

public import FourCycles.Jacobi
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.DerivativeTest

@[expose] public section

/-!
# The two half-interval estimates of §15

The single-flight identity and endpoint estimates are data at the singular
section, after the separate limiting arguments for each flight.
-/

noncomputable section

open Set MeasureTheory Filter
open scoped Topology

namespace FourCycles
namespace Jacobi

/-- Data in equations (15.2) and (15.4) for one Jacobi rate. -/
structure Flight (J Z : ℝ → ℝ) (tE tEE : ℝ) : Prop where
  cont : ContinuousOn J (Icc 0 1)
  diff₀ : ∀ r ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ J r
  diff₁ : ∀ r ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (deriv J) r
  slope : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt (deriv (deriv J)) ((1 - 2*r) * Z r) r
  zCont : ContinuousAt Z (1/2)
  integrable : IntervalIntegrable (weighted Z) volume 0 1
  variation :
    4 * (1/2 + tEE / tE^2) =
      -2 * (J 0 + J 1) - deriv (deriv J) (1/2) - ∫ r in (0 : ℝ)..1, weighted Z r

section

variable {Ji Je Zi Ze : ℝ → ℝ} {tE tiEE teEE : ℝ}
variable (hi : Flight Ji Zi tE tiEE) (he : Flight Je Ze tE teEE)

private theorem weighted_sub (Zi Ze : ℝ → ℝ) : weighted (Zi - Ze) = weighted Zi - weighted Ze :=
  funext fun r => mul_sub _ (Zi r) (Ze r)

include hi he

theorem flight_diff₁ {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (deriv (Ji - Je)) (deriv (deriv Ji) r - deriv (deriv Je) r) r := by
  refine ((hi.diff₁ r hr).hasDerivAt.sub (he.diff₁ r hr).hasDerivAt).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
  exact ((hi.diff₀ x hx).hasDerivAt.sub (he.diff₀ x hx).hasDerivAt).deriv

theorem flight_curvature : CurvatureData (Ji - Je) (Zi - Ze) := by
  refine curvatureData_of_slope (hi.cont.sub he.cont) (hi.zCont.sub he.zCont)
    (fun r hr => (hi.diff₀ r hr).sub (he.diff₀ r hr))
    (fun r hr => (flight_diff₁ hi he hr).differentiableAt) ?_
  intro r hr
  rw [Pi.sub_apply, mul_sub]
  refine ((hi.slope r hr).sub (he.slope r hr)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
  exact (flight_diff₁ hi he hx).deriv

/-- The two instances of (15.4) are subtracted only after the limits. -/
theorem flight_variation (h₀ : Ji 0 = Je 0) (h₁ : Ji 1 = Je 1) :
    4 * (tiEE - teEE) / tE^2 =
      -deriv (deriv (Ji - Je)) (1/2) - ∫ r in (0 : ℝ)..1, weighted (Zi - Ze) r := by
  rw [(flight_diff₁ hi he (by norm_num : (1/2 : ℝ) ∈ Ioo 0 1)).deriv, weighted_sub]
  simp only [Pi.sub_apply, intervalIntegral.integral_sub hi.integrable he.integrable]
  have h := hi.variation
  rw [h₀, h₁] at h
  linear_combination h - he.variation

end


/-! ## Lemma 15.8, in outward distance from the turn -/

/-- In outward order the third derivative of the Taylor gap (function minus
quadratic) may switch from negative to positive. -/
def LastPositive (F : ℝ → ℝ) (b : ℝ) : Prop :=
  ∀ x y, 0 < x → x < y → y < b → 0 < F x → 0 ≤ F y

/-- If the derivative has this sign order, there is no strict interior peak. -/
private theorem no_peak {F F' : ℝ → ℝ} {b : ℝ}
    (hc : ContinuousOn F (Icc 0 b))
    (hd : ∀ x ∈ Ioo 0 b, HasDerivAt F (F' x) x)
    (ho : LastPositive F' b) (h₀ : F 0 ≤ 0) (hb : F b ≤ 0) :
    ∀ x ∈ Icc 0 b, F x ≤ 0 := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | h₁
  · exact h₀
  rcases eq_or_lt_of_le hx.2 with rfl | h₂
  · exact hb
  by_contra! hpos
  obtain ⟨u, hu, eu⟩ := exists_hasDerivAt_eq_slope F F' h₁
    (hc.mono (Icc_subset_Icc_right h₂.le)) (fun r hr => hd r ⟨hr.1, hr.2.trans h₂⟩)
  obtain ⟨v, hv, ev⟩ := exists_hasDerivAt_eq_slope F F' h₂
    (hc.mono (Icc_subset_Icc_left h₁.le)) (fun r hr => hd r ⟨h₁.trans hr.1, hr.2⟩)
  have hp : 0 < F' u := by rw [eu]; exact div_pos (by linarith) (by linarith)
  have hn : F' v < 0 := by rw [ev]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  exact hn.not_ge (ho u v hu.1 (hu.2.trans hv.1) hv.2 hp)

private theorem LastPositive.primitive {F F' : ℝ → ℝ} {b : ℝ}
    (ho : LastPositive F' b) (h₀ : F 0 ≤ 0)
    (hd : ∀ x ∈ Ico 0 b, HasDerivAt F (F' x) x) : LastPositive F b := by
  intro x y hx hxy hy hp
  by_contra! hn
  have hc : ContinuousOn F (Icc 0 y) := fun r hr =>
    (hd r ⟨hr.1, hr.2.trans_lt hy⟩).continuousAt.continuousWithinAt
  have hh := no_peak hc (fun r hr => hd r ⟨hr.1.le, hr.2.trans hy⟩)
    (fun u v hu huv hv => ho u v hu huv (hv.trans hy)) h₀ hn.le
  exact hp.not_ge (hh x ⟨hx.le, hxy.le⟩)

private theorem upper_bound {F F' : ℝ → ℝ} {a b x : ℝ}
    (hc : ContinuousOn F (Icc a b))
    (hd : ∀ r ∈ Ioo a b, HasDerivAt F (F' r) r)
    (hn : ∀ r ∈ Ioo a b, F' r ≤ 0) (hx : x ∈ Icc a b) : F x ≤ F a := by
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · exact le_rfl
  obtain ⟨r, hr, er⟩ := exists_hasDerivAt_eq_slope F F' hax
    (hc.mono (Icc_subset_Icc_right hx.2)) (fun u hu => hd u ⟨hu.1, hu.2.trans_le hx.2⟩)
  have h := hn r ⟨hr.1, hr.2.trans_le hx.2⟩
  rw [er, div_le_iff₀ (sub_pos.mpr hax), zero_mul, sub_nonpos] at h
  exact h

/-- Functions on the outward half. Derivative data are needed only up to, and
excluding, the singular section. -/
structure Curve where
  F : ℝ → ℝ
  F₁ : ℝ → ℝ
  F₂ : ℝ → ℝ
  F₃ : ℝ → ℝ
  cont : ContinuousOn F (Icc 0 (1/2))
  first : ∀ x ∈ Ico (0 : ℝ) (1/2), HasDerivAt F (F₁ x) x
  second : ∀ x ∈ Ico (0 : ℝ) (1/2), HasDerivAt F₁ (F₂ x) x
  third : ∀ x ∈ Ico (0 : ℝ) (1/2), HasDerivAt F₂ (F₃ x) x

/-- The first test of Lemma 15.8. -/
theorem envelope_endpoint (g : Curve)
    (h₀ : g.F 0 = 0) (h₁ : g.F₁ 0 = 0) (h₂ : g.F₂ 0 = 0)
    (ho : LastPositive g.F₃ (1/2)) (hend : g.F (1/2) ≤ 0) :
    ∀ x ∈ Icc (0 : ℝ) (1/2), g.F x ≤ 0 := by
  exact no_peak g.cont (fun x hx => g.first x ⟨hx.1.le, hx.2⟩)
    ((ho.primitive h₂.le g.third).primitive h₁.le g.second) h₀.le hend

/-- The second test works in the coordinate `y = x/L(x)` where `L` is a
positive affine function. The derivatives below are with respect to `y`. -/
def L (s x : ℝ) := 1 + s * x

def scaled (g : Curve) (s x : ℝ) := g.F x / L s x ^ 2

def scaled₁ (g : Curve) (s x : ℝ) := g.F₁ x - 2*s * g.F x / L s x

def scaled₂ (g : Curve) (s x : ℝ) :=
  L s x ^ 2 * g.F₂ x - 2 * L s x * s * g.F₁ x + 2 * s^2 * g.F x

/-- Differentiating the three expressions in outward distance `x`. -/
theorem scaled_derivs (g : Curve) (s x : ℝ)
    (hx : x ∈ Ico (0 : ℝ) (1/2)) (hL : L s x ≠ 0) :
    HasDerivAt (scaled g s) (scaled₁ g s x / L s x ^ 2) x ∧
    HasDerivAt (scaled₁ g s) (scaled₂ g s x / L s x ^ 2) x ∧
    HasDerivAt (scaled₂ g s) (L s x ^ 2 * g.F₃ x) x := by
  have h : HasDerivAt (L s) s x := by
    convert! ((hasDerivAt_id x).const_mul s).const_add 1 using 1
    simp
  have a := g.first x hx
  have b := g.second x hx
  have c := g.third x hx
  refine ⟨?_, ?_, ?_⟩
  · convert! a.div (h.pow 2) (pow_ne_zero _ hL) using 1
    simp only [scaled₁, Pi.pow_apply]
    field_simp
    ring
  · convert! b.sub ((a.const_mul (2*s)).div h hL) using 1
    unfold scaled₂
    field_simp
    ring
  · convert! (((h.pow 2).mul c).sub (((h.const_mul 2).mul_const s).mul b)).add
      (a.const_mul (2 * s^2)) using 1
    simp only [Pi.pow_apply]
    ring


private theorem scaled_nonpos (g : Curve) {a b s : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1/2) (hL : ∀ x ∈ Icc (0 : ℝ) (1/2), 0 < L s x)
    (hf : g.F a ≤ 0) (hf₁ : scaled₁ g s a ≤ 0)
    (hf₂ : ∀ x ∈ Ioo a b, scaled₂ g s x ≤ 0) :
    (∀ x ∈ Icc a b, g.F x ≤ 0) ∧
    (∀ x ∈ Icc a b, x < 1/2 → scaled₁ g s x ≤ 0) := by
  have hd := fun x (hx : x ∈ Ico (0 : ℝ) (1/2)) =>
    scaled_derivs g s x hx (hL x ⟨hx.1, hx.2.le⟩).ne'
  have h₁ : ∀ x ∈ Icc a b, x < 1/2 → scaled₁ g s x ≤ 0 := by
    intro x hx hx'
    have hu : ∀ r ∈ Icc a x, HasDerivAt (scaled₁ g s) (scaled₂ g s r / L s r ^ 2) r :=
      fun r hr => (hd r ⟨ha.trans hr.1, hr.2.trans_lt hx'⟩).2.1
    have hc : ContinuousOn (scaled₁ g s) (Icc a x) :=
      fun r hr => (hu r hr).continuousAt.continuousWithinAt
    refine (upper_bound hc (fun r hr => hu r (Ioo_subset_Icc_self hr)) ?_ ⟨hx.1, le_rfl⟩).trans hf₁
    exact fun r hr => div_nonpos_of_nonpos_of_nonneg (hf₂ r ⟨hr.1, hr.2.trans_le hx.2⟩) (sq_nonneg _)
  refine ⟨?_, h₁⟩
  have hc : ContinuousOn (scaled g s) (Icc (0 : ℝ) (1/2)) := by
    have hv : Continuous (fun x : ℝ => L s x ^ 2) := by unfold L; fun_prop
    exact g.cont.div hv.continuousOn (fun x hx => pow_ne_zero _ (hL x hx).ne')
  intro x hx
  have hu : scaled g s x ≤ scaled g s a :=
    upper_bound (hc.mono (Icc_subset_Icc ha hb))
      (fun r hr => (hd r ⟨ha.trans hr.1.le, hr.2.trans_le hb⟩).1)
      (fun r hr => div_nonpos_of_nonpos_of_nonneg
        (h₁ r (Ioo_subset_Icc_self hr) (hr.2.trans_le hb)) (sq_nonneg _)) hx
  have hv := hu.trans (div_nonpos_of_nonpos_of_nonneg hf (sq_nonneg (L s a)))
  rwa [scaled, div_le_iff₀ (pow_pos (hL x ⟨ha.trans hx.1, hx.2.trans hb⟩) 2), zero_mul] at hv

/-- First and second derivative comparison at an interior point of contact. -/
theorem touch (g G : Curve) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1/2))
    (hle : ∀ x ∈ Icc (0 : ℝ) (1/2), g.F x ≤ G.F x) (heq : g.F p = G.F p) :
    g.F₁ p = G.F₁ p ∧ g.F₂ p ≤ G.F₂ p := by
  have hp' : p ∈ Ico (0 : ℝ) (1/2) := ⟨hp.1.le, hp.2⟩
  let f := g.F - G.F
  have hmax : IsLocalMax f p := by
    filter_upwards [Ioo_mem_nhds hp.1 hp.2] with x hx
    exact (sub_nonpos.mpr (hle x (Ioo_subset_Icc_self hx))).trans_eq (sub_eq_zero.mpr heq).symm
  have hd : HasDerivAt f (g.F₁ p - G.F₁ p) p := (g.first p hp').sub (G.first p hp')
  have hd₀ : deriv f p = 0 := hmax.deriv_eq_zero
  have hd₂ : HasDerivAt (deriv f) (g.F₂ p - G.F₂ p) p := by
    refine ((g.second p hp').sub (G.second p hp')).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hp.1 hp.2] with x hx
    exact ((g.first x ⟨hx.1.le, hx.2⟩).sub (G.first x ⟨hx.1.le, hx.2⟩)).deriv
  refine ⟨sub_eq_zero.mp (hd.deriv.symm.trans hd₀), ?_⟩
  by_contra! hgt
  have hh : 0 < deriv (deriv f) p := by rw [hd₂.deriv]; exact sub_pos.mpr hgt
  have hmin := isLocalMin_of_deriv_deriv_pos hh hd₀ hd.continuousAt
  have he : f =ᶠ[𝓝 p] fun _ => f p := by
    filter_upwards [hmax, hmin] with x hx hx'
    exact le_antisymm hx hx'
  have hzero := he.deriv.deriv_eq
  simp at hzero
  exact hh.ne' hzero

/-- The second test in normalized variables. `G` is the touching majorant
`(max R - 1) * Je - P`. Curvature order is needed only as far as contact. -/
theorem envelope_contact (g G : Curve) {s p : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1/2))
    (h₀ : g.F 0 = 0) (h₁ : g.F₁ 0 = 0) (h₂ : g.F₂ 0 = 0)
    (hL : ∀ x ∈ Icc (0 : ℝ) (1/2), 0 < L s x)
    (ho : LastPositive g.F₃ p)
    (hle : ∀ x ∈ Icc (0 : ℝ) (1/2), g.F x ≤ G.F x) (heq : g.F p = G.F p)
    (hG : ∀ x ∈ Ico (0 : ℝ) (1/2), scaled₂ G s x ≤ 0) :
    ∀ x ∈ Icc (0 : ℝ) (1/2), g.F x ≤ 0 := by
  obtain ⟨heq₁, hle₂⟩ := touch g G hp hle heq
  have h₂p : scaled₂ g s p ≤ 0 := by
    apply le_trans _ (hG p ⟨hp.1.le, hp.2⟩)
    unfold scaled₂
    rw [heq, heq₁]
    gcongr
  have hd := fun x (hx : x ∈ Icc (0 : ℝ) p) =>
    (scaled_derivs g s x ⟨hx.1, hx.2.trans_lt hp.2⟩ (hL x ⟨hx.1, hx.2.trans hp.2.le⟩).ne').2.2
  have horder : LastPositive (fun x => L s x ^ 2 * g.F₃ x) p := by
    intro x y hx hxy hy hxy'
    exact mul_nonneg (sq_nonneg _) (ho x y hx hxy hy (pos_of_mul_pos_right hxy' (sq_nonneg _)))
  have hnear : ∀ x ∈ Icc (0 : ℝ) p, scaled₂ g s x ≤ 0 :=
    no_peak (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => hd x (Ioo_subset_Icc_self hx)) horder (by simp [scaled₂, h₀, h₁, h₂]) h₂p
  obtain ⟨hnear₀, hnear₁⟩ := scaled_nonpos g le_rfl hp.2.le hL h₀.le
    (by simp [scaled₁, h₀, h₁]) (fun x hx => hnear x (Ioo_subset_Icc_self hx))
  have hfar₀ : G.F p ≤ 0 := heq ▸ hnear₀ p ⟨hp.1.le, le_rfl⟩
  have hfar₁ : scaled₁ G s p ≤ 0 := by
    rw [scaled₁, ← heq, ← heq₁]
    exact hnear₁ p ⟨hp.1.le, le_rfl⟩ hp.2
  have hfar := (scaled_nonpos G hp.1.le le_rfl hL hfar₀ hfar₁
    (fun x hx => hG x ⟨hp.1.le.trans hx.1.le, hx.2⟩)).1
  intro x hx
  rcases le_total x p with h | h
  · exact hnear₀ x ⟨hx.1, h⟩
  · exact (hle x hx).trans (hfar x ⟨h, hx.2⟩)


/-- A linear combination of two sets of half-interval data. -/
def combine (a : ℝ) (v w : Curve) : Curve where
  F x := a * v.F x - w.F x
  F₁ x := a * v.F₁ x - w.F₁ x
  F₂ x := a * v.F₂ x - w.F₂ x
  F₃ x := a * v.F₃ x - w.F₃ x
  cont := (continuousOn_const.mul v.cont).sub w.cont
  first x hx := ((v.first x hx).const_mul a).sub (w.first x hx)
  second x hx := ((v.second x hx).const_mul a).sub (w.second x hx)
  third x hx := ((v.third x hx).const_mul a).sub (w.third x hx)

/-- The Taylor quadratic at the turn in outward distance. -/
def taylor (v : Curve) : Curve where
  F x := v.F 0 + v.F₁ 0 * x + v.F₂ 0 * x^2/2
  F₁ x := v.F₁ 0 + v.F₂ 0 * x
  F₂ _ := v.F₂ 0
  F₃ _ := 0
  cont := by fun_prop
  first x _ := by
    convert! (((hasDerivAt_id x).const_mul (v.F₁ 0)).const_add (v.F 0)).add
      ((((hasDerivAt_id x).pow 2).const_mul (v.F₂ 0)).div_const 2) using 1
    simp
    ring
  second x _ := by
    convert! ((hasDerivAt_id x).const_mul (v.F₂ 0)).const_add (v.F₁ 0) using 1
    simp
  third x _ := hasDerivAt_const _ _

def residual (v : Curve) : Curve := combine 1 v (taylor v)

private theorem residual_turn (v : Curve) :
    (residual v).F 0 = 0 ∧ (residual v).F₁ 0 = 0 ∧ (residual v).F₂ 0 = 0 := by
  simp [residual, combine, taylor]

private theorem residual_third (v : Curve) : (residual v).F₃ = v.F₃ := by
  funext x
  simp [residual, combine, taylor]

private theorem upper_of_third (v : Curve)
    (hn : ∀ x ∈ Ioo (0 : ℝ) (1/2), v.F₃ x ≤ 0) :
    ∀ x ∈ Icc (0 : ℝ) (1/2), v.F x ≤ (taylor v).F x := by
  let g := residual v
  obtain ⟨h₀, h₁, h₂⟩ := residual_turn v
  have h₂' : ∀ x ∈ Ioo (0 : ℝ) (1/2), scaled₂ g 0 x ≤ 0 := by
    intro x hx
    have hd := fun r (hr : r ∈ Icc (0 : ℝ) x) => g.third r ⟨hr.1, hr.2.trans_lt hx.2⟩
    have he : g.F₂ x ≤ g.F₂ 0 :=
      upper_bound (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
        (fun r hr => hd r (Ioo_subset_Icc_self hr))
        (fun r hr => by
          rw [show g.F₃ = v.F₃ from residual_third v]
          exact hn r ⟨hr.1, hr.2.trans hx.2⟩) ⟨hx.1.le, le_rfl⟩
    simpa [scaled₂, L] using he.trans h₂.le
  have hle := (scaled_nonpos g (s := 0) le_rfl le_rfl (by simp [L]) h₀.le
    (by simpa [scaled₁] using h₁.le) h₂').1
  intro x hx
  simpa [g, residual, combine] using hle x hx

private theorem scaled₂_combine (a s x : ℝ) (v w : Curve) :
    scaled₂ (combine a v w) s x = a * scaled₂ v s x - scaled₂ w s x := by
  simp only [scaled₂, combine]
  ring

private theorem scaled₂_taylor (s x : ℝ) (v : Curve) :
    scaled₂ (taylor v) s x = scaled₂ v s 0 := by
  simp only [scaled₂, taylor, L]
  ring

/-- The discriminant at the turn equals four times the excess over slope one quarter. -/
def discriminant (v : Curve) := 2 * v.F 0 * v.F₂ 0 - (v.F₁ 0)^2

def tangentSlope (e : Curve) := e.F₁ 0 / (2 * e.F 0)

private theorem scaled₂_turn (v : Curve) (s : ℝ) :
    2 * v.F 0 * scaled₂ v s 0 = discriminant v + (v.F₁ 0 - 2 * s * v.F 0)^2 := by
  unfold discriminant scaled₂ L
  ring

private theorem tangent_eq (e : Curve) (he : 0 < e.F 0) :
    2 * tangentSlope e * e.F 0 = e.F₁ 0 := by
  unfold tangentSlope
  field_simp

/-- The normalized tangent is positive up to the endpoint. Negative third
derivative bounds the rate by its Taylor quadratic, which lies below the
square of the tangent to its square root. -/
theorem tangent_pos (e : Curve) (he : ∀ x ∈ Icc (0 : ℝ) (1/2), 0 < e.F x)
    (he₃ : ∀ x ∈ Ioo (0 : ℝ) (1/2), e.F₃ x ≤ 0) (he₂ : discriminant e ≤ 0) :
    ∀ x ∈ Icc (0 : ℝ) (1/2), 0 < L (tangentSlope e) x := by
  let s := tangentSlope e
  have h₀ := he 0 (by norm_num)
  have heq : 2 * s * e.F 0 = e.F₁ 0 := tangent_eq e h₀
  have hd : e.F₂ 0 ≤ 2 * e.F 0 * s^2 := by
    unfold discriminant at he₂
    rw [← heq] at he₂
    apply le_of_mul_le_mul_left _ h₀
    nlinarith only [he₂]
  have hne : ∀ x ∈ Icc (0 : ℝ) (1/2), L s x ≠ 0 := by
    intro x hx hh
    have hu : (taylor e).F x ≤ e.F 0 * (L s x)^2 := by
      simp only [taylor, L, ← heq]
      nlinarith only [mul_le_mul_of_nonneg_right hd (sq_nonneg x)]
    rw [hh] at hu
    have := (he x hx).trans_le ((upper_of_third e he₃ x hx).trans hu)
    simp at this
  intro x hx
  by_contra! hh
  have hc : ContinuousOn (L s) (Icc 0 x) := by unfold L; fun_prop
  obtain ⟨y, hy, hy'⟩ := intermediate_value_Icc' hx.1 hc ⟨hh, by simp [L]⟩
  exact hne y ⟨hy.1, hy.2.trans hx.2⟩ hy'


/-- The two tests of Lemma 15.8. In the second, `a` is the maximum of
`Ji/Je - 1` and `p` is a point attaining it. The curvature sign order to
`p` (Lemma 15.7) and the two slope bounds are explicit inputs. -/
def HalfTest (i e : Curve) : Prop :=
  let v := combine 1 i e
  (LastPositive v.F₃ (1/2) ∧ v.F (1/2) ≤ (taylor v).F (1/2)) ∨
    ((∀ x ∈ Icc (0 : ℝ) (1/2), 0 < e.F x) ∧ 0 < i.F 0 ∧
      (∀ x ∈ Ioo (0 : ℝ) (1/2), e.F₃ x ≤ 0) ∧
      discriminant e ≤ 0 ∧ 0 ≤ discriminant i ∧
      ∃ p ∈ Ioo (0 : ℝ) (1/2), LastPositive v.F₃ p ∧
        ∃ a : ℝ, 0 < a ∧ v.F p = a * e.F p ∧ ∀ x ∈ Icc (0 : ℝ) (1/2), v.F x ≤ a * e.F x)

/-- Lemma 15.8 for either orientation, given its curvature and endpoint
or maximum data. -/
theorem half_envelope (i e : Curve) (h : HalfTest i e) :
    ∀ x ∈ Icc (0 : ℝ) (1/2), (combine 1 i e).F x ≤ (taylor (combine 1 i e)).F x := by
  let v := combine 1 i e
  let g := residual v
  obtain ⟨h₀, h₁, h₂⟩ := residual_turn v
  suffices hv : ∀ x ∈ Icc (0 : ℝ) (1/2), g.F x ≤ 0 by
    intro x hx
    have hle : 1 * v.F x - (taylor v).F x ≤ 0 := hv x hx
    rw [one_mul, sub_nonpos] at hle
    exact hle
  rcases h with ⟨ho, hend⟩ | ⟨he, hi, he₃, he₂, hi₂, p, hp, ho, a, ha, hap, hab⟩
  · refine envelope_endpoint g h₀ h₁ h₂ ?_ ?_
    · rwa [show g.F₃ = v.F₃ from residual_third v]
    · change 1 * v.F (1/2) - (taylor v).F (1/2) ≤ 0
      rw [one_mul, sub_nonpos]
      exact hend
  let s := tangentSlope e
  let G := combine a e (taylor v)
  have hL := tangent_pos e he he₃ he₂
  have he₀ := he 0 (by norm_num)
  have heq : 2 * s * e.F 0 = e.F₁ 0 := tangent_eq e he₀
  have hec : scaled₂ e s 0 ≤ 0 := by
    have hh := scaled₂_turn e s
    rw [heq, sub_self, zero_pow (by decide), add_zero] at hh
    exact nonpos_of_mul_nonpos_right (hh.trans_le he₂) (by positivity)
  have hic : 0 ≤ scaled₂ i s 0 := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < 2 * i.F 0 by positivity)
    rw [scaled₂_turn]
    positivity
  have hneg : ∀ x ∈ Ico (0 : ℝ) (1/2), scaled₂ e s x ≤ 0 := by
    intro x hx
    have hd := fun r (hr : r ∈ Icc (0 : ℝ) x) =>
      (scaled_derivs e s r ⟨hr.1, hr.2.trans_lt hx.2⟩
        (hL r ⟨hr.1, hr.2.trans hx.2.le⟩).ne').2.2
    refine (upper_bound (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
      (fun r hr => hd r (Ioo_subset_Icc_self hr)) ?_ ⟨hx.1, le_rfl⟩).trans hec
    exact fun r hr => mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (he₃ r ⟨hr.1, hr.2.trans hx.2⟩)
  refine envelope_contact g G hp h₀ h₁ h₂ hL ?_ ?_ ?_ ?_
  · rwa [show g.F₃ = v.F₃ from residual_third v]
  · intro x hx
    change 1 * v.F x - _ ≤ a * e.F x - _
    rw [one_mul]
    exact sub_le_sub_right (hab x hx) _
  · change 1 * v.F p - _ = a * e.F p - _
    rw [one_mul, show v.F p = a * e.F p from hap]
  · intro x hx
    change scaled₂ (combine a e (taylor (combine 1 i e))) s x ≤ 0
    rw [scaled₂_combine, scaled₂_taylor, scaled₂_combine, one_mul]
    exact sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos ha.le (hneg x hx)).trans
      (sub_nonneg.mpr (hec.trans hic)))


/-! ## Putting the two halves together -/

/-- Outward distance on the outgoing (`σ = -1`) or the returning (`σ = 1`) leg. -/
def point (σ x : ℝ) := 1/2 + σ*x

private theorem point_deriv (σ x : ℝ) : HasDerivAt (point σ) σ x := by
  convert! ((hasDerivAt_id x).const_mul σ).const_add (1/2) using 1
  simp

private theorem point_mem {σ x : ℝ} (hσ : σ = -1 ∨ σ = 1)
    (hx : x ∈ Ico (0 : ℝ) (1/2)) : point σ x ∈ Ioo (0 : ℝ) 1 := by
  rcases hσ with rfl | rfl <;> unfold point <;> constructor <;> linarith [hx.1, hx.2]

/-- Pulling back the rate to a half, reversing its odd derivatives on the left. -/
def Flight.half {J Z : ℝ → ℝ} {tE tEE : ℝ} (h : Flight J Z tE tEE)
    (σ : ℝ) (hσ : σ = -1 ∨ σ = 1) : Curve where
  F x := J (point σ x)
  F₁ x := σ * deriv J (point σ x)
  F₂ x := deriv (deriv J) (point σ x)
  F₃ x := -2 * x * Z (point σ x)
  cont := by
    have hc : Continuous (point σ) := by unfold point; fun_prop
    refine h.cont.comp hc.continuousOn ?_
    intro x hx
    rcases hσ with rfl | rfl <;> unfold point <;> constructor <;> linarith [hx.1, hx.2]
  first x hx := by
    convert! (h.diff₀ _ (point_mem hσ hx)).hasDerivAt.comp x (point_deriv σ x) using 1
    ring
  second x hx := by
    convert! ((h.diff₁ _ (point_mem hσ hx)).hasDerivAt.comp x
      (point_deriv σ x)).const_mul σ using 1
    rcases hσ with rfl | rfl <;> ring
  third x hx := by
    convert! (h.slope _ (point_mem hσ hx)).comp x (point_deriv σ x) using 1
    rcases hσ with rfl | rfl <;> unfold point <;> ring

section

variable {Ji Je Zi Ze : ℝ → ℝ} {tE tiEE teEE : ℝ}
variable (hi : Flight Ji Zi tE tiEE) (he : Flight Je Ze tE teEE)

theorem half_quadratic (σ : ℝ) (hσ : σ = -1 ∨ σ = 1) (x : ℝ) :
    (taylor (combine 1 (hi.half σ hσ) (he.half σ hσ))).F x =
      quadratic (Ji - Je) (point σ x) := by
  have hc : (1/2 : ℝ) ∈ Ioo 0 1 := by norm_num
  have hd := ((hi.diff₀ _ hc).hasDerivAt.sub (he.diff₀ _ hc).hasDerivAt).deriv
  have hd' := (flight_diff₁ hi he hc).deriv
  unfold quadratic
  rw [hd, hd']
  simp only [taylor, combine, Flight.half, point, Pi.sub_apply, mul_zero, add_zero]
  rcases hσ with rfl | rfl <;> ring

theorem both_halves
    (ht : ∀ σ (hσ : σ = -1 ∨ σ = 1), HalfTest (hi.half σ hσ) (he.half σ hσ)) :
    ∀ r ∈ Icc (0 : ℝ) 1, (Ji - Je) r ≤ quadratic (Ji - Je) r := by
  have hh : ∀ σ (hσ : σ = -1 ∨ σ = 1) x, x ∈ Icc (0 : ℝ) (1/2) →
      (Ji - Je) (point σ x) ≤ quadratic (Ji - Je) (point σ x) := by
    intro σ hσ x hx
    have hv := half_envelope _ _ (ht σ hσ) x hx
    rw [half_quadratic] at hv
    simpa only [combine, Flight.half, Pi.sub_apply, one_mul] using hv
  intro r hr
  rcases le_total r (1/2) with h | h
  · have hv := hh (-1) (Or.inl rfl) (1/2-r) (by constructor <;> linarith [hr.1])
    rwa [show point (-1) (1/2-r) = r by unfold point; ring] at hv
  · have hv := hh 1 (Or.inr rfl) (r-1/2) (by constructor <;> linarith [hr.2])
    rwa [show point 1 (r-1/2) = r by unfold point; ring] at hv

end

/-- The data for a matched pair with interior minus exterior curvature positive at the turn. -/
structure FlightPair (d3 : ℝ) where
  Ji : ℝ → ℝ
  Je : ℝ → ℝ
  Zi : ℝ → ℝ
  Ze : ℝ → ℝ
  t : ℝ
  tE : ℝ
  tiEE : ℝ
  teEE : ℝ
  interior : Flight Ji Zi tE tiEE
  exterior : Flight Je Ze tE teEE
  tE_pos : 0 < tE
  duration : d3 = Real.exp (-t) * (tiEE - teEE)
  start : Ji 0 = Je 0
  finish : Ji 1 = Je 1
  zPos : Ze (1/2) < Zi (1/2)
  leftDecay : EndpointDecay (Ji - Je) 0 (𝓝[>] 0)
  rightDecay : EndpointDecay (Ji - Je) 1 (𝓝[<] 1)
  columns : Je (1/2) < Ji (1/2) → Nonempty (TurnBounds (Ji - Je))
  halfTests : ∀ σ (hσ : σ = -1 ∨ σ = 1), HalfTest (interior.half σ hσ) (exterior.half σ hσ)

theorem FlightPair.criterion {d3 : ℝ} (p : FlightPair d3) : JacobiCriterion d3 := by
  have h := flight_curvature p.interior p.exterior
  have hz : IntervalIntegrable (weighted (p.Zi - p.Ze)) volume 0 1 := by
    rw [weighted_sub]
    exact p.interior.integrable.sub p.exterior.integrable
  have hint := integralData_of_decay h hz p.leftDecay p.rightDecay
  have hvar := flight_variation p.interior p.exterior p.start p.finish
  have envelope := both_halves p.interior p.exterior p.halfTests
  have hC : 0 ≤ central (p.Ji - p.Je) := by
    rcases le_or_gt (p.Ji (1/2)) (p.Je (1/2)) with hle | hgt
    · refine central_nonneg (sub_nonpos.mpr hle) ?_ ?_
      · simpa [p.start] using envelope 0 (by norm_num)
      · simpa [p.finish] using envelope 1 (by norm_num)
    · obtain ⟨b⟩ := p.columns hgt
      exact (central_pos b (sub_pos.mpr hgt)).le
  exact ⟨p.Ji - p.Je, p.t, p.tE, p.tE_pos, taylor_integral hint p.duration hvar, hint.intGap,
    hC, envelope, h.strict (sub_pos.mpr p.zPos)⟩

end Jacobi

/-- The differential and comparison inputs to the high-slope sign argument. -/
def JacobiEnvelopeCriterion (d3 : ℝ) : Prop := Nonempty (Jacobi.FlightPair d3)

theorem jacobi_envelope_sign {d3 : ℝ} (h : JacobiEnvelopeCriterion d3) : d3 < 0 := by
  obtain ⟨p⟩ := h
  exact jacobi_sign p.criterion

end FourCycles
