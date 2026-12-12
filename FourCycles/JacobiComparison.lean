module

public import FourCycles.JacobiDecay
public import Mathlib.LinearAlgebra.AffineSpace.Ordered

@[expose] public section

/-!
# Comparisons leading to the Jacobi envelope

The maximum test needs curvature order only to points where the
interior slope has fallen below the exterior slope. The location of
the maximum is a consequence of the comparison on the open half.
-/

noncomputable section

namespace FourCycles.Jacobi

open Set Filter
open scoped Topology

/-- Four times the slope deficit with the sign reversed. -/
def excess (v : Curve) (x : ℝ) := 2 * v.F x * v.F₂ x - (v.F₁ x)^2

private def multiple (a : ℝ) (v : Curve) : Curve where
  F x := a * v.F x
  F₁ x := a * v.F₁ x
  F₂ x := a * v.F₂ x
  F₃ x := a * v.F₃ x
  cont := continuousOn_const.mul v.cont
  first x hx := (v.first x hx).const_mul a
  second x hx := (v.second x hx).const_mul a
  third x hx := (v.third x hx).const_mul a

/-- Lemma 15.7. At an interior maximum above one, the
interior slope is strictly below the exterior slope. -/
theorem slope_at_maximum (i e : Curve) {A p : ℝ} (hA : 1 < A)
    (hp : p ∈ Ioo (0 : ℝ) (1/2)) (hi : 0 < i.F p) (he : excess e p < 0)
    (hm : ∀ x ∈ Icc (0 : ℝ) (1/2), i.F x ≤ A * e.F x) (heq : i.F p = A * e.F p) :
    excess i p ≤ A^2 * excess e p ∧ excess i p < excess e p := by
  obtain ⟨h₁, h₂⟩ := touch i (multiple A e) hp hm heq
  change i.F₁ p = A * e.F₁ p at h₁
  change i.F₂ p ≤ A * e.F₂ p at h₂
  have hh : excess i p ≤ A^2 * excess e p := calc
    _ ≤ 2 * i.F p * (A * e.F₂ p) - (i.F₁ p)^2 :=
      sub_le_sub_right (mul_le_mul_of_nonneg_left h₂ (by positivity)) _
    _ = _ := by rw [heq, h₁, excess]; ring
  have hn : A^2 * excess e p < excess e p := by
    simpa using mul_lt_mul_of_neg_right (show (1 : ℝ) < A^2 by nlinarith) he
  exact ⟨hh, hh.trans_lt hn⟩

/-- Slope decreases outward along the exterior leg. -/
theorem excess_le_turn (e : Curve) (he : ∀ x ∈ Icc (0 : ℝ) (1/2), 0 < e.F x)
    (hn : ∀ x ∈ Ioo (0 : ℝ) (1/2), e.F₃ x ≤ 0) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) (1/2)) :
    excess e x ≤ discriminant e := by
  have hd : ∀ y ∈ Icc (0 : ℝ) x, HasDerivAt (excess e) (2 * e.F y * e.F₃ y) y := by
    intro y hy
    have hm : y ∈ Ico (0 : ℝ) (1/2) := ⟨hy.1, hy.2.trans_lt hx.2⟩
    convert! (((e.first y hm).const_mul 2).mul (e.third y hm)).sub
      ((e.second y hm).pow 2) using 1
    ring
  obtain ⟨y, hy, hh⟩ := exists_hasDerivAt_eq_slope (excess e) _ hx.1
    (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
    (fun r hr => hd r (Ioo_subset_Icc_self hr))
  have hyy : y ∈ Ioo (0 : ℝ) (1/2) := ⟨hy.1, hy.2.trans hx.2⟩
  have hu := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (he y (Ioo_subset_Icc_self hyy)).le) (hn y hyy)
  rw [hh, sub_zero, div_le_iff₀ hx.1, zero_mul, sub_nonpos] at hu
  exact hu

/-- Local curvature order up to a point whose slope has fallen below
the exterior, as used in Lemma 15.8. -/
structure SlopeOrder (i e : Curve) : Prop where
  ePos : ∀ x ∈ Icc (0 : ℝ) (1/2), 0 < e.F x
  iPos : 0 < i.F 0
  exterior : ∀ x ∈ Ioo (0 : ℝ) (1/2), e.F₃ x ≤ 0
  eSlope : discriminant e < 0
  iSlope : 0 < discriminant i
  order : ∀ p ∈ Ioo (0 : ℝ) (1/2), excess i p < excess e p →
    LastPositive (combine 1 i e).F₃ p

/-- Compactness gives the requisite point of interior maximum. -/
theorem SlopeOrder.test {i e : Curve} (h : SlopeOrder i e)
    (hend : i.F (1/2) = e.F (1/2))
    (hw : ∃ x ∈ Ioo (0 : ℝ) (1/2), e.F x < i.F x ∧ i.F 0 / e.F 0 < i.F x / e.F x) :
    HalfTest i e := by
  let R : ℝ → ℝ := i.F / e.F
  have hc : ContinuousOn R (Icc (0 : ℝ) (1/2)) :=
    i.cont.div e.cont (fun x hx => (h.ePos x hx).ne')
  obtain ⟨x, hx, hx₁, hx₀⟩ := hw
  obtain ⟨p, hp, hm⟩ := isCompact_Icc.exists_isMaxOn ⟨x, Ioo_subset_Icc_self hx⟩ hc
  have hp₀ : R 0 < R p := hx₀.trans_le (hm (Ioo_subset_Icc_self hx))
  have hA : 1 < R p := lt_of_lt_of_le
    ((one_lt_div (h.ePos x (Ioo_subset_Icc_self hx))).mpr hx₁) (hm (Ioo_subset_Icc_self hx))
  have hp' : p ∈ Ioo (0 : ℝ) (1/2) := by
    refine ⟨hp.1.lt_of_ne ?_, hp.2.lt_of_ne ?_⟩
    · rintro rfl; exact lt_irrefl _ hp₀
    · rintro rfl
      have he : R (1/2) = 1 := by
        change i.F (1/2) / e.F (1/2) = _
        rw [hend, div_self (h.ePos _ hp).ne']
      exact hA.ne' he
  have hmax : ∀ y ∈ Icc (0 : ℝ) (1/2), i.F y ≤ R p * e.F y :=
    fun y hy => (div_le_iff₀ (h.ePos y hy)).mp (hm hy)
  have heq : i.F p = R p * e.F p := (div_mul_cancel₀ _ (h.ePos p hp).ne').symm
  have hip : 0 < i.F p := by rw [heq]; exact mul_pos (lt_trans zero_lt_one hA) (h.ePos p hp)
  have hsl := slope_at_maximum i e hA hp' hip
    ((excess_le_turn e h.ePos h.exterior hp').trans_lt h.eSlope) hmax heq
  right
  refine ⟨h.ePos, h.iPos, h.exterior, h.eSlope.le, h.iSlope.le, p, hp',
    h.order p hp' hsl.2, R p - 1, sub_pos.mpr hA, ?_, ?_⟩
  · change 1 * i.F p - e.F p = _
    rw [heq]; ring
  · intro y hy
    change 1 * i.F y - e.F y ≤ _
    rw [one_mul, sub_mul, one_mul]
    exact sub_le_sub_right (hmax y hy) _

theorem SlopeOrder.of_nonpos {i e : Curve} (h : SlopeOrder i e)
    (hend : i.F (1/2) = e.F (1/2)) (hc : i.F 0 ≤ e.F 0)
    (hw : ∃ x ∈ Ioo (0 : ℝ) (1/2), e.F x < i.F x) : HalfTest i e := by
  obtain ⟨x, hx, hh⟩ := hw
  have hlow := (div_le_one (h.ePos 0 (by norm_num))).mpr hc
  have hhigh := (one_lt_div (h.ePos x (Ioo_subset_Icc_self hx))).mpr hh
  exact h.test hend ⟨x, hx, hh, hlow.trans_lt hhigh⟩


/-- The returning maximum in Lemma 15.11. A strictly positive outward
ratio derivative forces an interior maximum above the turn value. -/
theorem SlopeOrder.of_incoming {i e : Curve} (h : SlopeOrder i e)
    (hend : i.F (1/2) = e.F (1/2)) (hc : e.F 0 ≤ i.F 0)
    (hin : 0 < i.F₁ 0 * e.F 0 - i.F 0 * e.F₁ 0) : HalfTest i e := by
  have he := h.ePos 0 (by norm_num)
  let v := i.F / e.F
  let f := fun x => v x - v 0
  have h₀ : (0 : ℝ) ∈ Ico 0 (1/2) := by norm_num
  have hd : HasDerivAt f ((i.F₁ 0 * e.F 0 - i.F 0 * e.F₁ 0) / (e.F 0)^2) 0 :=
    ((i.first 0 h₀).div (e.first 0 h₀) he.ne').sub_const _
  have hm := ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsGT_le_nhdsNE 0)).eventually
    (eventually_gt_nhds (div_pos hin (sq_pos_of_pos he)))
  obtain ⟨x, hpos, hx⟩ := (hm.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1/2 by norm_num))).exists
  have hh' : 0 < f x := pos_of_slope_pos hx.1 hpos (show f 0 = 0 from sub_self _)
  have hv : v 0 < v x := sub_pos.mp hh'
  have hh : 1 < v x := ((one_le_div he).mpr hc).trans_lt hv
  exact h.test hend ⟨x, hx, (one_lt_div (h.ePos x (Ioo_subset_Icc_self hx))).mp hh, hv⟩

/-! ## The early endpoint (Lemmas 15.13 and 15.14) -/

/-- Common consequences of the affine comparisons. The last bound applies
only to long flights in the small-deficit range. -/
structure EarlyBounds (a d₁ δ t : ℝ) : Prop where
  aPos : 0 < a
  tPos : 0 < t
  deltaLo : 1/128 ≤ δ
  deltaHi : δ < 1/36
  excess : d₁ < 3 * (1/6 - Real.sqrt δ)^2
  shortSlope : t ≤ 8 → a ≤ 1/2 + δ + 2/t
  shortExcess : t ≤ 8 → d₁ < min (t^2/1080) (1/250)
  longSlope : 8 < t → a ≤ 11/20 + δ
  longExcess : 8 < t → δ < 9/1000 → d₁ < (Real.sqrt 2 - 1) * Real.sqrt δ - 3 * δ

/-- The strict endpoint inequality on all three domains. -/
theorem EarlyBounds.margin {a d₁ δ t : ℝ} (h : EarlyBounds a d₁ δ t) : a * d₁ < δ := by
  have hδ : 0 < δ := by linarith only [h.deltaLo]
  have hsq := Real.sq_sqrt hδ.le
  have hs := Real.sqrt_nonneg δ
  rcases le_or_gt d₁ 0 with hd | hd
  · exact (mul_nonpos_of_nonneg_of_nonpos h.aPos.le hd).trans_lt hδ
  rcases le_or_gt t 8 with ht | ht
  · have hx : d₁ < 1/250 := (h.shortExcess ht).trans_le (min_le_right _ _)
    have hy : d₁ < t/500 := by
      rcases le_total t 2 with hl | hr
      · have hh := (h.shortExcess ht).trans_le (min_le_left _ _)
        nlinarith only [hh, mul_le_mul_of_nonneg_left hl h.tPos.le, h.tPos]
      · linarith only [hx, hr]
    have h₁ : 2/t*d₁ < 1/250 := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ h.tPos]
      linarith
    have h₂ : (1/2+δ)*d₁ < (1/2+1/36)/250 := by
      nlinarith only [mul_lt_mul_of_pos_right h.deltaHi hd, hx]
    nlinarith only [h₁, h₂, mul_le_mul_of_nonneg_right (h.shortSlope ht) hd.le, h.deltaLo]
  rcases le_or_gt (9/1000) δ with hl | hr
  · have hlo : 47/500 < Real.sqrt δ := by nlinarith only [hsq, hs, hl]
    have hhi : Real.sqrt δ < 1/6 := by nlinarith only [hsq, h.deltaHi]
    have ha : a ≤ 559/9*δ := by linarith only [h.longSlope ht, hl]
    have hh : d₁ < 3 * (1/6 - 47/500)^2 := by
      nlinarith only [h.excess, hhi, hlo]
    nlinarith only [mul_le_mul_of_nonneg_right ha hd.le, mul_lt_mul_of_pos_left hh hδ, hδ]
  · have hlo : 11/125 < Real.sqrt δ := by nlinarith only [hsq, hs, h.deltaLo]
    have hhi : Real.sqrt 2 < 283/200 := by nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    have ha : a ≤ 559/1000 := by linarith only [h.longSlope ht, hr]
    have hh : d₁ < 7/4*δ := by
      nlinarith only [h.longExcess ht hr, mul_le_mul_of_nonneg_right hhi.le hs,
        mul_le_mul_of_nonneg_right hlo.le hs, hs, hsq]
    nlinarith only [mul_le_mul_of_nonneg_right ha hd.le, hh, hδ]

theorem EarlyBounds.excess_kappa {a d₁ δ t κ : ℝ} (h : EarlyBounds a d₁ δ t)
    (hk : κ^2 = 1/128) : d₁ < 3 * (1/6 - κ)^2 := by
  have hδ : 0 < δ := by linarith only [h.deltaLo]
  have hsq := Real.sq_sqrt hδ.le
  have hlo : κ ≤ Real.sqrt δ := by nlinarith only [hsq, hk, h.deltaLo, Real.sqrt_nonneg δ]
  have hhi : Real.sqrt δ < 1/6 := by nlinarith only [hsq, h.deltaHi]
  nlinarith only [h.excess, hhi, hlo]


variable {tE tiEE teEE : ℝ}

/-- The logarithmic turn derivatives in (15.8), obtained from their sum
and difference. -/
def SingularFlight.aTurn (i : SingularFlight tE tiEE) :=
  2 * i.J (1/2) - deriv i.J (1/2) / 2

def SingularFlight.hTurn (i : SingularFlight tE tiEE) :=
  2 * i.J (1/2) + deriv i.J (1/2) / 2

def SingularFlight.δ (i : SingularFlight tE tiEE) := 1/4 - i.C.a i.C.τ

private theorem SingularFlight.deficit (i : SingularFlight tE tiEE) :
    i.δ = (deriv i.J (1/2))^2 / 4 - i.J (1/2) * deriv (deriv i.J) (1/2) / 2 := by
  rw [δ, i.rate.slope i.C.turn, i.C.r_turn, Columns.invariant]
  ring

/-- The endpoint identity of Lemma 15.14. -/
theorem endpoint_formula (i : SingularFlight tE tiEE) (e : SingularFlight tE teEE) :
    4 * i.J (1/2) * quadratic (i.J - e.J) 0 =
      e.δ - i.δ - e.aTurn * deriv (i.J - e.J) (1/2) +
        (i.J (1/2) / e.J (1/2) - 1) * (e.aTurn * e.hTurn + e.δ) +
        (i.aTurn - e.aTurn)^2 := by
  have hc : (1/2 : ℝ) ∈ Ioo 0 1 := by norm_num
  have hn := (e.rate.pos (Ioo_subset_Icc_self hc)).ne'
  have hd := ((i.rate.diff₀ _ hc).hasDerivAt.sub (e.rate.diff₀ _ hc).hasDerivAt).deriv
  rw [quadratic, Pi.sub_apply, hd, (flight_diff₁ i.flight e.flight hc).deriv, i.deficit, e.deficit]
  unfold SingularFlight.aTurn SingularFlight.hTurn
  field_simp
  ring

theorem endpoint_pos {i : SingularFlight tE tiEE} {e : SingularFlight tE teEE}
    (h : EarlyBounds e.aTurn (deriv (i.J - e.J) (1/2)) e.δ e.C.t)
    (ht : e.J (1/2) ≤ i.J (1/2)) (hi : i.δ < 0) (he : 0 ≤ e.hTurn) :
    0 < quadratic (i.J - e.J) 0 := by
  have hc : (1/2 : ℝ) ∈ Icc 0 1 := by norm_num
  have h₀ := i.rate.pos hc
  apply pos_of_mul_pos_right _ (show 0 ≤ 4*i.J (1/2) by positivity)
  rw [endpoint_formula]
  have hq : 0 ≤ i.J (1/2) / e.J (1/2) - 1 := sub_nonneg.mpr ((one_le_div (e.rate.pos hc)).mpr ht)
  have ha : 0 ≤ e.aTurn * e.hTurn + e.δ := by
    linarith only [h.deltaLo, mul_nonneg h.aPos.le he]
  linarith only [h.margin, hi, mul_nonneg hq ha, sq_nonneg (i.aTurn - e.aTurn)]


/-! ## The two cases for the value at the turn -/

def SingularFlight.leg (i : SingularFlight tE tiEE) (σ : ℝ) (hs : σ = -1 ∨ σ = 1) :=
  i.flight.half σ hs

def leftLeg (i : SingularFlight tE tiEE) := i.leg (-1) (Or.inl rfl)

def rightLeg (i : SingularFlight tE tiEE) := i.leg 1 (Or.inr rfl)

theorem SingularFlight.discriminant_leg (i : SingularFlight tE tiEE) (σ : ℝ)
    (hs : σ = -1 ∨ σ = 1) : discriminant (i.leg σ hs) = -4 * i.δ := by
  rw [i.deficit]
  simp only [discriminant, SingularFlight.leg, Flight.half, point, mul_zero, add_zero]
  rcases hs with rfl | rfl <;> ring

private theorem leg_turn (i : SingularFlight tE tiEE) (σ : ℝ) (hs : σ = -1 ∨ σ = 1) :
    (i.leg σ hs).F 0 = i.J (1/2) := by simp [SingularFlight.leg, Flight.half, point]

private theorem leg_end (i : SingularFlight tE tiEE) :
    (leftLeg i).F (1/2) = i.J 0 ∧ (rightLeg i).F (1/2) = i.J 1 := by
  norm_num [leftLeg, rightLeg, SingularFlight.leg, Flight.half, point]

/-- The affine, switch, and exterior estimates used only for a strictly
positive turn difference. -/
structure EarlyData (i : SingularFlight tE tiEE) (e : SingularFlight tE teEE) : Prop where
  affine : EarlyBounds e.aTurn (deriv (i.J - e.J) (1/2)) e.δ e.C.t
  nPos : 0 < -deriv e.J (1/2)
  nBound : -deriv e.J (1/2) < 5/12
  hBound : Real.sqrt (1/128) < e.hTurn
  switch : i.aTurn < i.J (1/2) / e.J (1/2) * e.aTurn
  outgoing : LastPositive (combine 1 (leftLeg i) (leftLeg e)).F₃ (1/2)

theorem EarlyData.estimates {i : SingularFlight tE tiEE} {e : SingularFlight tE teEE}
    (h : EarlyData i e) (hi : i.δ < 0) : Nonempty (ColumnEstimates i e) := by
  have hk : (Real.sqrt (1/128))^2 = 1/128 := Real.sq_sqrt (by norm_num)
  refine ⟨⟨_, hk, by positivity, h.nPos, h.nBound, ?_, ?_, ?_, h.affine.excess_kappa hk⟩⟩
  · have hd := h.hBound
    unfold SingularFlight.hTurn at hd
    linarith
  · rw [hk]
    exact h.affine.deltaLo
  · exact sub_neg.mp hi

/-- The two exterior and interior Jacobi columns together with the comparisons
used in Theorem 15.18. The envelope tests and the margin are derived from
these data, including the strict/non-strict split at the turn. -/
structure ComparisonPair (d3 : ℝ) where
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
  lower : 0 < e.δ
  upper : i.δ < 0
  exterior : ∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ e.Z r
  order : ∀ σ (hs : σ = -1 ∨ σ = 1) p, p ∈ Ioo (0 : ℝ) (1/2) →
    excess (i.leg σ hs) p < excess (e.leg σ hs) p →
    LastPositive (combine 1 (i.leg σ hs) (e.leg σ hs)).F₃ p
  positive : ∀ σ (hs : σ = -1 ∨ σ = 1), ∃ x ∈ Ioo (0 : ℝ) (1/2),
    (e.leg σ hs).F x < (i.leg σ hs).F x
  early : e.J (1/2) < i.J (1/2) → EarlyData i e

namespace ComparisonPair

variable {d3 : ℝ} (p : ComparisonPair d3)

private theorem slopeOrder (σ : ℝ) (hs : σ = -1 ∨ σ = 1) :
    SlopeOrder (p.i.leg σ hs) (p.e.leg σ hs) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, p.order σ hs⟩
  · intro x hx
    apply p.e.rate.pos
    rcases hs with rfl | rfl <;> unfold point <;> constructor <;> linarith [hx.1, hx.2]
  · rw [leg_turn]
    exact p.i.rate.pos (by norm_num)
  · intro x hx
    have hr : point σ x ∈ Ioo (0 : ℝ) 1 := by
      rcases hs with rfl | rfl <;> unfold point <;> constructor <;> linarith [hx.1, hx.2]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hx.1]) (p.exterior _ hr)
  · rw [SingularFlight.discriminant_leg]
    linarith only [p.lower]
  · rw [SingularFlight.discriminant_leg]
    linarith only [p.upper]

private theorem end_match (σ : ℝ) (hs : σ = -1 ∨ σ = 1) :
    (p.i.leg σ hs).F (1/2) = (p.e.leg σ hs).F (1/2) := by
  rcases hs with rfl | rfl
  · change (leftLeg p.i).F (1/2) = (leftLeg p.e).F (1/2)
    rw [(leg_end p.i).1, (leg_end p.e).1, p.i.rate.rate_start, p.e.rate.rate_start,
      p.launch, p.i.wronskian, p.e.wronskian]
  · change (rightLeg p.i).F (1/2) = (rightLeg p.e).F (1/2)
    rw [(leg_end p.i).2, (leg_end p.e).2, p.i.rate.rate_end, p.e.rate.rate_end,
      p.finish, p.time, p.i.wronskian, p.e.wronskian]

theorem halfTest (σ : ℝ) (hs : σ = -1 ∨ σ = 1) :
    HalfTest (p.i.leg σ hs) (p.e.leg σ hs) := by
  have ho := p.slopeOrder σ hs
  have hm := p.end_match σ hs
  rcases le_or_gt (p.i.J (1/2)) (p.e.J (1/2)) with h₀ | h₀
  · refine ho.of_nonpos hm ?_ (p.positive σ hs)
    rwa [leg_turn, leg_turn]
  have hd := p.early h₀
  rcases hs with rfl | rfl
  · left
    refine ⟨hd.outgoing, ?_⟩
    have hpos := endpoint_pos hd.affine h₀.le p.upper ((Real.sqrt_nonneg _).trans hd.hBound.le)
    change 1 * _ - _ ≤ (taylor (combine 1 (p.i.flight.half (-1) _) (p.e.flight.half (-1) _))).F _
    rw [half_quadratic, show point (-1) (1/2) = 0 by norm_num [point], one_mul, hm, sub_self]
    exact hpos.le
  · refine ho.of_incoming hm (by rw [leg_turn, leg_turn]; exact h₀.le) ?_
    have hs' := hd.switch
    have he := p.e.rate.pos (show (1/2 : ℝ) ∈ Icc 0 1 by norm_num)
    rw [div_mul_eq_mul_div, lt_div_iff₀ he] at hs'
    unfold SingularFlight.aTurn at hs'
    simp only [SingularFlight.leg, Flight.half, point, add_zero, one_mul]
    nlinarith only [hs']

def columns : ColumnPair d3 where
  tE := p.tE
  tiEE := p.tiEE
  teEE := p.teEE
  i := p.i
  e := p.e
  duration := p.duration
  time := p.time
  launch := p.launch
  finish := p.finish
  turnOrder := p.turnOrder
  estimates h := (p.early h).estimates p.upper
  halfTests := p.halfTest

theorem sign (p : ComparisonPair d3) : d3 < 0 := p.columns.sign

end ComparisonPair

end FourCycles.Jacobi
