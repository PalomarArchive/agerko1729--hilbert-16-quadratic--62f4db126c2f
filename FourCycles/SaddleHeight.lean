module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import FourCycles.Indefinite
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

@[expose] public section

/-!
# The two branches of the saddle height (§§7 and 10)

The height is strictly decreasing on (0,A] and strictly increasing
on [A,∞). We define the two inverse branches using `invFunOn`.
Only heights in the image are used. Differentiability holds locally
even at a positive turning height because the inverses use the full
wing, not just the segment in the projection of a given orbit.
-/

namespace FourCycles.Params

/-- The normalized field with two opposite damping zeros, excluding
the degeneracies of the primitive other than q = -1. -/
def saddleRange (p : Params) : Prop := 0 < p.A ∧ p.k ≠ 0 ∧ p.q ≠ 0 ∧ 1 + 2 * p.q ≠ 0

theorem saddleRange_of_positive (p : Params) (hA : 0 < p.A) (hq : 0 < p.q) (h : p.q < 1) :
    p.saddleRange :=
  ⟨hA, (sub_pos.mpr h).ne', hq.ne', by linarith⟩

theorem saddleRange_of_cases (p : Params) (h : p.indefinite ∨ p.oneDirection) : p.saddleRange := by
  rcases h with h | h
  · exact p.saddleRange_of_positive h.1 h.2.2.1 h.2.2.2
  have hd : 1 + 2 * p.q ≠ 0 := by intro he; apply h.2.2.1; linarith
  rcases h.2.1 with hq | hq <;> exact ⟨h.1, by unfold k; linarith, by linarith, hd⟩

theorem flipped_range (p : Params) (h : p.saddleRange) : p.flipped.saddleRange :=
  ⟨one_div_pos.mpr h.1, h.2⟩

end FourCycles.Params

namespace FourCycles.Saddle
open Set Filter
open scoped Topology
noncomputable section

variable (p : Params) (hp : p.saddleRange)

include hp in
theorem A_pos : 0 < p.A := hp.1

theorem height_zero : height p p.A = 0 := by simp [height]

private theorem resonance (hr : p.q = -1) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (height p) (heightD p y) y := by
  have he : height p =ᶠ[𝓝 y] (fun x => F p p.A + x ^ 2 / 2 + (1 - p.A) * x +
      p.A * (Real.log p.A - Real.log x)) := by
    filter_upwards [eventually_gt_nhds hy] with x hx
    have hx' : F p x = -x ^ 2 / 2 - (1 - p.A) * x := by
      norm_num [F, K, S, Params.k, hr, Real.rpow_two]
      field_simp
      ring
    rw [height, ite_eq_left hr, hx']
    ring
  have hd := ((((hasDerivAt_id y).pow 2).div_const 2).const_add (F p p.A)).add
    ((hasDerivAt_id y).const_mul (1 - p.A))
  have hd' := hd.add (((Real.hasDerivAt_log hy.ne').const_sub (Real.log p.A)).const_mul p.A)
  convert! hd'.congr_of_eventuallyEq he using 1
  norm_num [heightD, S, Params.k, hr, Real.rpow_two]
  field_simp
  ring

include hp in
theorem height_derivative {y : ℝ} (hy : 0 < y) :
    HasDerivAt (height p) (heightD p y) y := by
  obtain ⟨_, hk, hq, _⟩ := hp
  by_cases hr : p.q = -1
  · exact resonance p hr hy
  rw [height_eq p hr]
  simpa only [neg_neg] using
    (F_deriv_regular p hk hq (by intro he; apply hr; linarith) hy).const_sub (F p p.A)

include hp in
theorem height_strict_derivative {y : ℝ} (hy : 0 < y) :
    HasStrictDerivAt (height p) (heightD p y) y := by
  refine hasStrictDerivAt_of_hasDerivAt_of_continuousAt ?_ ?_
  · filter_upwards [eventually_gt_nhds hy] with x hx
    exact height_derivative p hp hx
  · have hS := (S_deriv p hy).continuousAt
    unfold heightD
    exact (((continuousAt_id.sub continuousAt_const).mul
      (continuousAt_const.add continuousAt_id)).mul hS).div (continuousAt_id.pow 3) (by positivity)

theorem heightD_left {y : ℝ} (hy : 0 < y) (hy' : y < p.A) : heightD p y < 0 :=
  div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (sub_neg.mpr hy') (by positivity)) (S_pos p hy)) (by positivity)

theorem heightD_right {y : ℝ} (hy : 0 < y) (hy' : p.A < y) : 0 < heightD p y := by
  have := S_pos p hy
  have := sub_pos.mpr hy'
  unfold heightD
  positivity

include hp in
theorem height_anti : StrictAntiOn (height p) (Ioc 0 p.A) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
    (fun x hx => (height_derivative p hp hx.1).continuousAt.continuousWithinAt)
  rw [interior_Ioc]
  intro x hx
  rw [(height_derivative p hp hx.1).deriv]
  exact heightD_left p hx.1 hx.2

include hp in
theorem height_mono : StrictMonoOn (height p) (Ici p.A) := by
  have hA := A_pos p hp
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
    (fun x hx => (height_derivative p hp (hA.trans_le hx)).continuousAt.continuousWithinAt)
  rw [interior_Ici]
  intro x hx
  rw [(height_derivative p hp (hA.trans hx)).deriv]
  exact heightD_right p (hA.trans hx) hx

include hp in
theorem height_pos {y : ℝ} (hy : 0 < y) (hy' : y ≠ p.A) : 0 < height p y := by
  rw [← height_zero p]
  rcases lt_or_gt_of_ne hy' with hy' | hy'
  · exact height_anti p hp ⟨hy, hy'.le⟩ ⟨A_pos p hp, le_rfl⟩ hy'
  · exact height_mono p hp (mem_Ici.mpr le_rfl) hy'.le hy'

def left := Function.invFunOn (height p) (Ioc 0 p.A)
def right := Function.invFunOn (height p) (Ici p.A)

include hp

theorem left_inv {y : ℝ} (hy : 0 < y) (hy' : y ≤ p.A) : left p (height p y) = y :=
  (height_anti p hp).injOn.leftInvOn_invFunOn ⟨hy, hy'⟩

theorem right_inv {y : ℝ} (hy : p.A ≤ y) : right p (height p y) = y :=
  (height_mono p hp).injOn.leftInvOn_invFunOn hy

theorem left_deriv {y : ℝ} (hy : 0 < y) (hy' : y < p.A) :
    HasDerivAt (left p) (heightD p y)⁻¹ (height p y) := by
  have h := height_strict_derivative p hp hy
  apply (h.to_local_left_inverse (heightD_left p hy hy').ne ?_).hasDerivAt
  filter_upwards [eventually_gt_nhds hy, eventually_lt_nhds hy'] with t ht ht'
  exact left_inv p hp ht ht'.le

theorem right_deriv {y : ℝ} (hy : p.A < y) :
    HasDerivAt (right p) (heightD p y)⁻¹ (height p y) := by
  have hy' := (A_pos p hp).trans hy
  have h := height_strict_derivative p hp hy'
  apply (h.to_local_left_inverse (heightD_right p hy' hy).ne' ?_).hasDerivAt
  filter_upwards [eventually_gt_nhds hy] with t ht
  exact right_inv p hp ht.le

theorem left_spec {y x : ℝ} (hy : 0 < y) (hy' : y < p.A) (hx : x ∈ Ioc 0 (height p y)) :
    y ≤ left p x ∧ left p x < p.A ∧ height p (left p x) = x ∧
      HasDerivAt (left p) (heightD p (left p x))⁻¹ x := by
  have hc : ContinuousOn (height p) (Icc y p.A) :=
    fun t ht => (height_derivative p hp (hy.trans_le ht.1)).continuousAt.continuousWithinAt
  obtain ⟨v, hv, rfl⟩ := intermediate_value_Icc' hy'.le hc
    (show x ∈ Icc (height p p.A) (height p y) by rw [height_zero]; exact ⟨hx.1.le, hx.2⟩)
  have hv' : v < p.A := lt_of_le_of_ne hv.2 (by rintro rfl; simp [height_zero] at hx)
  rw [left_inv p hp (hy.trans_le hv.1) hv.2]
  exact ⟨hv.1, hv', rfl, left_deriv p hp (hy.trans_le hv.1) hv'⟩

theorem right_spec {y x : ℝ} (hy : p.A < y) (hx : x ∈ Ioc 0 (height p y)) :
    p.A < right p x ∧ right p x ≤ y ∧ height p (right p x) = x ∧
      HasDerivAt (right p) (heightD p (right p x))⁻¹ x := by
  have hc : ContinuousOn (height p) (Icc p.A y) :=
    fun t ht => (height_derivative p hp ((A_pos p hp).trans_le ht.1)).continuousAt.continuousWithinAt
  obtain ⟨v, hv, rfl⟩ := intermediate_value_Icc hy.le hc
    (show x ∈ Icc (height p p.A) (height p y) by rw [height_zero]; exact ⟨hx.1.le, hx.2⟩)
  have hv' : p.A < v := lt_of_le_of_ne hv.1 (by rintro rfl; simp [height_zero] at hx)
  rw [right_inv p hp hv.1]
  exact ⟨hv', hv.2, rfl, right_deriv p hp hv'⟩

end
end FourCycles.Saddle
