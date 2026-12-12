module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Differential inequalities at a regular turn

In §§4.1–4.3 the turn is time zero, the regular section is at a
positive time `s`, and a response gap satisfies `Y' ≥ a Y` except at
branch changes. The coefficient is singular, with principal part
`k / t` (`k = 3` or `k = 6`). The finite-exception hypothesis below
is local on compact subintervals of `(0,s)`. No derivative at the
section, the turn or the joins is used.
-/

noncomputable section

namespace FourCycles.Singular

open Set Filter
open scoped Topology

/-- Finitely many joins in a closed interval do not affect derivative comparison. -/
theorem le_of_deriv_nonneg_off_finset {f : ℝ → ℝ} (J : Finset ℝ) {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, t ∉ J → DifferentiableAt ℝ f t ∧ 0 ≤ deriv f t) :
    f a ≤ f b := by
  classical
  induction J using Finset.induction generalizing a b with
  | empty =>
    have h := monotoneOn_of_deriv_nonneg (convex_Icc a b) hf
      (fun t ht => (hd t (by simpa only [interior_Icc] using ht)
        (by simp)).1.differentiableWithinAt)
      (fun t ht => (hd t (by simpa only [interior_Icc] using ht) (by simp)).2)
    exact h ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  | insert x J _ ih =>
    have part {l r : ℝ} (hl : a ≤ l) (hr : r ≤ b) (hlr : l ≤ r)
        (hx : x ∉ Ioo l r) : f l ≤ f r := by
      apply ih hlr (hf.mono (Icc_subset_Icc hl hr))
      intro t ht hJ
      apply hd t ⟨hl.trans_lt ht.1, ht.2.trans_le hr⟩
      simp only [Finset.mem_insert, not_or]
      exact ⟨fun h => hx (h ▸ ht), hJ⟩
    by_cases h : x ∈ Ioo a b
    · exact (part le_rfl h.2.le h.1.le (by simp)).trans
        (part h.1.le le_rfl h.2.le (by simp))
    · exact part le_rfl le_rfl hab h

/-- A continuous regular part is needed only between the turn and the section. -/
def HasRegularPart (k : ℕ) (a : ℝ → ℝ) (s : ℝ) : Prop :=
  ∃ b : ℝ → ℝ, ContinuousOn b (Icc 0 s) ∧
    ∀ t ∈ Ioo 0 s, a t = k / t + b t

private theorem HasRegularPart.extended {k : ℕ} {a : ℝ → ℝ} {s : ℝ}
    (h : HasRegularPart k a s) (hs : 0 < s) :
    ∃ b : ℝ → ℝ, Continuous b ∧ ∀ t ∈ Ioo 0 s, a t = k / t + b t := by
  obtain ⟨b, hc, he⟩ := h
  refine ⟨fun t => b (max 0 (min t s)), ?_, ?_⟩
  · exact hc.comp_continuous (continuous_const.max (continuous_id.min continuous_const))
      (fun t => ⟨le_max_left _ _, max_le hs.le (min_le_right _ _)⟩)
  · intro t ht
    simpa only [min_eq_left ht.2.le, max_eq_right ht.1.le] using he t ht

private def weight (b : ℝ → ℝ) (t : ℝ) := Real.exp (-(∫ u in 0..t, b u))

private theorem weight_deriv {b : ℝ → ℝ} (hb : Continuous b) (t : ℝ) :
    HasDerivAt (weight b) (weight b t * (-b t)) t :=
  (hb.integral_hasStrictDerivAt 0 t).hasDerivAt.neg.exp

private theorem weight_continuous {b : ℝ → ℝ} (hb : Continuous b) :
    Continuous (weight b) :=
  continuous_iff_continuousAt.mpr (fun t => (weight_deriv hb t).continuousAt)

private def weighted (k : ℕ) (b Y : ℝ → ℝ) (t : ℝ) := weight b t * Y t / t ^ k

private theorem weighted_deriv {k : ℕ} {b Y : ℝ → ℝ} {t : ℝ}
    (ht : 0 < t) (hb : Continuous b) (hY : DifferentiableAt ℝ Y t) :
    HasDerivAt (weighted k b Y)
      (weight b t / t ^ k * (deriv Y t - (k / t + b t) * Y t)) t := by
  have hp : HasDerivAt (fun u : ℝ => u ^ k) (k / t * t ^ k) t := by
    apply ((hasDerivAt_id t).pow k).congr_deriv
    cases k with
    | zero => simp
    | succ k =>
      simp only [id_eq, mul_one, Nat.succ_sub_one, pow_succ]
      field_simp
  apply (((weight_deriv hb t).mul hY.hasDerivAt).div hp (pow_ne_zero k ht.ne')).congr_deriv
  simp only [Pi.mul_apply]
  field_simp
  ring

/-- A one-sided initial estimate suffices. It also covers the borderline
reflected branch, where the initial inequality is obtained by a limit. -/
structure Growth (k : ℕ) (a Y : ℝ → ℝ) (s : ℝ) : Prop where
  cont : ContinuousOn Y (Ioc 0 s)
  initial : ∃ C : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), -C * t ^ (k + 1) ≤ Y t
  ode : ∀ l r : ℝ, 0 < l → l < r → r < s → ∃ J : Finset ℝ,
    ∀ t ∈ Ioo l r, t ∉ J → DifferentiableAt ℝ Y t ∧ a t * Y t ≤ deriv Y t

/-- Integrate a singular differential inequality through piecewise smooth branches.
Strictness survives at the section as soon as equality fails anywhere in open time. -/
theorem Growth.compare {k : ℕ} {a Y : ℝ → ℝ} {s : ℝ}
    (h : Growth k a Y s) (hs : 0 < s) (ha : HasRegularPart k a s) :
    (∀ t ∈ Ioc 0 s, 0 ≤ Y t) ∧
      ((∃ t ∈ Ioo 0 s, Y t ≠ 0) → 0 < Y s) := by
  obtain ⟨b, hb, he⟩ := ha.extended hs
  let F := weighted k b Y
  have hc : ContinuousOn F (Ioc 0 s) :=
    ((weight_continuous hb).continuousOn.mul h.cont).div
      (continuous_id.pow k).continuousOn (fun t ht => pow_ne_zero k ht.1.ne')
  have hm {l r : ℝ} (hl : 0 < l) (hlr : l < r) (hr : r < s) : F l ≤ F r := by
    obtain ⟨J, hJ⟩ := h.ode l r hl hlr hr
    apply le_of_deriv_nonneg_off_finset J hlr.le
      (hc.mono (fun t ht => ⟨hl.trans_le ht.1, ht.2.trans hr.le⟩))
    intro t ht hj
    have ht0 := hl.trans ht.1
    obtain ⟨hd, hy⟩ := hJ t ht hj
    rw [he t ⟨ht0, ht.2.trans hr⟩] at hy
    have hF := weighted_deriv (k := k) ht0 hb hd
    refine ⟨hF.differentiableAt, ?_⟩
    rw [show deriv F t = _ from hF.deriv]
    exact mul_nonneg (div_nonneg (Real.exp_pos _).le (pow_pos ht0 k).le)
      (sub_nonneg.mpr hy)
  have hend {t : ℝ} (ht : t ∈ Ioo 0 s) : F t ≤ F s := by
    have hcl : closure (Ioo t s) = Icc t s := closure_Ioo ht.2.ne
    exact le_on_closure (fun u (hu : u ∈ Ioo t s) => hm ht.1 hu.1 hu.2)
      continuousOn_const (hc.mono (by rw [hcl]; exact fun u hu => ⟨ht.1.trans_le hu.1, hu.2⟩))
      (by rw [hcl]; exact ⟨ht.2.le, le_rfl⟩)
  obtain ⟨C, hC⟩ := h.initial
  have hF {t : ℝ} (ht : t ∈ Ioc 0 s) : 0 ≤ F t := by
    have hc' : Continuous (fun u => weight b u * (-C * u)) :=
      (weight_continuous hb).mul (continuous_const.mul continuous_id)
    have hlim : Tendsto (fun u => weight b u * (-C * u)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [ContinuousWithinAt, mul_zero] using (hc'.continuousAt (x := 0)).continuousWithinAt
        (s := Ioi 0)
    apply le_of_tendsto hlim
    filter_upwards [Ioo_mem_nhdsGT ht.1, hC] with u hu hCu
    have hle : F u ≤ F t := by
      rcases ht.2.lt_or_eq with ht' | rfl
      · exact hm hu.1 hu.2 ht'
      · exact hend hu
    apply le_trans _ hle
    apply (le_div_iff₀ (pow_pos hu.1 k)).mpr
    rw [pow_succ] at hCu
    calc
      _ = weight b u * (-C * (u ^ k * u)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hCu (Real.exp_pos _).le
  have hY {t : ℝ} (ht : t ∈ Ioc 0 s) : 0 ≤ Y t := by
    by_contra! hn
    exact (hF ht).not_gt (div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (Real.exp_pos _) hn) (pow_pos ht.1 _))
  refine ⟨fun _ ht => hY ht, ?_⟩
  rintro ⟨t, ht, hne⟩
  have hpos : 0 < F t := div_pos
    (mul_pos (Real.exp_pos _) (lt_of_le_of_ne (hY ⟨ht.1, ht.2.le⟩) hne.symm))
    (pow_pos ht.1 k)
  by_contra! hn
  exact (hpos.trans_le (hend ht)).not_ge (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hn) (pow_pos hs _).le)

/-- The coefficient of the response equation for `G` has residue six at zero.
The regular part is explicit, so no integral from the singular endpoint is taken. -/
theorem second_regular_part {z w : ℝ → ℝ} {s : ℝ}
    (hw : ContinuousOn w (Icc 0 s))
    (hexp : ∀ t ∈ Ioc 0 s, z t = t / 6 + t ^ 3 * w t)
    (hz : ∀ t ∈ Ioc 0 s, 0 < z t) :
    HasRegularPart 6 (fun t => 1 / z t) s := by
  have hden : ∀ t ∈ Icc 0 s, 1 + 6 * t ^ 2 * w t ≠ 0 := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | ht0
    · simp
    · have he : t * (1 + 6 * t ^ 2 * w t) = 6 * z t := by
        rw [hexp t ⟨ht0, ht.2⟩]
        ring
      intro hf
      rw [hf, mul_zero] at he
      linarith [hz t ⟨ht0, ht.2⟩]
  refine ⟨fun t => -36 * t * w t / (1 + 6 * t ^ 2 * w t), ?_, ?_⟩
  · exact ((continuousOn_const.mul continuousOn_id).mul hw).div
      (continuousOn_const.add ((continuousOn_const.mul (continuousOn_id.pow 2)).mul hw)) hden
  · intro t ht
    have h0 := ht.1.ne'
    have h1 := hden t ⟨ht.1.le, ht.2.le⟩
    have h2 := (hz t ⟨ht.1, ht.2.le⟩).ne'
    change 1 / z t = 6 / t + -36 * t * w t / (1 + 6 * t ^ 2 * w t)
    field_simp
    rw [hexp t ⟨ht.1, ht.2.le⟩]
    ring

/-- The first response equation has coefficient `1/(2z)` and residue three. -/
theorem first_regular_part {z : ℝ → ℝ} {s : ℝ}
    (h : HasRegularPart 6 (fun t => 1 / z t) s) :
    HasRegularPart 3 (fun t => 1 / (2 * z t)) s := by
  obtain ⟨b, hc, he⟩ := h
  refine ⟨fun t => b t / 2, hc.div_const _, ?_⟩
  intro t ht
  change 1 / (2 * z t) = 3 / t + b t / 2
  calc
    _ = (1 / z t) / 2 := by ring
    _ = (6 / t + b t) / 2 := by rw [show 1 / z t = 6 / t + b t from he t ht]
    _ = _ := by ring

/-- A strictly positive transport defect at one point precludes the identically
zero comparison gap. -/
theorem exists_ne_zero_of_defect_pos {a Y : ℝ → ℝ} {s t : ℝ}
    (ht : t ∈ Ioo 0 s) (hd : a t * Y t < deriv Y t) :
    ∃ t ∈ Ioo 0 s, Y t ≠ 0 := by
  by_contra! h
  have he : Y =ᶠ[𝓝 t] (fun _ => 0) :=
    Filter.Eventually.mono (isOpen_Ioo.mem_nhds ht) (fun u hu => h u hu)
  rw [he.deriv_eq, deriv_const, h t ht, mul_zero] at hd
  exact lt_irrefl _ hd

end FourCycles.Singular
