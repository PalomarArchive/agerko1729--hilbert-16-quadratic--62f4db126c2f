module

public import FourCycles.CubicFamily

@[expose] public section

/-!
# The normalized cubic closure equation

At fixed a and m = σ a, the speed polynomial has one remaining
parameter b. We use the compact reciprocal coordinates of (4.15),
on the whole interval from −1 to 1. The positive and negative
halves are paired. This integral is twice the F of §4.2.
-/

noncomputable section

namespace FourCycles.Cubic.Closure.Root

open Set Filter MeasureTheory
open scoped Topology

def k (x : ℝ) := x * (1 - x ^ 2)
def P (a m b x : ℝ) := 1 - x ^ 2 + a * x ^ 2 + m * x ^ 3 - b * k x
def j (a m b x : ℝ) := x / P a m b x
def F (a m b : ℝ) := ∫ x in (0 : ℝ)..1, j a m b x + j a m b (-x)

def Admissible (a m b : ℝ) : Prop := ∀ x ∈ Icc (-1 : ℝ) 1, 0 < P a m b x

variable {a m b : ℝ}

private theorem upper {x : ℝ} (hx : x ∈ Icc 0 1) : x ∈ Icc (-1 : ℝ) 1 :=
  ⟨by linarith only [hx.1], hx.2⟩

private theorem lower {x : ℝ} (hx : x ∈ Icc 0 1) : -x ∈ Icc (-1 : ℝ) 1 :=
  ⟨by linarith only [hx.2], by linarith only [hx.1]⟩

theorem initial (hm : |m| < a) : Admissible a m 0 := by
  intro x hx
  have hax : |x| ≤ 1 := abs_le.mpr hx
  have hm' : 0 < a + m * x := by
    have hh : |m * x| ≤ |m| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) hax
    linarith only [neg_abs_le (m * x), hh, hm]
  have h₁ : 0 ≤ 1 - x ^ 2 := by nlinarith only [hx.1, hx.2]
  rcases eq_or_ne x 0 with rfl | hx₀
  · norm_num [P]
  · unfold P
    linarith only [mul_pos (sq_pos_of_ne_zero hx₀) hm', h₁]

theorem regular (h : Admissible a m b) :
    ContinuousOn (j a m b) (Icc 0 1) ∧ ContinuousOn (fun x => j a m b (-x)) (Icc 0 1) := by
  have hp : Continuous (P a m b) := by unfold P k; fun_prop
  have hj : ContinuousOn (j a m b) (Icc (-1) 1) :=
    continuousOn_id.div hp.continuousOn (fun x hx => (h x hx).ne')
  exact ⟨hj.mono (fun _ hx => upper hx), hj.comp continuous_neg.continuousOn (fun _ hx => lower hx)⟩

theorem F_split (h : Admissible a m b) : F a m b =
    (∫ x in (0 : ℝ)..1, j a m b x) + (∫ x in (0 : ℝ)..1, j a m b (-x)) :=
  intervalIntegral.integral_add ((regular h).1.intervalIntegrable_of_Icc zero_le_one)
    ((regular h).2.intervalIntegrable_of_Icc zero_le_one)

private theorem gain {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hle : ∀ x ∈ Ioc 0 1, f x ≤ g x) (hlt : f (1 / 2) < g (1 / 2)) :
    (∫ x in (0 : ℝ)..1, f x) < ∫ x in (0 : ℝ)..1, g x := by
  have hh : 0 < (∫ x in (0 : ℝ)..1, g x - f x) :=
    intervalIntegral.integral_pos zero_lt_one (hg.sub hf) (fun x hx => sub_nonneg.mpr (hle x hx))
      ⟨1 / 2, by norm_num, sub_pos.mpr hlt⟩
  rw [intervalIntegral.integral_sub (hg.intervalIntegrable_of_Icc zero_le_one)
    (hf.intervalIntegrable_of_Icc zero_le_one), sub_pos] at hh
  exact hh

theorem initial_sign (hm : 0 < m) (h : Admissible a m 0) : F a m 0 < 0 := by
  have hh (x : ℝ) (hx : x ∈ Ioc 0 1) : j a m 0 x + j a m 0 (-x) < 0 := by
    have hx' : x ∈ Icc 0 1 := ⟨hx.1.le, hx.2⟩
    have hp := h _ (upper hx')
    have hn := h _ (lower hx')
    have he : P a m 0 (-x) < P a m 0 x := by
      unfold P
      linarith only [mul_pos hm (pow_pos hx.1 3)]
    rw [j, j, neg_div, ← sub_eq_add_neg, sub_neg]
    exact div_lt_div_of_pos_left hx.1 hn he
  have hg := gain (g := fun _ => 0) ((regular h).1.add (regular h).2) continuousOn_const
    (fun x hx => (hh x hx).le) (hh _ (by norm_num))
  simpa only [F, Pi.add_apply, intervalIntegral.integral_zero] using hg

theorem monotone_half {l r : ℝ} (hl : Admissible a m l) (hr : Admissible a m r) (hle : l < r) :
    (∫ x in (0 : ℝ)..1, j a m l x) < (∫ x in (0 : ℝ)..1, j a m r x) ∧
    (∫ x in (0 : ℝ)..1, j a m l (-x)) < (∫ x in (0 : ℝ)..1, j a m r (-x)) := by
  have hh (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) : j a m l x ≤ j a m r x ∧
      (x ≠ 0 → x ^ 2 < 1 → j a m l x < j a m r x) := by
    have ht : x * P a m l x - x * P a m r x = (r - l) * x ^ 2 * (1 - x ^ 2) := by
      unfold P k
      ring
    have h₀ : 0 ≤ 1 - x ^ 2 := by nlinarith only [hx.1, hx.2]
    have h₁ := sub_pos.mpr hle
    constructor
    · apply (div_le_div_iff₀ (hl x hx) (hr x hx)).mpr
      rw [← sub_nonneg, ht]
      positivity
    · intro hx₀ hlt
      apply (div_lt_div_iff₀ (hl x hx) (hr x hx)).mpr
      rw [← sub_pos, ht]
      exact mul_pos (mul_pos h₁ (sq_pos_of_ne_zero hx₀)) (sub_pos.mpr hlt)
  exact ⟨gain (regular hl).1 (regular hr).1 (fun x hx => (hh _ (upper ⟨hx.1.le, hx.2⟩)).1)
    ((hh (1 / 2) (by norm_num)).2 (by norm_num) (by norm_num)),
    gain (regular hl).2 (regular hr).2 (fun x hx => (hh _ (lower ⟨hx.1.le, hx.2⟩)).1)
      ((hh (-(1 / 2)) (by norm_num)).2 (by norm_num) (by norm_num))⟩

theorem strictMono : StrictMonoOn (F a m) {b | Admissible a m b} := by
  intro l hl r hr hlt
  obtain ⟨h₁, h₂⟩ := monotone_half hl hr hlt
  rw [F_split hl, F_split hr]
  exact add_lt_add h₁ h₂

/-- At the upper endpoint of the admissible b-interval the polynomial
has a zero on the positive half. -/
structure Wall (a m : ℝ) where
  b : ℝ
  x : ℝ
  b_pos : 0 < b
  interior : x ∈ Ioo 0 1
  root : P a m b x = 0
  nonneg : ∀ t ∈ Icc (-1 : ℝ) 1, 0 ≤ P a m b t

theorem exists_wall (hm : |m| < a) : Nonempty (Wall a m) := by
  let g := fun x => k x / P a m 0 x
  have hp := initial hm
  have hk : Continuous k := by unfold k; fun_prop
  have hf : Continuous (P a m 0) := by unfold P; fun_prop
  have hc : ContinuousOn g (Icc (-1 : ℝ) 1) :=
    hk.continuousOn.div hf.continuousOn (fun t ht => (hp t ht).ne')
  obtain ⟨x, hx, he⟩ := isCompact_Icc.exists_isMaxOn ⟨0, by norm_num⟩ hc
  have h₀ : 0 < g (1 / 2) :=
    div_pos (by norm_num [k]) (hp _ (by norm_num))
  have hg : 0 < g x := h₀.trans_le (he (by norm_num))
  have hxk : 0 < k x := (div_pos_iff_of_pos_right (hp x hx)).mp hg
  have hxi : x ∈ Ioo 0 1 := by
    have h : 0 ≤ 1 - x ^ 2 := by nlinarith only [hx.1, hx.2]
    refine ⟨pos_of_mul_pos_left hxk h, hx.2.lt_of_ne ?_⟩
    rintro rfl
    norm_num [k] at hxk
  have hfact (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
      P a m (g x)⁻¹ t = P a m 0 t * (g x - g t) / g x := by
    have hd := (hp t ht).ne'
    have he' : g t * P a m 0 t = k t := div_mul_cancel₀ _ hd
    have ht' : P a m (g x)⁻¹ t = P a m 0 t - k t / g x := by unfold P; ring
    rw [ht', ← he']
    field_simp
  refine ⟨⟨(g x)⁻¹, x, inv_pos.mpr hg, hxi, ?_, ?_⟩⟩
  · rw [hfact _ hx, sub_self, mul_zero, zero_div]
  · intro t ht
    rw [hfact _ ht]
    exact div_nonneg (mul_nonneg (hp t ht).le (sub_nonneg.mpr (he ht))) hg.le

namespace Wall

variable (w : Wall a m)

theorem admissible (hm : |m| < a) (hb : b ∈ Ico 0 w.b) : Admissible a m b := by
  intro t ht
  apply pos_of_mul_pos_right _ w.b_pos.le
  have h : w.b * P a m b t = (w.b - b) * P a m 0 t + b * P a m w.b t := by unfold P; ring
  rw [h]
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hb.2) (initial hm _ ht))
    (mul_nonneg hb.1 (w.nonneg t ht))

theorem below (h : Admissible a m b) : b < w.b := by
  have hk : 0 < k w.x := by
    have ht : 0 < 1 - w.x ^ 2 := by nlinarith only [w.interior.1, w.interior.2]
    exact mul_pos w.interior.1 ht
  have he : P a m b w.x = (w.b - b) * k w.x := by
    have h' := w.root
    unfold P at h' ⊢
    linarith only [h']
  have hp := h _ (upper (Ioo_subset_Icc_self w.interior))
  rw [he] at hp
  exact sub_pos.mp (pos_of_mul_pos_left hp hk.le)

/-- The first wall zero is at least double. -/
theorem expansion (t : ℝ) :
    P a m w.b t = (t - w.x) ^ 2 * (a - 1 + (m + w.b) * (t + 2 * w.x)) := by
  have hmin : IsLocalMin (P a m w.b) w.x := by
    filter_upwards [Ioo_mem_nhds w.interior.1 w.interior.2] with y hy
    rw [w.root]
    exact w.nonneg y (upper (Ioo_subset_Icc_self hy))
  have hd : HasDerivAt (P a m w.b) (-w.b + 2 * (a - 1) * w.x + 3 * (m + w.b) * w.x ^ 2) w.x := by
    have h := hasDerivAt_id' w.x
    have hk := h.mul ((h.pow 2).const_sub 1)
    apply (((((h.pow 2).const_sub 1).add ((h.pow 2).const_mul a)).add
      ((h.pow 3).const_mul m)).sub (hk.const_mul w.b)).congr_deriv
    dsimp
    ring
  have h₁ := hmin.hasDerivAt_eq_zero hd
  have h₀ := w.root
  unfold P k at h₀ ⊢
  linear_combination h₀ + (t - w.x) * h₁

end Wall

theorem admissible_near (h : Admissible a m b) : ∀ᶠ r in 𝓝 b, Admissible a m r := by
  have hp : Continuous (fun q : ℝ × ℝ => P a m q.1 q.2) := by unfold P k; fun_prop
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro x hx
  exact continuousAt_const.eventually_lt hp.continuousAt (h x hx)

def jb (a m b x : ℝ) := x * k x / P a m b x ^ 2

theorem j_deriv {x : ℝ} (hx : P a m b x ≠ 0) :
    HasDerivAt (fun t => j a m t x) (jb a m b x) b := by
  have hf := ((hasDerivAt_id' b).mul_const (k x)).const_sub (1 - x ^ 2 + a * x ^ 2 + m * x ^ 3)
  apply ((hasDerivAt_const b x).fun_div hf hx).congr_deriv
  unfold jb P
  ring

theorem F_deriv (h : ∀ᶠ r in 𝓝 b, Admissible a m r) :
    HasDerivAt (F a m) (∫ x in (0 : ℝ)..1, jb a m b x + jb a m b (-x)) b := by
  let f := fun q : ℝ × ℝ => j a m q.1 q.2 + j a m q.1 (-q.2)
  have hh : ∀ᶠ r in 𝓝 b, ∀ x ∈ Icc 0 1, ContDiffAt ℝ 1 f (r, x) := by
    filter_upwards [h] with r hr x hx
    have hp : P a m r x ≠ 0 := (hr _ (upper hx)).ne'
    have hn : P a m r (-x) ≠ 0 := (hr _ (lower hx)).ne'
    have hp' : ContDiff ℝ 1 (fun q : ℝ × ℝ => P a m q.1 q.2) := by unfold P k; fun_prop
    have hn' : ContDiff ℝ 1 (fun q : ℝ × ℝ => P a m q.1 (-q.2)) := by unfold P k; fun_prop
    exact (contDiffAt_snd.div hp'.contDiffAt hp).add (contDiffAt_snd.neg.div hn'.contDiffAt hn)
  exact parameter_deriv hh (fun x hx =>
    (j_deriv (h.self_of_nhds _ (upper hx)).ne').add (j_deriv (h.self_of_nhds _ (lower hx)).ne'))

theorem F_deriv_pos (h : ∀ᶠ r in 𝓝 b, Admissible a m r) : 0 < deriv (F a m) b := by
  have hc : ContinuousOn (jb a m b) (Icc (-1) 1) := by
    have hp : Continuous (P a m b) := by unfold P k; fun_prop
    have hk : Continuous k := by unfold k; fun_prop
    exact (continuousOn_id.mul hk.continuousOn).div (hp.continuousOn.pow 2)
      (fun x hx => pow_ne_zero 2 (h.self_of_nhds _ hx).ne')
  have hh : ContinuousOn (fun x => jb a m b x + jb a m b (-x)) (Icc 0 1) :=
    (hc.mono (fun _ hx => upper hx)).add (hc.comp continuous_neg.continuousOn (fun _ hx => lower hx))
  have h₀ (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) : 0 ≤ jb a m b x := by
    have ht : 0 ≤ 1 - x ^ 2 := by nlinarith only [hx.1, hx.2]
    unfold jb k
    rw [← mul_assoc, ← pow_two]
    positivity
  rw [(F_deriv h).deriv]
  apply intervalIntegral.integral_pos zero_lt_one hh
  · intro x hx
    exact add_nonneg (h₀ _ (upper ⟨hx.1.le, hx.2⟩)) (h₀ _ (lower ⟨hx.1.le, hx.2⟩))
  · have hp := h.self_of_nhds (1 / 2) (by norm_num)
    have hx : 0 < jb a m b (1 / 2) := div_pos (by norm_num [k]) (pow_pos hp 2)
    exact ⟨1 / 2, by norm_num, add_pos_of_pos_of_nonneg hx (h₀ _ (by norm_num))⟩

namespace Wall

variable (w : Wall a m)

def C : ℝ := 1 + |a - 1| + 3 * |m + w.b|

theorem C_pos : 0 < w.C := by unfold C; positivity

/-- A quadratic upper bound for the denominator near its first
contact. The perturbed parameter is a squared distance from the wall. -/
theorem contact_bound {e t : ℝ} (he : 0 < e) (he' : w.x + e ≤ 1)
    (ht : t ∈ Icc w.x (w.x + e)) :
    P a m (w.b - e ^ 2) t ≤ w.C * e ^ 2 := by
  have ht₀ := w.interior.1.trans_le ht.1
  have ht₁ := ht.2.trans he'
  have hk : k t ≤ 1 := by
    unfold k
    linarith only [pow_pos ht₀ 3, ht₁]
  have hd : (t - w.x) ^ 2 ≤ e ^ 2 := by
    apply (sq_le_sq₀ (sub_nonneg.mpr ht.1) he.le).mpr
    linarith only [ht.2]
  have ha : a - 1 + (m + w.b) * (t + 2 * w.x) ≤ |a - 1| + 3 * |m + w.b| := by
    have hp : 0 ≤ t + 2 * w.x := by linarith only [ht₀, w.interior.1]
    have hh : t + 2 * w.x ≤ 3 := by linarith only [ht₁, w.interior.2]
    linarith only [le_abs_self (a - 1), mul_le_mul_of_nonneg_right (le_abs_self (m + w.b)) hp,
      mul_le_mul_of_nonneg_left hh (abs_nonneg (m + w.b))]
  have heq : P a m (w.b - e ^ 2) t = P a m w.b t + e ^ 2 * k t := by unfold P; ring
  rw [heq, w.expansion]
  unfold C
  linarith only [mul_le_mul_of_nonneg_left ha (sq_nonneg (t - w.x)),
    mul_le_mul_of_nonneg_right hd (show 0 ≤ |a - 1| + 3 * |m + w.b| by positivity),
    mul_le_mul_of_nonneg_left hk (sq_nonneg e)]

theorem lower_bound (hm : |m| < a) {e : ℝ} (he : 0 < e) (he' : w.x + e ≤ 1)
    (hb : e ^ 2 < w.b) :
    w.x / (w.C * e) + (∫ x in (0 : ℝ)..1, j a m 0 (-x)) < F a m (w.b - e ^ 2) := by
  let b := w.b - e ^ 2
  have hb₀ : 0 < b := sub_pos.mpr hb
  have had : Admissible a m b := w.admissible hm ⟨hb₀.le, sub_lt_self _ (pow_pos he 2)⟩
  change _ < F a m b
  rw [F_split had]
  apply add_lt_add_of_le_of_lt _ (monotone_half (initial hm) had hb₀).2
  have hx := w.interior.1
  have hC := w.C_pos
  have hx' : w.x ≤ w.x + e := by linarith only [he]
  have hu : Icc w.x (w.x + e) ⊆ Icc 0 1 := Icc_subset_Icc hx.le he'
  have hj := (regular had).1
  have hne : 0 ≤ᵐ[volume.restrict (Ioc 0 1)] j a m b := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact div_nonneg ht.1.le (had t (upper (Ioc_subset_Icc_self ht))).le
  have hle := intervalIntegral.integral_mono_interval hx.le hx' he' hne
    (hj.intervalIntegrable_of_Icc zero_le_one)
  apply le_trans _ hle
  have hv (t : ℝ) (ht : t ∈ Icc w.x (w.x + e)) : w.x / (w.C * e ^ 2) ≤ j a m b t := by
    have hp := had _ (upper (hu ht))
    exact div_le_div₀ (hx.trans_le ht.1).le ht.1 hp (w.contact_bound he he' ht)
  have hbnd := intervalIntegral.integral_mono_on (μ := volume) hx' intervalIntegrable_const
    ((hj.mono hu).intervalIntegrable_of_Icc hx') hv
  rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at hbnd
  convert! hbnd using 1
  field_simp

/-- Unbounded growth from the positive tail. No estimate involving
a derivative at infinity is needed. -/
theorem unbounded (hm : |m| < a) (B : ℝ) : ∃ b ∈ Ioo 0 w.b, B < F a m b := by
  let u := ∫ x in (0 : ℝ)..1, j a m 0 (-x)
  let A := |B - u| + 1
  have hA : 0 < A := by unfold A; positivity
  have hh : B - u < A := by unfold A; linarith only [le_abs_self (B - u)]
  have hx := w.interior.1
  have hC := w.C_pos
  obtain ⟨e, he, he'⟩ := exists_between
    (lt_min (sub_pos.mpr w.interior.2) (lt_min w.b_pos (div_pos hx (mul_pos hC hA))))
  have he₁ := lt_of_lt_of_le he' (min_le_left _ _)
  have he₂ := lt_of_lt_of_le he' (min_le_right _ _)
  have he₃ := lt_of_lt_of_le he₂ (min_le_left _ _)
  have he₄ := (lt_div_iff₀ (mul_pos hC hA)).mp (lt_of_lt_of_le he₂ (min_le_right _ _))
  have hp : e ^ 2 < w.b := by nlinarith only [he, he₁, he₃, hx]
  have hbound := w.lower_bound hm he (by linarith only [he₁]) hp
  have hlt : A < w.x / (w.C * e) := by
    apply (lt_div_iff₀ (mul_pos hC he)).mpr
    linarith only [he₄]
  exact ⟨_, ⟨sub_pos.mpr hp, sub_lt_self _ (pow_pos he 2)⟩,
    lt_trans (by change B < _ + u; linarith only [hlt, hh]) hbound⟩

end Wall

/-- The integral vanishes and the polynomial is strictly positive
on the entire normalized velocity interval. -/
structure Solves (a m b : ℝ) : Prop where
  admissible : Admissible a m b
  zero : F a m b = 0

theorem Solves.unique {b' : ℝ} (h : Solves a m b) (h' : Solves a m b') : b = b' :=
  strictMono.injOn h.admissible h'.admissible (h.zero.trans h'.zero.symm)

theorem positive_root (hm : |m| < a) (hm₀ : 0 < m) : ∃ b, 0 < b ∧ Solves a m b := by
  obtain ⟨w⟩ := exists_wall hm
  obtain ⟨c, hc, hc₀⟩ := w.unbounded hm 0
  have hcont : ContinuousOn (F a m) (Icc 0 c) := by
    intro t ht
    exact (F_deriv (admissible_near (w.admissible hm ⟨ht.1, ht.2.trans_lt hc.2⟩))).continuousAt.continuousWithinAt
  have h₀ := initial_sign hm₀ (initial hm)
  obtain ⟨b, hb, he⟩ := intermediate_value_Icc hc.1.le hcont ⟨h₀.le, hc₀.le⟩
  have hp : 0 < b := by
    rcases hb.1.eq_or_lt with rfl | h
    · linarith only [he, h₀]
    · exact h
  exact ⟨b, hp, w.admissible hm ⟨hp.le, hb.2.trans_lt hc.2⟩, he⟩

theorem mirror (x : ℝ) : P a (-m) (-b) x = P a m b (-x) := by unfold P k; ring

theorem Solves.mirror (h : Solves a m b) : Solves a (-m) (-b) := by
  constructor
  · intro x hx
    rw [Root.mirror]
    exact h.admissible _ ⟨by linarith only [hx.2], by linarith only [hx.1]⟩
  · have he : F a (-m) (-b) = -F a m b := by
      unfold F
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro x _
      dsimp only
      simp only [j, Root.mirror, neg_neg]
      ring
    rw [he, h.zero, neg_zero]

theorem neutral (ha : 0 < a) : Solves a 0 0 := by
  refine ⟨initial (by simpa using ha), ?_⟩
  have hk (x : ℝ) : P a 0 0 (-x) = P a 0 0 x := by unfold P; ring
  simp only [F, j, hk, neg_div, add_neg_cancel, intervalIntegral.integral_zero]

/-- Existence and uniqueness at fixed a for both signs of σ. -/
theorem unique_root (hm : |m| < a) : ∃! b, Solves a m b := by
  have h : ∃ b, Solves a m b := by
    rcases lt_trichotomy m 0 with hn | rfl | hp
    · obtain ⟨b, _, hb⟩ := positive_root (by rwa [abs_neg]) (neg_pos.mpr hn)
      exact ⟨-b, by simpa only [neg_neg] using hb.mirror⟩
    · exact ⟨0, neutral (by simpa using hm)⟩
    · obtain ⟨b, _, hb⟩ := positive_root hm hp
      exact ⟨b, hb⟩
  obtain ⟨b, hb⟩ := h
  exact ⟨b, hb, fun _ ht => ht.unique hb⟩

def solution (a m : ℝ) := if hm : |m| < a then (unique_root hm).choose else 0

theorem solves (hm : |m| < a) : Solves a m (solution a m) := by
  rw [solution, dif_pos hm]
  exact (unique_root hm).choose_spec.1

theorem Solves.pos (h : Solves a m b) (hm : |m| < a) (hp : 0 < m) : 0 < b := by
  obtain ⟨c, hc, ht⟩ := positive_root hm hp
  rwa [h.unique ht]

theorem Solves.neg (h : Solves a m b) (hm : |m| < a) (hn : m < 0) : b < 0 := by
  exact neg_pos.mp (h.mirror.pos (by rwa [abs_neg]) (neg_pos.mpr hn))

theorem Solves.r_pos (h : Solves a m b) (hm : |m| < a) (hm' : m ≠ 0) : 0 < m / b := by
  rcases lt_or_gt_of_ne hm' with hn | hp
  · exact div_pos_of_neg_of_neg hn (h.neg hm hn)
  · exact div_pos hp (h.pos hm hp)

/-- Link the single-parameter closure equation to normalized velocity
polynomials, including the mirrored choice of b. -/
theorem coordinates_iff {z : ℝ} (c : Coordinates z) :
    Solves c.w.a (c.b * c.w.r) c.b ↔ c.Positive ∧ c.Closed := by
  have he (x : ℝ) : P c.w.a (c.b * c.w.r) c.b x = c.poly x := by
    unfold P k Coordinates.poly Weights.s Weights.δ Weights.h
    ring
  have h₁ : Admissible c.w.a (c.b * c.w.r) c.b ↔ c.Positive := by
    constructor
    · intro h
      apply c.positive
      intro x hx
      rw [← (c.pair x).1, ← he x, ← he (-x)]
      exact mul_pos (h x (upper hx)) (h (-x) (lower hx))
    · intro h x hx
      rw [he]
      exact c.poly_pos h hx
  have h₂ (hf : c.Positive) : F c.w.a (c.b * c.w.r) c.b = 0 ↔ c.Closed := by
    have hg : F c.w.a (c.b * c.w.r) c.b = 2 * c.b * ∫ x in (0 : ℝ)..1, c.w.f x := by
      rw [F, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le zero_le_one] at hx
      have hp := c.poly_pos hf (upper hx)
      have hn := c.poly_pos hf (lower hx)
      dsimp only
      simp only [j, he, Weights.f]
      rw [← (c.pair x).1]
      field_simp
      linear_combination x * (c.pair x).2.1
    rw [hg, mul_eq_zero, or_iff_right (mul_ne_zero two_ne_zero c.b_ne), c.closed_iff hf]
    rfl
  constructor
  · intro h
    have hp := h₁.mp h.admissible
    exact ⟨hp, (h₂ hp).mp h.zero⟩
  · rintro ⟨hf, hc⟩
    exact ⟨h₁.mpr hf, (h₂ hf).mpr hc⟩

def Solves.weights (h : Solves a m b) (hm : |m| < a) (hm' : m ≠ 0) : Weights := by
  have hr := h.r_pos hm hm'
  have hb : b ≠ 0 := by intro he; simp [he] at hr
  refine ⟨a, |b|, m / b, (abs_nonneg _).trans_lt hm, abs_pos.mpr hb, hr, ?_⟩
  rw [← abs_of_pos hr, ← abs_mul, mul_div_cancel₀ _ hb]
  exact hm

/-- Supply the polynomial data needed by (4.18) from the unique
solution of the scalar closure equation. -/
def coordinates (hm : |m| < a) (hm' : m ≠ 0) {z a₀ d : ℝ}
    (hz : 0 < z) (hz' : z < 1) (ha₀ : 0 < a₀) (hd : 0 < d)
    (hn : d ^ 2 * (1 - z ^ 2) ^ 2 = 4 * z) : Coordinates z :=
  ⟨(solves hm).weights hm hm', hz, hz', a₀, d, solution a m, ha₀, hd, hn,
    (sq_abs (solution a m)).symm⟩

theorem coordinates_solves (hm : |m| < a) (hm' : m ≠ 0) {z a₀ d : ℝ}
    (hz : 0 < z) (hz' : z < 1) (ha₀ : 0 < a₀) (hd : 0 < d)
    (hn : d ^ 2 * (1 - z ^ 2) ^ 2 = 4 * z) :
    let c := coordinates hm hm' hz hz' ha₀ hd hn
    c.b * c.w.r = m ∧ c.Positive ∧ c.Closed := by
  let c := coordinates hm hm' hz hz' ha₀ hd hn
  have hr : c.b * c.w.r = m := mul_div_cancel₀ _ c.b_ne
  refine ⟨hr, (coordinates_iff c).mp ?_⟩
  rw [hr]
  exact solves hm

end FourCycles.Cubic.Closure.Root
