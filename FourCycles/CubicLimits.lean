module

public import FourCycles.CubicRange
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-!
# Endpoint limits of the cubic closure root

Two elementary moments bound the paired tail integral. Their
asymptotics come from one integration by parts and bounded
convergence on the compact reciprocal interval.
-/

noncomputable section

namespace FourCycles.Cubic.Closure.Root

open Set Filter MeasureTheory
open scoped Topology

namespace Limits

def h (x : ℝ) := 1 - x ^ 2
def s (a x : ℝ) := h x + a * x ^ 2
def f (a x : ℝ) := x ^ 2 * h x / s a x ^ 2
def g (a x : ℝ) := x ^ 4 / s a x ^ 2
def u (a x : ℝ) := a * x ^ 2 / s a x
def X (a : ℝ) := ∫ x in (0 : ℝ)..1, f a x
def Y (a : ℝ) := ∫ x in (0 : ℝ)..1, g a x

variable {x a : ℝ}

theorem h_nonneg (hx : x ∈ Icc 0 1) : 0 ≤ h x := by unfold h; nlinarith only [hx.1, hx.2]

theorem s_pos (ha : 0 < a) (hx : x ∈ Icc 0 1) : 0 < s a x := by
  rcases eq_or_ne x 0 with rfl | hn
  · norm_num [s, h]
  · exact add_pos_of_nonneg_of_pos (h_nonneg hx) (mul_pos ha (sq_pos_of_ne_zero hn))

theorem regular (ha : 0 < a) : ContinuousOn (f a) (Icc 0 1) ∧
    ContinuousOn (g a) (Icc 0 1) ∧ ContinuousOn (u a) (Icc 0 1) := by
  have hh : Continuous h := by unfold h; fun_prop
  have hs : Continuous (s a) := by unfold s; fun_prop
  have h₁ (x : ℝ) (hx : x ∈ Icc 0 1) := (s_pos ha hx).ne'
  have h₂ (x : ℝ) (hx : x ∈ Icc 0 1) := pow_ne_zero 2 (h₁ x hx)
  unfold f g u
  refine ⟨?_, ?_, ?_⟩ <;> fun_prop (disch := assumption)

theorem identity (ha : 0 < a) : 3 * X a + (a + 2) * Y a = 1 / a := by
  let v := fun x => x ^ 3 / s a x
  have hd (x : ℝ) (hx : x ∈ uIcc 0 1) : HasDerivAt v (3 * f a x + (a + 2) * g a x) x := by
    rw [uIcc_of_le zero_le_one] at hx
    have ht := (s_pos ha hx).ne'
    have h₂ := (hasDerivAt_id' x).pow 2
    have h₃ := (hasDerivAt_id' x).pow 3
    apply (h₃.div ((h₂.const_sub 1).add (h₂.const_mul a)) ht).congr_deriv
    dsimp
    unfold f g s h
    ring
  have h₁ := ((regular ha).1.intervalIntegrable_of_Icc (μ := volume) zero_le_one).const_mul 3
  have h₂ := ((regular ha).2.1.intervalIntegrable_of_Icc (μ := volume) zero_le_one).const_mul (a + 2)
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (h₁.add h₂)
  rw [intervalIntegral.integral_add h₁ h₂, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hh
  simpa [X, Y, v, s, h] using hh

theorem bounded_u (ha : 0 < a) (hx : x ∈ Icc 0 1) : u a x ∈ Icc 0 1 := by
  have hs := s_pos ha hx
  exact ⟨div_nonneg (mul_nonneg ha.le (sq_nonneg x)) hs.le,
    (div_le_one hs).mpr (le_add_of_nonneg_left (h_nonneg hx))⟩

private theorem scaled {l : Filter ℝ} [l.IsCountablyGenerated] {r : ℝ}
    (ha : ∀ᶠ a in l, 0 < a) (hu : ∀ x ∈ Ioo (0 : ℝ) 1, Tendsto (fun a => u a x) l (𝓝 r)) :
    Tendsto (fun a => a * X a) l (𝓝 (r * (1 - r))) ∧
      Tendsto (fun a => a ^ 2 * Y a) l (𝓝 (r ^ 2)) := by
  have hs (φ : ℝ → ℝ) (hc : Continuous φ) (hh : ∀ x ∈ Icc 0 1, ‖φ x‖ ≤ 1) :
      Tendsto (fun a => ∫ x in (0 : ℝ)..1, φ (u a x)) l (𝓝 (φ r)) := by
    have he : (∫ _ in (0 : ℝ)..1, φ r) = φ r := by simp
    rw [← he]
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    · filter_upwards [ha] with a ha
      have hk : ContinuousOn (fun x => φ (u a x)) (Icc 0 1) := hc.comp_continuousOn (regular ha).2.2
      exact (intervalIntegrable_iff.mp (hk.intervalIntegrable_of_Icc zero_le_one)).1
    · filter_upwards [ha] with a ha
      filter_upwards with x hx
      rw [uIoc_of_le zero_le_one] at hx
      exact hh _ (bounded_u ha (Ioc_subset_Icc_self hx))
    · exact intervalIntegrable_const
    · filter_upwards [Measure.ae_ne volume (1 : ℝ)] with x hn hx
      rw [uIoc_of_le zero_le_one] at hx
      exact hc.continuousAt.tendsto.comp (hu _ ⟨hx.1, hx.2.lt_of_ne hn⟩)
  have h₁ := hs (fun y => y * (1 - y)) (by fun_prop) (by
    intro y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hy.1 (sub_nonneg.mpr hy.2))]
    nlinarith only [hy.2, sq_nonneg y])
  have h₂ := hs (fun y => y ^ 2) (by fun_prop) (by
    intro y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith only [hy.1, hy.2])
  constructor
  · apply h₁.congr'
    filter_upwards [ha] with a ha
    rw [X, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    have hk := (s_pos ha (by rwa [uIcc_of_le zero_le_one] at hx)).ne'
    dsimp only
    unfold f u
    field_simp
    unfold s
    ring
  · apply h₂.congr'
    filter_upwards [ha] with a ha
    rw [Y, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    unfold g u
    rw [div_pow]
    ring

theorem large : Tendsto (fun a => a * X a) atTop (𝓝 0) ∧
    Tendsto (fun a => a ^ 2 * Y a) atTop (𝓝 1) := by
  have h₁ (x : ℝ) (hx : x ∈ Ioo 0 1) : Tendsto (fun a => u a x) atTop (𝓝 1) := by
    have hz : 0 < x ^ 2 := pow_pos hx.1 2
    have hp : Tendsto (fun a : ℝ => a⁻¹ * h x + x ^ 2) atTop (𝓝 (x ^ 2)) := by
      simpa only [zero_mul, zero_add] using (tendsto_inv_atTop_zero.mul_const (h x)).add_const (x ^ 2)
    have ht : Tendsto (fun a : ℝ => x ^ 2 / (a⁻¹ * h x + x ^ 2)) atTop (𝓝 1) := by
      rw [← div_self hz.ne']
      exact (tendsto_const_nhds (x := x ^ 2)).div hp hz.ne'
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    have hi := h_nonneg (Ioo_subset_Icc_self hx)
    unfold u s
    field_simp
  simpa only [sub_self, mul_zero, one_pow] using scaled (eventually_gt_atTop (0 : ℝ)) h₁

theorem small : Tendsto (fun a => a * X a) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun a => a * Y a) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have h₁ (x : ℝ) (hx : x ∈ Ioo 0 1) : Tendsto (fun a => u a x) (𝓝[>] 0) (𝓝 0) := by
    have hh : 0 < h x := by unfold h; nlinarith only [hx.1, hx.2]
    have h₂ : ContinuousAt (fun a => u a x) 0 := by
      unfold u s
      fun_prop (disch := positivity)
    simpa only [u, zero_mul, zero_div] using h₂.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨hx, hy⟩ := scaled self_mem_nhdsWithin h₁
  norm_num at hx hy
  refine ⟨hx, ?_⟩
  have ht : Tendsto (fun a : ℝ => (1 - 3 * (a * X a) - a ^ 2 * Y a) / 2)
      (𝓝[>] 0) (𝓝 (1 / 2)) := by
    simpa only [mul_zero, sub_zero] using! (((hx.const_mul 3).const_sub 1).sub hy).div_const 2
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  change 0 < a at ha
  have he := identity ha
  field_simp [ne_of_gt ha] at he
  linarith only [he]

/-- The moment X + aY has a logarithmically divergent lower
bound as a tends to zero. -/
theorem lower_log (ha : 0 < a) :
    (Real.log (1 + a) - Real.log a) / 8 ≤ X a + a * Y a := by
  let F := fun x => x ^ 2 / s a x
  let G := fun x => 1 / (4 * (2 * (1 - x) + a))
  have hF : ContinuousOn F (Icc 0 1) := by
    have hk : Continuous (s a) := by unfold s h; fun_prop
    exact (continuousOn_id.pow 2).div hk.continuousOn (fun _ hx => (s_pos ha hx).ne')
  have ht : Icc (1 / 2 : ℝ) 1 ⊆ Icc 0 1 := Icc_subset_Icc_left (by norm_num)
  have hj (x : ℝ) (hx : x ∈ Icc (1 / 2) 1) : 0 < 2 * (1 - x) + a := by linarith only [hx.2, ha]
  have hG : ContinuousOn G (Icc (1 / 2) 1) := by
    unfold G
    have hd (x : ℝ) (hx : x ∈ Icc (1 / 2) 1) : 4 * (2 * (1 - x) + a) ≠ 0 :=
      (mul_pos (by norm_num) (hj x hx)).ne'
    fun_prop (disch := assumption)
  have hg : IntervalIntegrable G volume (1 / 2) 1 := hG.intervalIntegrable_of_Icc (by norm_num)
  have he : (∫ x in (1 / 2 : ℝ)..1, G x) = (Real.log (1 + a) - Real.log a) / 8 := by
    let p := fun x => Real.log (2 * (1 - x) + a) / (-8)
    have hd (x : ℝ) (hx : x ∈ uIcc (1 / 2) 1) : HasDerivAt p (G x) x := by
      rw [uIcc_of_le (show (1 / 2 : ℝ) ≤ 1 by norm_num)] at hx
      have h := hj x hx
      apply ((((((hasDerivAt_id' x).const_sub 1).const_mul 2).add_const a).log h.ne').div_const
        (-8)).congr_deriv
      unfold G
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hg]
    unfold p
    norm_num
    ring
  have hi : X a + a * Y a = ∫ x in (0 : ℝ)..1, F x := by
    have h₁ := (regular ha).1.intervalIntegrable_of_Icc (μ := volume) zero_le_one
    have h₂ := ((regular ha).2.1.intervalIntegrable_of_Icc (μ := volume) zero_le_one).const_mul a
    rw [X, Y, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add h₁ h₂]
    apply intervalIntegral.integral_congr
    intro x hx
    have hs := s_pos ha (by rwa [uIcc_of_le zero_le_one] at hx)
    unfold f g F
    field_simp
    unfold s
    ring
  rw [hi, ← he]
  have hne : 0 ≤ᵐ[volume.restrict (Ioc 0 1)] F := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact div_nonneg (sq_nonneg _) (s_pos ha (Ioc_subset_Icc_self hx)).le
  refine le_trans ?_ (intervalIntegral.integral_mono_interval (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) ≤ 1 by norm_num) le_rfl hne (hF.intervalIntegrable_of_Icc zero_le_one))
  apply intervalIntegral.integral_mono_on (by norm_num) hg ((hF.mono ht).intervalIntegrable_of_Icc (by norm_num))
  intro x hx
  have h₁ : 1 ≤ 4 * x ^ 2 := by nlinarith only [hx.1]
  have h₂ : s a x ≤ 2 * (1 - x) + a := by
    have h' := h_nonneg (ht hx)
    unfold s h at *
    linarith only [mul_nonneg ha.le h', sq_nonneg (1 - x)]
  have h₃ := hj x hx
  apply (div_le_div_iff₀ (by positivity) (s_pos ha (ht hx))).mpr
  linarith only [h₂, mul_le_mul_of_nonneg_right h₁ h₃.le]

theorem small_X : Tendsto X (𝓝[>] 0) atTop := by
  apply tendsto_atTop.mpr
  intro B
  have h := small.2.eventually (eventually_lt_nhds (show (1 / 2 : ℝ) < 1 by norm_num))
  filter_upwards [self_mem_nhdsWithin, h, (eventually_lt_nhds (Real.exp_pos (-8 * (B + 1)))).filter_mono
    nhdsWithin_le_nhds] with a ha hy hx
  change 0 < a at ha
  have hl := (Real.log_lt_iff_lt_exp ha).mpr hx
  have hn : 0 ≤ Real.log (1 + a) := Real.log_nonneg (by linarith only [ha])
  linarith only [lower_log ha, hl, hn, hy]

/-- A uniform admissibility margin. Fixed positive b eventually
satisfies the second inequality as a increases. -/
structure Margin (a σ b L : ℝ) : Prop where
  a_pos : 0 < a
  σ_pos : 0 < σ
  b_pos : 0 < b
  lower : σ ≤ L
  upper : L < 1
  bound : b ≤ L ∨ b ^ 2 ≤ L ^ 2 * a

variable {σ b L : ℝ}

def diff (a σ b x : ℝ) := b * h x - σ * a * x ^ 2

theorem Margin.envelope (w : Margin a σ b L) (hx : x ∈ Icc 0 1) :
    |x * diff a σ b x| ≤ L * s a x := by
  have hl : 0 < L := w.σ_pos.trans_le w.lower
  have hh := h_nonneg hx
  have ha := w.a_pos
  have hb := w.b_pos
  have hs := w.σ_pos
  have hx' := hx.1
  have hh' : h x ≤ 1 := by unfold h; linarith only [sq_nonneg x]
  have h₀ : 0 ≤ x * b * h x := by positivity
  have h₁ : 0 ≤ x * σ * a * x ^ 2 := by positivity
  have h₂ : x * σ ≤ L := (mul_le_of_le_one_left hs.le hx.2).trans w.lower
  have h₃ : x * b * h x ≤ L * s a x := by
    by_cases he : x * b ≤ L
    · unfold s
      linarith only [mul_le_mul_of_nonneg_right he hh, show 0 ≤ L * a * x ^ 2 by positivity]
    have he' := lt_of_not_ge he
    have hB := w.bound.resolve_left (not_le.mpr (he'.trans_le (mul_le_of_le_one_left hb.le hx.2)))
    have hk : x * b ≤ L * a * x ^ 2 := by
      apply le_of_mul_le_mul_left _ hl
      linarith only [mul_le_mul_of_nonneg_right hB (sq_nonneg x),
        mul_le_mul_of_nonneg_right he'.le (mul_nonneg hx' hb.le)]
    unfold s
    linarith only [hk, mul_nonneg hl.le hh, mul_le_of_le_one_right (mul_nonneg hx' hb.le) hh']
  rw [abs_le]
  unfold diff s at *
  constructor <;> linarith only [h₀, h₁, h₃, mul_nonneg hl.le hh,
    mul_le_mul_of_nonneg_right h₂ (mul_nonneg ha.le (sq_nonneg x))]

theorem P_eq (a σ b x : ℝ) :
    P a (σ * a) b x = s a x - x * diff a σ b x ∧
    P a (σ * a) b (-x) = s a x + x * diff a σ b x := by
  unfold P s diff h k
  constructor <;> ring

theorem Margin.admissible (w : Margin a σ b L) : Admissible a (σ * a) b := by
  have hs (x : ℝ) (hx : x ∈ Icc 0 1) : 0 < P a (σ * a) b x ∧ 0 < P a (σ * a) b (-x) := by
    have h₁ := (w.envelope hx).trans_lt (mul_lt_of_lt_one_left (s_pos w.a_pos hx) w.upper)
    rw [abs_lt] at h₁
    rw [(P_eq a σ b x).1, (P_eq a σ b x).2]
    constructor <;> linarith only [h₁.1, h₁.2]
  intro x hx
  rcases le_total 0 x with h₀ | h₀
  · exact (hs _ ⟨h₀, hx.2⟩).1
  · simpa only [neg_neg] using (hs (-x) ⟨neg_nonneg.mpr h₀, by linarith only [hx.1]⟩).2

theorem Margin.paired (w : Margin a σ b L) (hx : x ∈ Icc 0 1) :
    let y := j a (σ * a) b x + j a (σ * a) b (-x)
    2 * b * f a x - (2 * σ * a / (1 - L ^ 2)) * g a x ≤ y ∧
      y ≤ 2 * b / (1 - L ^ 2) * f a x - 2 * σ * a * g a x := by
  have hs := s_pos w.a_pos hx
  have hl := w.σ_pos.trans_le w.lower
  have hq : 0 < 1 - L ^ 2 := by nlinarith only [hl, w.upper]
  have hp := w.admissible x ⟨by linarith only [hx.1], hx.2⟩
  have hn := w.admissible (-x) ⟨by linarith only [hx.2], by linarith only [hx.1]⟩
  let Q := P a (σ * a) b x * P a (σ * a) b (-x)
  have hQ : 0 < Q := mul_pos hp hn
  have he : Q = s a x ^ 2 - (x * diff a σ b x) ^ 2 := by
    unfold Q
    rw [(P_eq a σ b x).1, (P_eq a σ b x).2]
    ring
  have hu : Q ≤ s a x ^ 2 := by rw [he]; exact sub_le_self _ (sq_nonneg _)
  have hd : (1 - L ^ 2) * s a x ^ 2 ≤ Q := by
    have hi := (sq_le_sq₀ (abs_nonneg _) (mul_pos hl hs).le).mpr (w.envelope hx)
    rw [sq_abs] at hi
    linarith only [he, hi]
  have hh (t : ℝ) (ht : 0 ≤ t) :
      t / s a x ^ 2 ≤ t / Q ∧ t / Q ≤ t / (1 - L ^ 2) / s a x ^ 2 := by
    rw [div_div]
    exact ⟨div_le_div_of_nonneg_left ht hQ hu, div_le_div_of_nonneg_left ht (by positivity) hd⟩
  have h₀ := h_nonneg hx
  have hb := w.b_pos
  have ha := w.a_pos
  have hσ := w.σ_pos
  have h₁ := hh (2 * b * x ^ 2 * h x) (by positivity)
  have h₂ := hh (2 * σ * a * x ^ 4) (by positivity)
  have hj : j a (σ * a) b x + j a (σ * a) b (-x) =
      2 * b * x ^ 2 * h x / Q - 2 * σ * a * x ^ 4 / Q := by
    unfold j Q
    field_simp
    unfold P k h
    ring
  dsimp only
  rw [hj]
  unfold f g
  simp only [div_eq_mul_inv] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2]

theorem Margin.bounds (w : Margin a σ b L) :
    2 * b * X a - (2 * σ * a / (1 - L ^ 2)) * Y a ≤ F a (σ * a) b ∧
      F a (σ * a) b ≤ 2 * b / (1 - L ^ 2) * X a - 2 * σ * a * Y a := by
  have hf := (regular w.a_pos).1.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hg := (regular w.a_pos).2.1.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hi : IntervalIntegrable (fun x => j a (σ * a) b x + j a (σ * a) b (-x)) volume 0 1 :=
    ((Root.regular w.admissible).1.add (Root.regular w.admissible).2).intervalIntegrable_of_Icc zero_le_one
  have hr (u v : ℝ) : u * X a - v * Y a = ∫ x in (0 : ℝ)..1, u * f a x - v * g a x := by
    rw [intervalIntegral.integral_sub (hf.const_mul u) (hg.const_mul v),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rfl
  rw [hr, hr]
  exact ⟨intervalIntegral.integral_mono_on zero_le_one ((hf.const_mul _).sub (hg.const_mul _)) hi
    (fun _ hx => (w.paired hx).1),
    intervalIntegral.integral_mono_on zero_le_one hi ((hf.const_mul _).sub (hg.const_mul _))
      (fun _ hx => (w.paired hx).2)⟩

variable (hs : 0 < σ) (hσ : |σ| < 1)

theorem Margin.lt_root (w : Margin a σ b L) (hf : F a (σ * a) b < 0) : b < branch σ a := by
  have hr := solves (branch_domain (abs_lt.mpr ⟨by linarith only [w.σ_pos],
    w.lower.trans_lt w.upper⟩) w.a_pos)
  exact (strictMono.lt_iff_lt w.admissible hr.admissible).mp (hr.zero.symm ▸ hf)

theorem Margin.root_lt (w : Margin a σ b L) (hf : 0 < F a (σ * a) b) : branch σ a < b := by
  have hr := solves (branch_domain (abs_lt.mpr ⟨by linarith only [w.σ_pos],
    w.lower.trans_lt w.upper⟩) w.a_pos)
  exact (strictMono.lt_iff_lt hr.admissible w.admissible).mp (hr.zero.symm ▸ hf)

include hs hσ in
theorem root_large : Tendsto (branch σ) atTop atTop := by
  apply tendsto_atTop.mpr
  intro B
  let b := |B| + 1
  have hb : 0 < b := by unfold b; positivity
  have hb' : B < b := by unfold b; linarith only [le_abs_self B]
  have ht : ∀ᶠ a : ℝ in atTop, 2 * b / (1 - σ ^ 2) * (a * X a) < 2 * σ * (a ^ 2 * Y a) := by
    apply (large.1.const_mul _).eventually_lt (large.2.const_mul _)
    simp only [mul_one, mul_zero]
    positivity
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (b ^ 2 / σ ^ 2), ht]
    with a ha hbig hlt
  have hw : Margin a σ b σ :=
    ⟨ha, hs, hb, le_rfl, (abs_lt.mp hσ).2, Or.inr (by
      have := (div_le_iff₀ (pow_pos hs 2)).mp hbig
      linarith only [this])⟩
  refine (hb'.trans (hw.lt_root ?_)).le
  have he := mul_le_mul_of_nonneg_left hw.bounds.2 ha.le
  apply neg_of_mul_neg_right _ ha.le
  linarith only [he, hlt]

include hs hσ in
theorem root_small : Tendsto (branch σ) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro B hB
    filter_upwards [self_mem_nhdsWithin] with a ha
    have hm := branch_domain hσ ha
    exact hB.trans ((solves hm).pos hm (mul_pos hs ha))
  · intro B hB
    obtain ⟨b, hb, hb'⟩ := exists_between (lt_min hB hs)
    have hm := (abs_lt.mp hσ).2
    have hd : 0 < 1 - σ ^ 2 := by nlinarith only [hm, hs]
    have ht := small.2.eventually (eventually_lt_nhds (show (1 / 2 : ℝ) < 1 by norm_num))
    filter_upwards [self_mem_nhdsWithin, ht,
      small_X.eventually (eventually_gt_atTop (σ / (1 - σ ^ 2) / b))] with a ha hY hX
    have hw : Margin a σ b σ := ⟨ha, hs, hb, le_rfl, hm, Or.inl (hb'.le.trans (min_le_right _ _))⟩
    refine (hw.root_lt ?_).trans (hb'.trans_le (min_le_left _ _))
    have hp := (div_lt_iff₀ hb).mp hX
    have hn := mul_lt_mul_of_pos_left hY (div_pos hs hd)
    have hh := hw.bounds.1
    simp only [div_eq_mul_inv] at hp hn hh
    linarith only [hp, hn, hh]

include hs hσ in
theorem ratio_small : Tendsto (ratio σ) (𝓝[>] 0) atTop := by
  apply tendsto_atTop.mpr
  intro B
  let b := |B| + 1
  have hb : 0 < b := by unfold b; positivity
  have hb' : B < b := by unfold b; linarith only [le_abs_self B]
  have ht : ∀ᶠ a in 𝓝[>] (0 : ℝ), 2 * b / (1 - σ ^ 2) * (a * X a) < 2 * σ * (a * Y a) := by
    apply (small.1.const_mul _).eventually_lt (small.2.const_mul _)
    rw [mul_zero]
    positivity
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (div_pos hs hb)).filter_mono
    nhdsWithin_le_nhds, ht] with a ha hsmall hlt
  change 0 < a at ha
  have hw : Margin a σ (b * a) σ :=
    ⟨ha, hs, mul_pos hb ha, le_rfl, (abs_lt.mp hσ).2, Or.inl (by
      have := (lt_div_iff₀ hb).mp hsmall
      linarith only [this])⟩
  refine (hb'.trans ((lt_div_iff₀ ha).mpr (hw.lt_root ?_))).le
  have hh := hw.bounds.2
  simp only [div_eq_mul_inv] at hh hlt
  linarith only [hh, hlt]

include hs hσ in
theorem ratio_large : Tendsto (ratio σ) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro B hB
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    have hm := branch_domain hσ ha
    exact hB.trans (div_pos ((solves hm).pos hm (mul_pos hs ha)) ha)
  · intro B hB
    obtain ⟨x, hx, hx'⟩ := exists_between (lt_min (by norm_num : (0 : ℝ) < 1 / 2) (div_pos hB (by norm_num : (0 : ℝ) < 8)))
    have hx₁ := hx'.trans_le (min_le_left _ _)
    have hx₂ := hx'.trans_le (min_le_right _ _)
    have hh : 1 / 2 < 1 - x ^ 2 := by nlinarith only [hx, hx₁]
    have hs' : σ * x < 1 := by nlinarith only [hs, (abs_lt.mp hσ).2, hx, hx₁]
    have hk : 0 < k x := mul_pos hx (by linarith only [hh])
    have he : 0 < B * k x - x ^ 2 - σ * x ^ 3 := by
      unfold k
      linarith only [mul_pos hB hx, mul_lt_mul_of_pos_right hh (mul_pos hB hx),
        mul_lt_mul_of_pos_right hx₂ hx, mul_lt_mul_of_pos_right hs' (pow_pos hx 2)]
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      eventually_gt_atTop ((1 - x ^ 2) / (B * k x - x ^ 2 - σ * x ^ 3))] with a ha ht
    have hp := (solves (branch_domain hσ ha)).admissible x
      ⟨by linarith only [hx], by linarith only [hx₁]⟩
    change 0 < P a (σ * a) (branch σ a) x at hp
    unfold P at hp
    apply (div_lt_iff₀ ha).mpr
    apply lt_of_mul_lt_mul_right _ hk.le
    linarith only [hp, (div_lt_iff₀ he).mp ht]

end Limits

/-- The strictly increasing ordinary parameter runs from zero to infinity. -/
theorem branch_surjective {σ b : ℝ} (hs : 0 < σ) (hσ : |σ| < 1) (hb : 0 < b) :
    ∃! a, 0 < a ∧ branch σ a = b := by
  obtain ⟨l, hl, hl'⟩ := ((show ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a from self_mem_nhdsWithin).and
    ((Limits.root_small hs hσ).eventually (eventually_lt_nhds hb))).exists
  obtain ⟨r, hr, hr'⟩ := ((eventually_gt_atTop l).and
    ((Limits.root_large hs hσ).eventually (eventually_gt_atTop b))).exists
  have hc : ContinuousOn (branch σ) (Icc l r) := fun a ha =>
    (branch_smooth hσ (hl.trans_le ha.1)).continuousAt.continuousWithinAt
  obtain ⟨a, ha, he⟩ := intermediate_value_Icc hr.le hc ⟨hl'.le, hr'.le⟩
  refine ⟨a, ⟨hl.trans_le ha.1, he⟩, ?_⟩
  intro t ht
  exact (branch_mono hσ hs).injOn ht.1 (hl.trans_le ha.1) (ht.2.trans he.symm)

private theorem ratio_hits_pos {σ b : ℝ} (hs : 0 < σ) (hσ : |σ| < 1) (hb : 0 < b) :
    ∃ a, 0 < a ∧ ratio σ a = b := by
  obtain ⟨l, hl, hl'⟩ := ((show ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a from self_mem_nhdsWithin).and
    ((Limits.ratio_small hs hσ).eventually (eventually_gt_atTop b))).exists
  obtain ⟨r, hr, hr'⟩ := ((eventually_gt_atTop l).and
    ((Limits.ratio_large hs hσ).eventually (eventually_lt_nhds hb))).exists
  have hc : ContinuousOn (ratio σ) (Icc l r) := fun a ha =>
    (ratio_smooth hσ (hl.trans_le ha.1)).continuousAt.continuousWithinAt
  obtain ⟨a, ha, he⟩ := intermediate_value_Icc' hr.le hc ⟨hr'.le, hl'.le⟩
  exact ⟨a, hl.trans_le ha.1, he⟩

theorem ratio_surjective {σ b : ℝ} (hσ : |σ| < 1) (hp : 0 < σ * b) :
    ∃! a, 0 < a ∧ ratio σ a = b := by
  have hσ' : σ ≠ 0 := by intro he; rw [he, zero_mul] at hp; exact lt_irrefl _ hp
  have h : ∃ a, 0 < a ∧ ratio σ a = b := by
    rcases mul_pos_iff.mp hp with ⟨hs, hb⟩ | ⟨hs, hb⟩
    · exact ratio_hits_pos hs hσ hb
    · obtain ⟨a, ha, he⟩ := ratio_hits_pos (neg_pos.mpr hs) (by rwa [abs_neg]) (neg_pos.mpr hb)
      rw [ratio_mirror hσ ha, neg_inj] at he
      exact ⟨a, ha, he⟩
  obtain ⟨a, ha, he⟩ := h
  exact ⟨a, ⟨ha, he⟩, fun t ht => ratio_injective hσ hσ' ht.1 ha (ht.2.trans he.symm)⟩

end FourCycles.Cubic.Closure.Root
