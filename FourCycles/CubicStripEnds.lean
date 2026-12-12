module

public import FourCycles.CubicStrip
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-!
# Large first variations and the two inverse graphs

The pole approaches zero asymmetry with z²/a tending to infinity.
A logarithmic bound on the compact moment X yields this estimate.
-/

noncomputable section

namespace FourCycles.Cubic

open Set Filter MeasureTheory
open scoped Topology

namespace Closure.Root.Limits

variable {a : ℝ}

theorem log_bound (ha : 0 < a) : 0 ≤ X a ∧ X a ≤ Real.log (1 + a) - Real.log a := by
  have hf := (regular ha).1.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  let g := fun x => 1 / (1 - x + a)
  have hg (x : ℝ) (hx : x ∈ Icc 0 1) : 0 < 1 - x + a := by linarith only [hx.2, ha]
  have hh : IntervalIntegrable g volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    exact continuousOn_const.div ((continuousOn_const.sub continuousOn_id).add continuousOn_const)
      (fun x hx => (hg x hx).ne')
  have hi : (∫ x in (0 : ℝ)..1, g x) = Real.log (1 + a) - Real.log a := by
    let v := fun x => -Real.log (1 - x + a)
    have hd (x : ℝ) (hx : x ∈ uIcc 0 1) : HasDerivAt v (g x) x := by
      rw [uIcc_of_le zero_le_one] at hx
      apply (((((hasDerivAt_id' x).const_sub 1).add_const a).log (hg x hx).ne').neg).congr_deriv
      unfold g
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hh]
    simp only [v, sub_self, zero_add, sub_zero]
    ring
  unfold X
  constructor
  · exact intervalIntegral.integral_nonneg zero_le_one (fun _ hx =>
      div_nonneg (mul_nonneg (sq_nonneg _) (h_nonneg hx)) (sq_nonneg _))
  rw [← hi]
  apply intervalIntegral.integral_mono_on zero_le_one hf hh
  intro x hx
  have hp := s_pos ha hx
  have h₁ : h x ≤ s a x := le_add_of_nonneg_right (mul_nonneg ha.le (sq_nonneg _))
  have h₂ : x ^ 2 * (1 - x + a) ≤ s a x := by
    have h' : 0 ≤ 1 + x - x ^ 2 := by nlinarith only [hx.1, hx.2]
    unfold s h
    linarith only [mul_nonneg h' (sub_nonneg.mpr hx.2)]
  apply (div_le_div_iff₀ (pow_pos hp 2) (hg x hx)).mpr
  linarith only [mul_le_mul_of_nonneg_left h₂ (h_nonneg hx), mul_le_mul_of_nonneg_left h₁ hp.le]

theorem sqrt_X : Tendsto (fun a => Real.sqrt a * X a) (𝓝[>] 0) (𝓝 0) := by
  have hk : Tendsto (fun a : ℝ => Real.log a * Real.sqrt a) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow] using
      (tendsto_log_mul_rpow_nhdsGT_zero (show (0 : ℝ) < 1 / 2 by norm_num))
  have h₀ : Tendsto (fun a : ℝ => Real.log (1 + a) * Real.sqrt a) (𝓝[>] 0) (𝓝 0) := by
    have h : ContinuousAt (fun a : ℝ => Real.log (1 + a) * Real.sqrt a) 0 := by fun_prop (disch := norm_num)
    simpa only [Real.sqrt_zero, mul_zero] using (h.continuousWithinAt (s := Ioi 0)).tendsto
  have h₁ := h₀.sub hk
  rw [sub_zero] at h₁
  apply squeeze_zero' _ _ h₁
  · filter_upwards [self_mem_nhdsWithin] with a ha
    exact mul_nonneg (Real.sqrt_nonneg _) (log_bound ha).1
  · filter_upwards [self_mem_nhdsWithin] with a ha
    linarith only [mul_le_mul_of_nonneg_right (log_bound ha).2 (Real.sqrt_nonneg a)]

end Closure.Root.Limits

namespace Strip

open Closure
open Motion (E M)
open Chart (Edge)

variable {t z T : ℝ}

/-- A uniform lower bound at closure in a common positivity margin. -/
theorem margin_bound {s a c L : ℝ} (w : Root.Limits.Margin a s c L)
    (h : Root.branch s a = c) :
    (1 - L ^ 2) * s * (a * Root.Limits.Y a) ≤ c * Root.Limits.X a := by
  have hL := w.σ_pos.trans_le w.lower
  have hd : 0 < 1 - L ^ 2 := by nlinarith only [hL, w.upper]
  have hs : |s| < 1 := by rw [abs_of_pos w.σ_pos]; exact w.lower.trans_lt w.upper
  have he : Root.F a (s * a) c = 0 := by
    rw [← h]
    exact (Root.solves (Root.branch_domain hs w.a_pos)).zero
  have hi := w.bounds.2
  rw [he] at hi
  field_simp at hi
  linarith only [hi]

theorem asymmetry_growth (ht : 0 < t) (r : ℝ) :
    ∀ᶠ p in 𝓝[ordinarySet] (t, (0 : ℝ)), r * Real.sqrt (b p.1 p.2) < p.2 := by
  let l := 𝓝[ordinarySet] (t, (0 : ℝ))
  have hs := (signs ht (z := 0) le_rfl zero_lt_one).1.mpr (endpoints ht).1
  obtain ⟨L, hl, hl'⟩ := exists_between (abs_lt.mp (σ_bound (t := t) (z := 0) le_rfl zero_lt_one)).2
  have hL := hs.trans hl
  have hd : 0 < 1 - L ^ 2 := by nlinarith only [hL, hl']
  have ha := pole_zero ht
  have hσ : Tendsto (fun p : ℝ × ℝ => σ p.1 p.2) l (𝓝 (σ t 0)) :=
    (σ_cont le_rfl zero_lt_one).continuousWithinAt
  have hX := ((Root.Limits.sqrt_X.comp ha).const_mul (3 * r))
  have hY := (hσ.const_mul (1 - L ^ 2)).mul (Root.Limits.small.2.comp ha)
  have hi := hX.eventually_lt hY (by rw [mul_zero]; positivity)
  have hj : ∀ᶠ p in l, 3 * p.2 < L :=
    ((continuousAt_const.mul continuousAt_snd).continuousWithinAt).eventually
      (eventually_lt_nhds (show 3 * (0 : ℝ) < L by linarith only [hL]))
  filter_upwards [self_mem_nhdsWithin, hi, hj, hσ.eventually (eventually_lt_nhds hl)]
    with p hp hi hj hσ
  obtain ⟨ha, he, _⟩ := pole_param hp.1 hp.2
  have hz := hp.2.1
  have hs := (signs hp.1 hz.le (hp.2.2.trans (zStar_lt_one _))).1.mpr hp.2.2
  have w : Root.Limits.Margin (b p.1 p.2) (σ p.1 p.2) (3 * p.2) L :=
    ⟨ha, hs, by positivity, hσ.le, hl', Or.inl hj.le⟩
  have hh := margin_bound w he
  dsimp only [Function.comp_apply] at hi
  by_contra! hn
  linarith only [hi, hh, mul_le_mul_of_nonneg_right hn (Root.Limits.log_bound ha).1]

theorem pole_lower (ht : 0 < t) (hz : z ∈ Ioo 0 (zStar t)) :
    48 * H t z * z ^ 2 / b t z ≤ Tb t z := by
  obtain ⟨ha, he, hf⟩ := pole_param ht hz
  have hp := hz.1
  have hu := hz.2.trans (zStar_lt_one t)
  have hs := (signs ht hp.le hu).1.mpr hz.2
  have hH := H_pos (t := t) hp.le hu
  have hZ : 0 < 1 - z ^ 2 := by nlinarith only [hp, hu]
  have hv : (1 - z ^ 2) ^ 2 ≤ 1 := by nlinarith only [sq_nonneg z, hZ]
  have hi := (le_div_iff₀ (pow_pos hZ 2)).mpr (mul_le_of_le_one_right
    (show 0 ≤ 48 * H t z * z ^ 2 / b t z by positivity) hv)
  have heq : Tb t z = 24 * z * H t z * (σ t z + z) / (1 - z ^ 2) ^ 3 +
      (48 * H t z * z ^ 2 / b t z) / (1 - z ^ 2) ^ 2 := by
    rw [hf]
    change datum t z (Root.branch (σ t z) (b t z) / b t z) = _
    rw [he, datum]
    field_simp
    ring
  rw [heq]
  exact hi.trans (le_add_of_nonneg_left (by positivity))

theorem Tb_zero (ht : 0 < t) :
    Tendsto (fun p => Tb p.1 p.2) (𝓝[ordinarySet] (t, 0)) atTop := by
  have hH := H_pos (t := t) (z := 0) le_rfl zero_lt_one
  let A := 24 * H t 0
  have ha : 0 < A := by unfold A; positivity
  have hh : ∀ᶠ p in 𝓝[ordinarySet] (t, (0 : ℝ)), A < 48 * H p.1 p.2 := by
    have h := (H_cont.continuousAt (x := (t, 0))).const_mul 48
    exact (h.eventually_const_lt (by unfold A; linarith only [hH])).filter_mono nhdsWithin_le_nhds
  apply tendsto_atTop.mpr
  intro B
  let r := Real.sqrt ((|B| + 1) / A)
  have hr : 0 < r := by unfold r; positivity
  have he : B < A * r ^ 2 := by
    unfold r
    rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ ha.ne']
    linarith only [le_abs_self B]
  filter_upwards [self_mem_nhdsWithin, hh, asymmetry_growth ht r] with p hp hH hg
  have hb := (pole_param hp.1 hp.2).1
  have hz := hp.2.1
  have hj := (sq_lt_sq₀ (by positivity) hz.le).mpr hg
  rw [mul_pow, Real.sq_sqrt hb.le] at hj
  apply le_trans _ (pole_lower hp.1 hp.2)
  apply (le_div_iff₀ hb).mpr
  linarith only [mul_lt_mul_of_pos_right he hb, mul_lt_mul_of_pos_left hj ha,
    mul_lt_mul_of_pos_right hH (pow_pos hz 2)]

theorem Ta_zero (ht : 0 < t) :
    Tendsto (fun p => Ta p.1 p.2) (𝓝[ordinarySet] (t, 0)) atTop := by
  apply tendsto_atTop.mpr
  intro B
  filter_upwards [self_mem_nhdsWithin, (Tb_zero ht).eventually (eventually_ge_atTop B)] with p hp hB
  exact hB.trans (ordinary_hits hp.1 hp.2).2.2.le

theorem edge_hit (e : Edge) (ht : 0 < t) (hz : z ∈ Ioo 0 (zStar t)) :
    e.Hit (E t) (M t) z (e.graph (t, z)) := by
  cases e with
  | affine => exact (ordinary_hits ht hz).1
  | pole => exact (ordinary_hits ht hz).2.1

theorem anti (e : Edge) (ht : 0 < t) :
    StrictAntiOn (fun z => e.graph (t, z)) (Ioo 0 (zStar t)) :=
  graph_anti (fun _ hz => edge_hit e ht hz)

theorem edge_limits (e : Edge) (ht : 0 < t) :
    Tendsto (fun x => e.graph (t, x)) (𝓝[>] 0) atTop ∧
    Tendsto (fun x => e.graph (t, x)) (𝓝[<] (zStar t)) (𝓝 (TStar t)) := by
  have hp := (endpoints ht).1
  have hz : Tendsto (fun x => (t, x)) (𝓝[>] 0) (𝓝[ordinarySet] (t, 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(continuousAt_const.prodMk continuousAt_id).continuousWithinAt, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hp] with x hx
    exact ⟨ht, hx⟩
  have hs : Tendsto (fun x => (t, x)) (𝓝[<] (zStar t)) (𝓝[ordinarySet] (t, zStar t)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(continuousAt_const.prodMk continuousAt_id).continuousWithinAt, ?_⟩
    filter_upwards [Ioo_mem_nhdsLT hp] with x hx
    exact ⟨ht, hx⟩
  cases e with
  | affine =>
    exact ⟨(Ta_zero ht).comp hz,
      (Ta_star ht).comp (hs.mono_right (nhdsWithin_mono _ (subset_union_left)))⟩
  | pole => exact ⟨(Tb_zero ht).comp hz, (Tb_star ht).comp hs⟩

theorem above (e : Edge) (ht : 0 < t) (hz : z ∈ Ioo 0 (zStar t)) :
    TStar t < e.graph (t, z) := by
  obtain ⟨u, hu, hv⟩ := exists_between hz.2
  have hm : u ∈ Ioo 0 (zStar t) := ⟨hz.1.trans hu, hv⟩
  refine lt_of_le_of_lt ?_ (anti e ht hz hm hu)
  apply le_of_tendsto (edge_limits e ht).2
  filter_upwards [Ioo_mem_nhdsLT hv] with y hy
  exact (anti e ht hm ⟨hm.1.trans hy.1, hy.2⟩ hy.1).le

theorem reflected_below (ht : 0 < t) (hz : z ∈ Ioo (zStar t) (zZero t)) :
    Ta t z < TStar t := by
  obtain ⟨u, hu, hv⟩ := exists_between hz.1
  have hm : u ∈ Ioo (zStar t) (zZero t) := ⟨hu, hv.trans hz.2⟩
  have hs : Tendsto (fun x => (t, x)) (𝓝[>] (zStar t)) (𝓝[both] (t, zStar t)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(continuousAt_const.prodMk continuousAt_id).continuousWithinAt, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (endpoints ht).2.1] with x hx
    exact Or.inr ⟨ht, hx⟩
  refine lt_of_lt_of_le (reflected_graph ht hm hz hv) ?_
  apply ge_of_tendsto ((Ta_star ht).comp hs)
  filter_upwards [Ioo_mem_nhdsGT hu] with y hy
  exact (reflected_graph ht ⟨hy.1, hy.2.trans hm.2⟩ hm hy.2).le

/-- Both inverse graphs exist at every first variation above T*. -/
theorem inverse_exists (e : Edge) (ht : 0 < t) (hT : TStar t < T) :
    ∃! z, z ∈ Ioo 0 (zStar t) ∧ e.graph (t, z) = T := by
  have hz := (endpoints ht).1
  obtain ⟨hu, hv⟩ := edge_limits e ht
  obtain ⟨l, hl, h₁⟩ := ((show ∀ᶠ y in 𝓝[>] (0 : ℝ), y ∈ Ioo 0 (zStar t) from
    Ioo_mem_nhdsGT hz).and (hu.eventually (eventually_gt_atTop T))).exists
  obtain ⟨r, hr, h₂⟩ := ((show ∀ᶠ y in 𝓝[<] (zStar t), y ∈ Ioo l (zStar t) from
    Ioo_mem_nhdsLT hl.2).and (hv.eventually (eventually_lt_nhds hT))).exists
  have hs : Icc l r ⊆ Ioo 0 (zStar t) := fun _ hx => ⟨hl.1.trans_le hx.1, hx.2.trans_lt hr.2⟩
  have hc : ContinuousOn (fun y => e.graph (t, y)) (Icc l r) := by
    intro x hx
    exact ((edge_hit e ht (hs hx)).local_graph.1.continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  obtain ⟨z, hz, he⟩ := intermediate_value_Icc' hr.1.le hc ⟨h₂.le, h₁.le⟩
  exact ⟨z, ⟨hs hz, he⟩, fun u hu => (anti e ht).injOn hu.1 (hs hz) (hu.2.trans he.symm)⟩

def invGraph (e : Edge) (u : ℝ × ℝ) :=
  if h : 0 < u.1 ∧ TStar u.1 < u.2 then (inverse_exists e h.1 h.2).choose else zStar u.1

def za (t T : ℝ) := invGraph .affine (t, T)
def zb (t T : ℝ) := invGraph .pole (t, T)

theorem inv_spec (e : Edge) (ht : 0 < t) (hT : TStar t < T) :
    invGraph e (t, T) ∈ Ioo 0 (zStar t) ∧ e.graph (t, invGraph e (t, T)) = T := by
  rw [invGraph, dif_pos (show 0 < t ∧ TStar t < T from ⟨ht, hT⟩)]
  exact (inverse_exists e ht hT).choose_spec.1

theorem inv_order (ht : 0 < t) (hT : TStar t < T) : zb t T < za t T := by
  obtain ⟨ha, ha'⟩ := inv_spec .affine ht hT
  obtain ⟨hb, hb'⟩ := inv_spec .pole ht hT
  apply ((anti .affine ht).lt_iff_gt ha hb).mp
  change Edge.affine.graph (t, _) < _
  rw [ha']
  nth_rw 1 [← hb']
  exact (ordinary_hits ht hb).2.2

theorem ordinary_inverse (ht : 0 < t) (hT : TStar t < T) :
    (z ∈ Ioo 0 (zStar t) ∧ T ∈ Icc (Tb t z) (Ta t z)) ↔ z ∈ Icc (zb t T) (za t T) := by
  obtain ⟨ha, ha'⟩ := inv_spec .affine ht hT
  obtain ⟨hb, hb'⟩ := inv_spec .pole ht hT
  change Ta t (za t T) = T at ha'
  change Tb t (zb t T) = T at hb'
  have he (hz : z ∈ Ioo 0 (zStar t)) :
      T ∈ Icc (Tb t z) (Ta t z) ↔ z ∈ Icc (zb t T) (za t T) := by
    have h₁ := (ordinary_graphs ht).2.le_iff_ge hz hb
    have h₂ := (ordinary_graphs ht).1.le_iff_ge ha hz
    change Tb t z ≤ Tb t (zb t T) ↔ zb t T ≤ z at h₁
    change Ta t (za t T) ≤ Ta t z ↔ z ≤ za t T at h₂
    rw [ha'] at h₂
    rw [hb'] at h₁
    exact and_congr h₁ h₂
  constructor
  · exact fun h => (he h.1).mp h.2
  · intro h
    have hz : z ∈ Ioo 0 (zStar t) := ⟨hb.1.trans_le h.1, h.2.trans_lt ha.2⟩
    exact ⟨hz, (he hz).mpr h⟩

theorem star_cont : Continuous zStar := by
  have he : zStar = fun t => (Real.exp (t / 3) - 1) / (Real.exp (t / 3) + 1) :=
    funext zStar_exp
  rw [he]
  fun_prop (disch := intro; positivity)

theorem TStar_cont (ht : 0 < t) : ContinuousAt TStar t := by
  have h := (endpoints ht).1
  have hs := star_cont
  unfold TStar
  fun_prop (disch := positivity)

open scoped ContDiff

/-- Both inverse graphs are smooth jointly in duration and first
response above T*. -/
theorem inv_smooth (e : Edge) (ht : 0 < t) (hT : TStar t < T) :
    ContDiffAt ℝ ∞ (invGraph e) (t, T) := by
  let z := invGraph e (t, T)
  obtain ⟨hz, he⟩ := inv_spec e ht hT
  have hhit := edge_hit e ht hz
  let p := ((t, T), z)
  let F := fun u : (ℝ × ℝ) × ℝ => e.graph (u.1.1, u.2) - u.1.2
  have hf : ContDiffAt ℝ ∞ F p := by
    have hh : ContDiffAt ℝ ∞ e.graph (t, z) := hhit.local_graph.1
    have hp : ContDiffAt ℝ ∞ (fun x : (ℝ × ℝ) × ℝ => (x.1.1, x.2)) p := by fun_prop
    exact (hh.comp p hp).sub contDiffAt_fst.snd
  have hd : deriv (fun x => F ((t, T), x)) z ≠ 0 := by
    change deriv (fun x => e.graph (t, x) - T) z ≠ 0
    rw [deriv_sub_const]
    exact hhit.deriv_neg.ne
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hi := Root.second_inv (hf.differentiableAt hn) hd
  let g := hf.implicitFunction hn hi
  have hg : ContDiffAt ℝ ∞ g (t, T) := hf.contDiffAt_implicitFunction hn hi
  have h₀ : g (t, T) = z := hf.implicitFunction_apply_self hn hi
  have hpos : 0 < g (t, T) := h₀.symm ▸ hz.1
  have hlt : g (t, T) < zStar t := h₀.symm ▸ hz.2
  have hh₀ : F p = 0 := sub_eq_zero.mpr he
  have hiT : ContinuousAt (fun x : ℝ × ℝ => TStar x.1) (t, T) :=
    (TStar_cont ht).comp_of_eq continuousAt_fst rfl
  apply hg.congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually_const_lt ht,
    hiT.eventually_lt continuousAt_snd hT,
    hg.continuousAt.eventually_const_lt hpos,
    hg.continuousAt.eventually_lt (star_cont.continuousAt.comp continuousAt_fst) hlt,
    hf.eventually_apply_implicitFunction hn hi] with x hx hV hl hr hEq
  have h₁ := inv_spec e hx hV
  have h₂ : e.graph (x.1, g x) = x.2 := sub_eq_zero.mp (hEq.trans hh₀)
  exact (anti e hx).injOn h₁.1 ⟨hl, hr⟩ (h₁.2.trans h₂.symm)

end Strip
end FourCycles.Cubic
