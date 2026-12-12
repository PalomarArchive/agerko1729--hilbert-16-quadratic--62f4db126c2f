module

public import FourCycles.Traversal
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

@[expose] public section

/-!
# Signed square-root coordinate at an ordinary turn

The ordinate has a nondegenerate maximum and signed velocity has a
simple zero. Parametrize both germs by a single analytic variable so
that reversal of its sign interchanges the two.
-/

open Set Filter
open scoped Topology ContDiff

namespace FourCycles.Response.Turn

noncomputable section

variable {f g : ℝ → ℝ}

private theorem neg_near : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
  simpa only [neg_zero] using (continuous_neg.continuousAt (x := (0:ℝ))).tendsto

theorem first_factor (hf : ContDiffAt ℝ ω f 0) (h₀ : f 0 = 0) :
    ∃ U : ℝ → ℝ, ContDiffAt ℝ ω U 0 ∧ U 0 = deriv f 0 ∧
      ∀ᶠ w in 𝓝 0, f w = w * U w := by
  obtain ⟨F, hc, he⟩ := hf.analyticAt.exists_eventuallyEq_sum_add_pow_mul 2
  refine ⟨fun w => deriv f 0 + w * F w, contDiffAt_const.add (contDiffAt_id.mul hc.contDiffAt),
    by simp, ?_⟩
  filter_upwards [he] with w hw
  norm_num [Finset.sum_range_succ, h₀] at hw
  rw [hw]
  ring

theorem odd_factor (hf : ContDiffAt ℝ ω f 0)
    (ho : ∀ᶠ w in 𝓝 0, f (-w) = -f w) :
    ∃ U : ℝ → ℝ, ContDiffAt ℝ ω U 0 ∧ ∀ᶠ w in 𝓝 0, f w = w * deriv f 0 + w^3 * U w := by
  obtain ⟨F, hc, he⟩ := hf.analyticAt.exists_eventuallyEq_sum_add_pow_mul 3
  have hcs : ContDiffAt ℝ ω (fun w => F (-w)) 0 := by
    exact (by simpa using hc.contDiffAt : ContDiffAt ℝ ω F (-0)).comp 0 contDiffAt_id.neg
  refine ⟨fun w => (F w + F (-w))/2, (hc.contDiffAt.add hcs).div_const 2, ?_⟩
  filter_upwards [he, neg_near.eventually he, ho] with w hw hw' ho'
  norm_num [Finset.sum_range_succ] at hw hw'
  linear_combination (hw - hw' + ho') / 2

/-- Analytic continuation of an equality proved on the outgoing wing. -/
theorem extend (hf : ContDiffAt ℝ ω f 0) (hg : ContDiffAt ℝ ω g 0)
    (he : f =ᶠ[𝓝[>] 0] g) : f =ᶠ[𝓝 0] g := by
  apply (hf.analyticAt.frequently_eq_iff_eventually_eq hg.analyticAt).mp
  exact he.frequently.filter_mono (nhdsWithin_mono _ (fun _ hx => ne_of_gt hx))

/-- The signed root is increasing in signed velocity, independently
of the orientation of physical time. -/
structure Root (Y V : ℝ → ℝ) (s : ℝ) where
  w : ℝ → ℝ
  t : ℝ → ℝ
  P : ℝ → ℝ
  w₀ : w s = 0
  t₀ : t 0 = s
  pos : 0 < P 0
  cont : ContinuousAt w s
  time : ContDiffAt ℝ ω t 0
  speed : ContDiffAt ℝ ω P 0
  root : ∀ᶠ r in 𝓝 s, Y r = Y s - w r ^ 2 ∧ V r = w r * P (w r) ∧ t (w r) = r

private theorem quadratic {Y : ℝ → ℝ} {s : ℝ} (hY : ContDiffAt ℝ ω Y s)
    (hy : deriv Y s = 0) (hyy : iteratedDeriv 2 Y s < 0) :
    ∃ F : ℝ → ℝ, ContDiffAt ℝ ω F 0 ∧ 0 < F 0 ∧
      ∀ᶠ x in 𝓝 0, Y (x+s) = Y s - x^2 * F x := by
  let y := fun r => Y (r+s)
  have hc : ContDiffAt ℝ ω y 0 := by
    exact (by simpa using hY : ContDiffAt ℝ ω Y (0+s)).comp 0 (contDiffAt_id.add contDiffAt_const)
  obtain ⟨F, hF, he⟩ := hc.analyticAt.exists_eventuallyEq_sum_add_pow_mul 3
  refine ⟨fun r => -(iteratedDeriv 2 Y s / 2 + r * F r),
    (contDiffAt_const.add (contDiffAt_id.mul hF.contDiffAt)).neg, by dsimp; linarith, ?_⟩
  filter_upwards [he] with r hr
  simp only [y, iteratedDeriv_comp_add_const, zero_add] at hr
  norm_num [Finset.sum_range_succ, hy] at hr
  rw [hr]
  ring

theorem root_exists {Y V : ℝ → ℝ} {s : ℝ} (hY : ContDiffAt ℝ ω Y s)
    (hV : ContDiffAt ℝ ω V s) (hy : deriv Y s = 0)
    (hyy : iteratedDeriv 2 Y s < 0) (hv : V s = 0) (hd : deriv V s ≠ 0) :
    Nonempty (Root Y V s) := by
  obtain ⟨F, hF, hF₀, he⟩ := quadratic hY hy hyy
  obtain ⟨ε, heps, hvpos⟩ : ∃ ε : ℝ, ε^2 = 1 ∧ 0 < deriv V s * ε := by
    rcases lt_or_gt_of_ne hd with hn | hp
    · exact ⟨-1, by norm_num, by simpa using hn⟩
    · exact ⟨1, by norm_num, by simpa using hp⟩
  let f := fun r => F (r-s)
  let w := fun r => (r-s) * (ε * Real.sqrt (f r))
  have hw : w s = 0 := by simp [w]
  have h₀ : 0 < f s := by simpa [f] using hF₀
  have hf : ContDiffAt ℝ ω f s := by
    have hs : ContDiffAt ℝ ω F (s-s) := by rwa [sub_self]
    exact hs.comp (f := fun r => r-s) s (contDiffAt_id.sub contDiffAt_const)
  have hcoef : ContDiffAt ℝ ω (fun r => ε * Real.sqrt (f r)) s :=
    contDiffAt_const.mul (hf.sqrt h₀.ne')
  have hc : ContDiffAt ℝ ω w s := (contDiffAt_id.sub contDiffAt_const).mul hcoef
  have hdw : deriv w s = ε * Real.sqrt (f s) := by
    have hi := ((hasDerivAt_id' s).sub_const s).mul (hcoef.differentiableAt (by simp)).hasDerivAt
    change HasDerivAt w _ s at hi
    simpa using hi.deriv
  have hp : 0 < deriv V s * deriv w s := by
    rw [hdw, ← mul_assoc]
    exact mul_pos hvpos (Real.sqrt_pos.mpr h₀)
  have hn := right_ne_zero_of_mul hp.ne'
  let H := hc.analyticAt.hasStrictDerivAt
  let t := H.localInverse w _ s hn
  have htc : ContDiffAt ℝ ω t 0 := by
    rw [← hw]
    exact (hc.analyticAt.analyticAt_localInverse hn).contDiffAt
  have ht : t 0 = s := by rw [← hw]; exact (H.eventually_left_inverse hn).self_of_nhds
  have hinv : ∀ᶠ r in 𝓝 s, t (w r) = r := H.eventually_left_inverse hn
  have hright : ∀ᶠ x in 𝓝 0, w (t x) = x := by rw [← hw]; exact H.eventually_right_inverse hn
  have hwt : ContDiffAt ℝ ω w (t 0) := by rwa [ht]
  have hi := HasDerivAt.of_local_left_inverse htc.continuousAt
    (hwt.differentiableAt (by simp)).hasDerivAt (by rwa [ht]) hright
  let v := V ∘ t
  have hvs : ContDiffAt ℝ ω V (t 0) := by rwa [ht]
  have hv' : ContDiffAt ℝ ω v 0 := hvs.comp 0 htc
  have hvd : 0 < deriv v 0 := by
    rw [show deriv v 0 = deriv V (t 0) * (deriv w (t 0))⁻¹ from
      ((hvs.differentiableAt (by simp)).hasDerivAt.comp 0 hi).deriv, ht]
    exact (div_pos_iff.mpr (mul_pos_iff.mp hp))
  obtain ⟨P,hP,hP₀,hP'⟩ := first_factor hv' (by simp [v, ht, hv])
  refine ⟨⟨w, t, P, hw, ht, hP₀.symm ▸ hvd, hc.continuousAt, htc, hP, ?_⟩⟩
  have hs : Tendsto (fun r => r-s) (𝓝 s) (𝓝 0) := by
    simpa only [sub_self] using (show ContinuousAt (fun r => r-s) s from
      continuousAt_id.sub continuousAt_const).tendsto
  have hwlim : Tendsto w (𝓝 s) (𝓝 0) := by rw [← hw]; exact hc.continuousAt
  filter_upwards [hs.eventually he, hwlim.eventually hP', hinv, hf.continuousAt.eventually_const_lt h₀]
    with r hr hv' hi' hp'
  refine ⟨?_, ?_, hi'⟩
  · rw [sub_add_cancel] at hr
    rw [hr]
    unfold w
    rw [mul_pow, mul_pow, heps, Real.sq_sqrt hp'.le, one_mul]
  · simpa only [v, Function.comp_apply, hi'] using hv'

/-- Identify either monotone branch of the reference arc, using its
velocity sign to distinguish the two roots. -/
theorem Root.branch {Y V t : ℝ → ℝ} {s h ε : ℝ} (z : Root Y V s)
    (hε : ε^2 = 1) (hh : 0 < h) (ht : ContinuousAt t h) (he : t h = s)
    (hy : ∀ x ∈ Icc 0 h, Y (t x) = x) (hv : ∀ x ∈ Ico 0 h, 0 < ε * V (t x)) :
    ∀ᶠ w in 𝓝[>] 0, t (h-w^2) = z.t (ε*w) ∧ V (t (h-w^2)) = ε*w*z.P (ε*w) := by
  have hs : Y s = h := by rw [← he]; exact hy h ⟨hh.le,le_rfl⟩
  have hl : Tendsto (fun w => h-w^2) (𝓝 0) (𝓝 h) := by
    simpa using (show ContinuousAt (fun w : ℝ => h-w^2) 0 by fun_prop).tendsto
  have hn : Tendsto (fun w => t (h-w^2)) (𝓝 0) (𝓝 s) := by
    rw [← he]; exact ht.tendsto.comp hl
  have hn' : Tendsto (fun w => z.w (t (h-w^2))) (𝓝 0) (𝓝 0) := by
    have hf := z.cont.tendsto.comp hn
    rwa [z.w₀] at hf
  filter_upwards [self_mem_nhdsWithin, (hl.eventually (eventually_gt_nhds hh)).filter_mono nhdsWithin_le_nhds,
    (hn.eventually z.root).filter_mono nhdsWithin_le_nhds,
    (hn'.eventually (z.speed.continuousAt.eventually_const_lt z.pos)).filter_mono nhdsWithin_le_nhds]
    with w hw hp heq hc
  change 0 < w at hw
  have hx : h-w^2 ∈ Ico 0 h := ⟨hp.le, sub_lt_self _ (sq_pos_of_pos hw)⟩
  let r := t (h-w^2)
  have hr : z.w r ^ 2 = w ^ 2 := by rw [hy _ (Ico_subset_Icc_self hx), hs] at heq; linarith [heq.1]
  have hr' : 0 < ε * z.w r := by
    apply pos_of_mul_pos_left _ hc.le
    rw [mul_assoc, ← heq.2.1]
    exact hv _ hx
  have hroot : z.w r = ε*w := by
    have hu : (ε*z.w r)^2 = w^2 := by rw [mul_pow, hε, one_mul, hr]
    have hu' : ε*z.w r = w := by nlinarith
    rw [← hu', ← mul_assoc, ← pow_two, hε, one_mul]
  rw [← hroot]
  exact ⟨heq.2.2.symm, heq.2.1⟩

end
end FourCycles.Response.Turn
