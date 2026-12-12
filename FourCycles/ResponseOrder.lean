module

public import FourCycles.ResponseBounds
public import FourCycles.PairMinimum
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section

/-!
# Ordered inputs for the normalized response (Lemma 3.5)

Only the first two limits at an ordinary turn enter the comparison.
The input and σ need not extend to the terminal section.
-/

namespace FourCycles.Response.Order

open Real Set Filter
open scoped Topology
noncomputable section

structure Curve (r : ℝ) where
  z : ℝ → ℝ
  σ : ℝ → ℝ
  input : ℝ → ℝ
  zmem : ∀ t ∈ Ioc 0 r, z t ∈ Ioo 0 1
  zcont : ContinuousOn z (Ioc 0 r)
  zd : ∀ t ∈ Ioo 0 r, HasDerivAt z ((1-(z t)^2)*(1/2-2*z t*σ t)) t
  σd : ∀ t ∈ Ioo 0 r, HasDerivAt σ (-(1+3*(z t)^2)*(σ t)^2+z t*σ t-input t/4) t
  zlim : Tendsto (fun t => z t/t) (𝓝[>] 0) (𝓝 (1/6))
  σlim : Tendsto (fun t => σ t-1/t) (𝓝[>] 0) (𝓝 0)

theorem extend {f : ℝ → ℝ} {b c : ℝ} (hc : ContinuousOn f (Ioc 0 b))
    (hf : Tendsto f (𝓝[>] 0) (𝓝 c)) : ContinuousOn (Function.update f 0 c) (Icc 0 b) := by
  have h : Icc 0 b \ {0} ⊆ Ioc 0 b :=
    fun _ hx => ⟨lt_of_le_of_ne' hx.1.1 hx.2,hx.1.2⟩
  exact continuousOn_update_iff.mpr
    ⟨hc.mono h,fun _ => hf.mono_left (nhdsWithin_mono _ fun _ hx => (h hx).1)⟩

theorem bounded {f : ℝ → ℝ} {b c : ℝ} (hc : ContinuousOn f (Ioc 0 b))
    (hf : Tendsto f (𝓝[>] 0) (𝓝 c)) : ∃ K : ℝ, ∀ t ∈ Ioc 0 b, |f t| ≤ K := by
  obtain ⟨K,hK⟩ := isCompact_Icc.bddAbove_image (extend hc hf).abs
  refine ⟨K,fun t ht => ?_⟩
  simpa only [Function.update_of_ne ht.1.ne'] using hK (mem_image_of_mem _ (Ioc_subset_Icc_self ht))

namespace Curve
variable {r b t : ℝ} (p : Curve r)

def a (t : ℝ) := -p.σ t-j (p.z t)
def x (t : ℝ) := X (p.z t)

@[simp] theorem V_eq : V (p.z t) (p.a t) = p.σ t := by unfold V a; ring

theorem zda (ht : t ∈ Ioo 0 r) : HasDerivAt p.z (F (p.z t) (p.a t)) t := by
  rw [F,p.V_eq]; exact p.zd t ht

theorem xd (ht : t ∈ Ioo 0 r) : HasDerivAt p.x (H (p.z t)+p.a t) t := by
  have hz := p.zmem t (Ioo_subset_Ioc_self ht)
  rw [← Xz_mul hz (p.a t)]
  exact (Xd hz).comp t (p.zda ht)

theorem ad (ht : t ∈ Ioo 0 r) :
    HasDerivAt p.a (M (p.z t) (p.a t)+p.input t/4) t := by
  have hz := p.zmem t (Ioo_subset_Ioc_self ht)
  convert! (p.σd t ht).neg.sub ((jd hz.1).comp t (p.zda ht)) using 1
  rw [M,p.V_eq]; ring

theorem z_zero : Tendsto p.z (𝓝[>] 0) (𝓝 0) := by
  have hi : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h := p.zlim.mul hi
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact div_mul_cancel₀ _ (ne_of_gt ht)

theorem zσ_lim : Tendsto (fun t => p.z t*p.σ t) (𝓝[>] 0) (𝓝 (1/6)) := by
  have h := (p.z_zero.mul p.σlim).add p.zlim
  rw [zero_mul,zero_add] at h
  apply h.congr'
  exact .of_forall (by intro t; ring)

theorem bounds (hb : b < r) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ t ∈ Ioc 0 b, -K ≤ p.σ t ∧ |p.z t*p.σ t| ≤ K := by
  have hsub : Ioc 0 b ⊆ Ioo 0 r := fun t ht => ⟨ht.1,ht.2.trans_lt hb⟩
  have hs : ContinuousOn p.σ (Ioc 0 b) :=
    fun t ht => (p.σd t (hsub ht)).continuousAt.continuousWithinAt
  obtain ⟨L,hL⟩ := bounded (hs.sub (continuousOn_const.div continuousOn_id
    (fun _ ht => ht.1.ne'))) p.σlim
  obtain ⟨N,hN⟩ := bounded ((p.zcont.mono (hsub.trans Ioo_subset_Ioc_self)).mul hs) p.zσ_lim
  refine ⟨max 1 (max L N),le_max_left _ _,fun t ht => ⟨?_,?_⟩⟩
  · have hh := (abs_le.mp ((hL t ht).trans ((le_max_left L N).trans (le_max_right 1 _)))).1
    change -max 1 (max L N) ≤ p.σ t-1/t at hh
    linarith [one_div_pos.mpr ht.1]
  exact (hN t ht).trans ((le_max_right L N).trans (le_max_right 1 _))

theorem x_lim (hr : 0 < r) :
    Tendsto (fun t => p.x t-log t/2) (𝓝[>] 0) (𝓝 (log (1/6)/2)) := by
  have h := ((p.zlim.log (by norm_num)).div_const 2).sub
    ((((tendsto_const_nhds (x := (1:ℝ))).sub (p.z_zero.pow 2)).log (by norm_num)).div_const 4)
  simp only [zero_pow (by decide : 2 ≠ 0),sub_zero,log_one,zero_div] at h
  apply h.congr'
  filter_upwards [Ioo_mem_nhdsGT hr] with t ht
  unfold x X
  rw [log_div (p.zmem t (Ioo_subset_Ioc_self ht)).1.ne' ht.1.ne']
  ring

theorem a_lim : Tendsto (fun t => p.a t+1/t) (𝓝[>] 0) (𝓝 0) := by
  have hj : Continuous j := (continuous_id.div_const 4).sub (continuous_mul_log.div_const 6)
  have h := p.σlim.neg.sub ((hj.tendsto _).comp p.z_zero)
  rw [show j 0 = 0 by simp [j],neg_zero,sub_zero] at h
  apply h.congr'
  exact .of_forall (by intro t; dsimp [a]; ring)

end Curve
end
end FourCycles.Response.Order
