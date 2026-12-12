module

public import FourCycles.AnalyticSquare
public import FourCycles.LeftAnalytic

@[expose] public section

/-!
# Analyticity and the common inverse square-root pole (§7.2)

The two forces are the restrictions of a single analytic
germ after multiplying by the signed square root of height.
-/

namespace FourCycles.Source
open Saddle Filter Set
open scoped Topology
noncomputable section
variable {p : Params}

theorem analytic_power (p : Params) {y : ℝ} (hy : 0 < y) : AnalyticAt ℝ (S p) y := by
  have ha : AnalyticAt ℝ (fun x => Real.exp (Real.log x*p.k)) y := by
    fun_prop (disch := positivity)
  apply ha.congr
  filter_upwards [eventually_gt_nhds hy] with x hx
  exact (Real.rpow_def_of_pos hx _).symm

theorem analytic_restoring (hp : p.saddleRange) {y : ℝ} (hy : 0 < y) : AnalyticAt ℝ p.R y := by
  have ht := mul_ne_zero hp.2.2.2 hy.ne'
  unfold Params.R Params.xNull
  fun_prop (disch := assumption)

theorem analytic_height (_hp : p.saddleRange) (hq : 0 < p.q) {y : ℝ} (hy : 0 < y) :
    AnalyticAt ℝ (height p) y := by
  have he := analytic_power p hy
  rw [height_eq p (by linarith only [hq])]
  unfold F K
  fun_prop (disch := positivity)

theorem analytic_force (hp : p.saddleRange) {y : ℝ} (hy : 0 < y) (ha : y ≠ p.A) :
    AnalyticAt ℝ (W p) y := by
  have he := analytic_power p hy
  have hr := analytic_restoring hp hy
  have hz : (y-p.A)*(1+y) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr ha) (by positivity)
  unfold W
  fun_prop (disch := assumption)

theorem force_rays (hp : p.saddleRange) (hq : 0 < p.q) (hk : 0 < p.k) :
    AnalyticOnNhd ℝ (leftForce p) (Ioi 0) ∧ AnalyticOnNhd ℝ (rightForce p) (Ioi 0) := by
  constructor
  · intro t ht
    obtain ⟨hy,ha,he,_⟩ := all_left hp hq hk ht
    have hm := (height_derivative p hp hy).deriv.trans_ne (heightD_left p hy ha).ne
    rw [←he,←analyticAt_comp_iff_of_deriv_ne_zero (analytic_height hp hq hy) hm]
    apply (analytic_force hp hy ha.ne).congr
    filter_upwards [eventually_gt_nhds hy,eventually_lt_nhds ha] with x hx hx'
    rw [Function.comp_apply,leftForce,Function.comp_apply,left_inv p hp hx hx'.le]
  intro t ht
  obtain ⟨ha,he,_⟩ := all_right hp hq hk ht
  have hy := hp.1.trans ha
  have hm := (height_derivative p hp hy).deriv.trans_ne (heightD_right p hy ha).ne'
  rw [←he,←analyticAt_comp_iff_of_deriv_ne_zero (analytic_height hp hq hy) hm]
  apply (analytic_force hp hy ha.ne').congr
  filter_upwards [eventually_gt_nhds ha] with x hx
  rw [Function.comp_apply,rightForce,Function.comp_apply,right_inv p hp hx.le]

theorem poles (hp : p.saddleRange) (hq : 0 < p.q) (ha : p.α < 0) :
    ∃ f : ℝ → ℝ, AnalyticAt ℝ f 0 ∧ f 0 < 0 ∧
      ∀ᶠ u in 𝓝[>] (0:ℝ), u*rightForce p (u^2)=f u ∧ u*leftForce p (u^2)= -f (-u) := by
  have hA := hp.1
  have hS := S_pos p hA
  let g := fun x => (1+x)*S p x/x^3
  have hg : DifferentiableAt ℝ g p.A := by
    have he := (S_deriv p hA).differentiableAt
    unfold g; fun_prop (disch := positivity)
  have hg' : 0 < g p.A := by unfold g; positivity
  have hd : ∀ᶠ x in 𝓝 p.A, HasDerivAt (height p) ((x-p.A)*g x) x := by
    filter_upwards [eventually_gt_nhds hA] with x hx
    convert! height_derivative p hp hx using 1
    unfold g heightD; ring
  obtain ⟨v,hv,hpos,_,hv'⟩ := SquareCoordinate.signed_root (analytic_height hp hq hA)
    (height_zero p) hg hg' hd
  let k := fun x => (x-p.A)*v x
  have hk : AnalyticAt ℝ k p.A := by unfold k; fun_prop
  have hk₀ : k p.A=0 := by simp [k]
  have hkd : deriv k p.A ≠ 0 := by
    have ht := ((hasDerivAt_id p.A).sub_const p.A).mul hv.differentiableAt.hasDerivAt
    change HasDerivAt k _ p.A at ht
    rw [ht.deriv]
    simpa only [id_eq,sub_self,one_mul,zero_mul,add_zero] using hpos.ne'
  let z := hk.hasStrictDerivAt.localInverse _ _ _ hkd
  have hz : AnalyticAt ℝ z 0 := hk₀ ▸ hk.analyticAt_localInverse hkd
  have hz₀ : z 0=p.A := by rw [←hk₀]; exact (hk.hasStrictDerivAt.eventually_left_inverse hkd).self_of_nhds
  have hzk : ∀ᶠ t in 𝓝 (0:ℝ), k (z t)=t := by
    rw [←hk₀]
    exact HasStrictDerivAt.eventually_right_inverse ..
  let w := fun x => -S p x*p.R x*v x/(1+x)
  have hw : AnalyticAt ℝ w p.A := by
    have hS := analytic_power p hA
    have hR := analytic_restoring hp hA
    unfold w; fun_prop (disch := positivity)
  let f := w ∘ z
  have hf : AnalyticAt ℝ f 0 := (hz₀.symm ▸ hw).comp hz
  have hf₀ : f 0 < 0 := by
    have hr : 0 < p.R p.A := by
      rw [Params.α,div_lt_iff₀ (show 0 < 1+p.A by positivity)] at ha
      linarith only [ha]
    unfold f w
    rw [Function.comp_apply,hz₀]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hS) hr)
      hpos) (by positivity)
  refine ⟨f,hf,hf₀,?_⟩
  have hu : Tendsto z (𝓝 0) (𝓝 p.A) := hz₀ ▸ hz.continuousAt.tendsto
  have he : ∀ᶠ t in 𝓝 (0:ℝ),
      (0<t → t*rightForce p (t^2)=f t) ∧ (t<0 → t*leftForce p (t^2)=f t) := by
    filter_upwards [hzk,hu.eventually hv',hu.eventually (eventually_gt_nhds hA),
      hu.eventually (hv.continuousAt.eventually_const_lt hpos)] with t hk ht hx hu
    change (z t-p.A)*v (z t)=t at hk
    rw [hk] at ht
    have hi (hne : z t ≠ p.A) : t*W p (z t)=f t := by
      calc
        _ = (z t-p.A)*v (z t)*W p (z t) := by rw [hk]
        _ = _ := by
          change _=w (z t)
          unfold W w
          have := sub_ne_zero.mpr hne
          field_simp
    constructor
    · intro hlt
      have hh := sub_pos.mp (pos_of_mul_pos_left (hk.symm ▸ hlt) hu.le)
      rw [rightForce,Function.comp_apply,←ht,right_inv p hp hh.le]
      exact hi hh.ne'
    intro hlt
    have hh := sub_neg.mp (neg_of_mul_neg_left (hk.symm ▸ hlt) hu.le)
    rw [leftForce,Function.comp_apply,←ht,left_inv p hp hx hh.le]
    exact hi hh.ne
  have hneg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by simpa using continuous_neg.tendsto (0:ℝ)
  filter_upwards [self_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds,
    (hneg.eventually he).filter_mono nhdsWithin_le_nhds] with t ht hh hv
  refine ⟨hh.1 ht,?_⟩
  have hu := hv.2 (neg_neg_of_pos ht)
  rw [neg_sq,neg_mul] at hu
  linarith only [hu]

end
end FourCycles.Source
