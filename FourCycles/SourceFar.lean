module

public import FourCycles.SourcePosition

@[expose] public section

/-! # Strict curvature signs after an opposite-side force sample (Lemma 10.7) -/

noncomputable section
open Set Filter
open scoped Topology
namespace FourCycles.Saddle.CommonSource
variable {p : Params} (s : CommonSource p)
include s

theorem sample_cap (hq : p.q < 0) {x u v : ℝ} (hx : 0 < x) (hxu : x ≤ u) (hu : u < p.A)
    (hv : p.A < v) (hh : height p u < height p v) (hw : W p u < W p v) : slope p x < p.γ := by
  have hp := hx.trans_le hxu
  have hz := hu.trans hv
  have hs := (s.sample_remove ⟨hp,hu⟩ hv hq hh hw).1
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (bulk p) (fun t => (S p t/t)*(p.β*r p t-p.k*p.θ)) hz
    (fun _ h => (bulk_deriv p (hp.trans_le h.1)).continuousAt.continuousWithinAt)
    (fun _ h => bulk_deriv p (hp.trans h.1))
  have h₁ := hp.trans ht.1
  have hlow : 0 < p.β*r p t-p.k*p.θ :=
    pos_of_mul_pos_right (he.symm ▸ div_pos (sub_pos.mpr hs) (sub_pos.mpr hz))
      (div_pos (S_pos p h₁) h₁).le
  have hm : StrictAntiOn (r p) (Ioi 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioi _) (fun _ h => (r_deriv p h).continuousAt.continuousWithinAt)
    rw [interior_Ioi]
    intro y hy
    rw [(r_deriv p hy).deriv]
    exact rd_neg p hy hq
  have hA := hxu.trans_lt hu
  have hg : 0 < G p x := by
    unfold G
    linarith only [hlow,mul_lt_mul_of_pos_left (hm hx h₁ (hxu.trans_lt ht.1)) s.hβ,
      mul_nonneg_of_nonpos_of_nonpos s.α (s.left_pole ⟨hx,hA⟩).1.le]
  rw [slope_eq p hx hA.ne]
  exact add_lt_of_neg_right _ (mul_neg_of_neg_of_pos (U_left p hx hA) hg)

theorem slope_sample (ha : p.α < 0) (hq : p.q < 0) {x y u v : ℝ}
    (hx : 0 < x) (hxu : x ≤ u) (hu : u < p.A) (hv : p.A < v) (hvy : v ≤ y)
    (hh : height p u < height p v) (hw : W p u < W p v)
    (hs : slope p y = slope p x) : 0 < C2 p x := by
  let a := p.γ-slope p x
  have ht : 0 < a := sub_pos.mpr (s.sample_cap hq hx hxu hu hv hh hw)
  have hu' := hx.trans_le hxu
  have huv := hu.trans hv
  have hA := hxu.trans_lt hu
  have hy := hv.trans_le hvy
  have hy' := s.h.reg.1.trans hy
  let N := quartic p a
  have he : slope p x-p.γ+a = 0 := by unfold a;ring
  have h₁ := s.fixed_negative ha hq hx hA.ne he
  have h₂ := s.fixed_negative (a := a) ha hq hy' hy.ne' (by rwa [hs])
  have h₃ := (s.sample_remove ⟨hu',hu⟩ hv hq hh hw).2 a ht
  obtain ⟨z,hz,hder⟩ := exists_hasDerivAt_eq_slope (plate p a) (fun t => S p t/t^2*N.ratio t) huv
    (fun _ h => (plate_deriv p s.h.reg a (hu'.trans_le h.1)).continuousAt.continuousWithinAt)
    (fun _ h => plate_deriv p s.h.reg a (hu'.trans h.1))
  have hz' := hu'.trans hz.1
  have hmid : 0 < N.eval z := by
    have hpos := pos_of_mul_pos_right (hder.symm ▸ div_pos (sub_pos.mpr h₃) (sub_pos.mpr huv))
      (div_pos (S_pos p hz') (sq_pos_of_pos hz')).le
    exact (div_pos_iff_of_pos_right (show 0 < z*(1+z)^2 by positivity)).mp hpos
  have h₀ : N.eval 0 < 0 := by
    have h : N.eval 0 = -p.A*a := by unfold N SourceQuartic.eval quartic;dsimp;ring
    rw [h]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos s.h.reg.1) ht
  have hneg : 0 < N.eval (-1) := by
    have h : N.eval (-1) = p.β := by unfold N SourceQuartic.eval quartic Params.k;dsimp;ring
    rw [h];exact s.hβ
  obtain ⟨b,hb,hd⟩ := N.increases hx (hxu.trans_lt hz.1) (hz.2.trans_le hvy) h₀ hneg h₁ hmid h₂
  obtain ⟨c,hc,hc'⟩ := s.limb_increases ha hq ⟨hx,hA⟩
  let f := fun t : ℝ => (t-p.A)*(1+t)/t
  have hf : DifferentiableAt ℝ f x := by unfold f;fun_prop (disch := positivity)
  have heq : (fun t => f t*(slope p t-p.γ+a)) =ᶠ[𝓝 x] N.ratio+limb p := by
    filter_upwards [eventually_gt_nhds hx,eventually_ne_nhds hA.ne] with t ht hn
    exact fixed_slope p a ht hn
  have hD := ((hd.add hc').congr_of_eventuallyEq heq).unique
    (hf.hasDerivAt.mul (((slope_d p hx hA.ne).sub_const p.γ).add_const a))
  change b+c = deriv f x*(slope p x-p.γ+a)+f x*(C2 p x*heightD p x) at hD
  rw [he,mul_zero,zero_add] at hD
  have hleft : f x < 0 := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hA) (by linarith)) hx
  exact pos_of_mul_pos_right (show 0 < (f x*heightD p x)*C2 p x by linarith only [hD,hb,hc])
    (mul_pos_of_neg_of_neg hleft (heightD_left p hx hA)).le

end FourCycles.Saddle.CommonSource
