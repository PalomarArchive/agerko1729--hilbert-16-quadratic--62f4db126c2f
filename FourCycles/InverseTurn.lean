module

public import FourCycles.SwingVariation
public import FourCycles.SwingInverse

@[expose] public section

/-!
# Varying a swing with given landing energy (§6.3)

The terminal leg determines the inverse turning-height variation.
The launch variation uses the difference of the two leg integrals.
-/
namespace FourCycles.Shooting
open Set Filter
open scoped Topology ContDiff
noncomputable section
variable {a : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {c E B h : ℝ}

theorem ForceVariation.return_integral (u : ForceVariation a f c E h) :
    u.W (E,u.d.v.out u.d.v.h)-u.W (E,u.d.v.ret 0) = -(∫ x in 0..u.d.v.h, φ f c x/u.d.v.R x) := by
  let v := u.d.v
  have hd : ContinuousOn (fun x => -(φ f c x/v.R x)) (Icc 0 v.h) :=
    ((show ContinuousOn (φ f c) (Icc 0 v.h) from fun _ hx =>
      (u.motion.cf _ hx).continuousWithinAt).div v.continuous_R (fun _ hx => (v.labels hx).2.ne')).neg
  have hk (x : ℝ) (hx : x ∈ Ioo 0 v.h) : HasDerivAt (fun x => u.W (E,v.ret x)) (-(φ f c x/v.R x)) x := by
    rw [←(v.right (Ioo_subset_Ico_self hx)).2,←neg_div]
    exact (u.motion.branch _ (Or.inr rfl) hx).1
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le v.pos.le
    (u.motion.cont _ (Or.inr rfl)).1 hk (hd.intervalIntegrable_of_Icc v.pos.le)
  rw [intervalIntegral.integral_neg] at he
  rw [u.d.v.turn]
  exact he.symm

namespace Swing
variable {H : ℝ → ℝ} (z : Swing a (f c) E (H c))
  (hs : Smooth a f c z.h) (hd : DifferentiableAt ℝ H c)
include z hs hd

theorem inverse_near :
    let F := fun s => Shooting.output (-a) (f s) (H s)
    DifferentiableAt ℝ F c ∧ ∀ᶠ s in 𝓝 c,
      ∃ v : Swing a (f s) (F s) (H s), v.h=Shooting.turnAt (-a) (f s) (H s) := by
  have hf : Smooth (-a) f c z.flip.h := fun x hx => ⟨(hs x hx).1.neg,(hs x hx).2⟩
  obtain ⟨hm,hv⟩ := z.flip.smooth (p := (c,H c)) hf
  have ht := differentiableAt_id.prodMk hd
  have hk := (hm.differentiableAt (by simp)).comp c (f := fun u => (u,H u)) ht
  refine ⟨hk,?_⟩
  filter_upwards [ht.continuousAt.tendsto.eventually hv] with u hu
  obtain ⟨v⟩ := hu
  have hr : ∃ w : Swing (- -a) (f u) (Shooting.output (-a) (f u) (H u)) (H u),
      w.h=Shooting.turnAt (-a) (f u) (H u) := ⟨v.flip,v.turnAt.symm⟩
  rwa [neg_neg] at hr

theorem inverse_laws :
    let F := fun s => Shooting.output (-a) (f s) (H s)
    deriv H c = varOutput a f c E + deriv F c * deriv (Shooting.output a (f c)) E ∧
    deriv (fun s => Shooting.turnAt (-a) (f s) (H s)) c =
      deriv (fun s => Shooting.turnAt a (f s) E) c + deriv F c * deriv (Shooting.turnAt a (f c)) E := by
  let F := fun s => Shooting.output (-a) (f s) (H s)
  have h₀ : F c=E := z.flip.output
  obtain ⟨hf,hv⟩ := z.inverse_near hs hd
  have rate (g : Plane → ℝ) (hg : ContDiffAt ℝ ω g (c,E)) :
      deriv (fun s => g (s,F s)) c=deriv (fun s => g (s,E)) c+deriv F c*deriv (fun x => g (c,x)) E := by
    have h : ContDiffAt ℝ ω g (c,F c) := by rwa [h₀]
    rw [(Flight.event_deriv (τ := F) (h.differentiableAt (by simp)) hf).deriv,h₀,
      (Response.derivative_D hg).deriv,(Response.derivative_DX hg).deriv]
    rfl
  have he : H =ᶠ[𝓝 c] fun s => M a f (s,F s) := by
    filter_upwards [hv] with t ht
    exact ht.choose.output.symm
  have hh : (fun s => Shooting.turnAt (-a) (f s) (H s)) =ᶠ[𝓝 c] fun s => heightMap a f (s,F s) := by
    filter_upwards [hv] with t ht
    exact ht.choose_spec.symm.trans ht.choose.turnAt.symm
  exact ⟨he.deriv_eq.trans (rate _ (z.smooth (p := (c,E)) hs).1),
    hh.deriv_eq.trans (rate _ (z.height_smooth hs))⟩

variable (u : ForceVariation a f c E z.h)
include u

theorem inverse_turn :
    -f c z.h * deriv (fun s => Shooting.turnAt (-a) (f s) (H s)) c =
      u.d.v.U u.d.v.h * (deriv H c / u.d.v.R 0 - ∫ x in 0..u.d.v.h, φ f c x / u.d.v.R x) := by
  obtain ⟨hi,hj⟩ := z.inverse_laws hs hd
  have hn := (u.d.v.labels (left_mem_Icc.mpr u.d.v.pos.le)).2.ne'
  rw [hi,←u.slope,u.value,add_div,mul_div_cancel_left₀ _ hn,mul_div_cancel_right₀ _ hn]
  rw [hj,mul_add,mul_left_comm (-f c z.h) _ (deriv (Shooting.turnAt a (f c)) E),u.turn_dir,u.turn_energy]
  have ht := u.return_integral
  unfold Response.Traversal.diffRow
  linear_combination u.d.v.U u.d.v.h * ht

theorem inverse_inward (hh : z.h ≤ B)
    (h : deriv H c < u.d.v.R 0 * ∫ x in 0..u.d.v.h, φ f c x / u.d.v.R x) :
    ∀ᶠ t in 𝓝[>] c, ∃ E', ∃ w : Swing a (f t) E' (H t), w.h ≤ B := by
  let k := fun s => Shooting.turnAt (-a) (f s) (H s)
  have hv : deriv k c < 0 := by
    apply neg_of_mul_neg_right _ (neg_nonneg.mpr z.turn.le)
    rw [z.inverse_turn hs hd u]
    exact mul_neg_of_pos_of_neg (u.d.v.labels (right_mem_Icc.mpr u.d.v.pos.le)).1
      (sub_neg.mpr ((div_lt_iff₀ (u.d.v.labels (left_mem_Icc.mpr u.d.v.pos.le)).2).mpr
        (h.trans_eq (mul_comm _ _))))
  have ht : k c=z.h := z.flip.turnAt
  have he := eventually_nhdsWithin_sign_eq_of_deriv_neg (f := fun s => k s-k c)
    (by rw [deriv_sub_const]; exact hv) (sub_self _)
  filter_upwards [self_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds,
    (z.inverse_near hs hd).2.filter_mono nhdsWithin_le_nhds] with t ht' he hw
  rw [sign_neg (sub_neg.mpr (show c < t from ht')),sign_eq_neg_one_iff,sub_neg,ht] at he
  exact ⟨_,hw.choose,(hw.choose_spec.le.trans he.le).trans hh⟩

theorem inverse_open {X : ℝ → ℝ} (hx : DifferentiableAt ℝ X c)
    (h : deriv H c-u.d.v.R 0*deriv X c <
      u.d.v.R 0 * ∫ x in 0..u.d.v.h, (1/u.d.v.R x-1/u.d.v.U x)*φ f c x) :
    deriv (fun s => Shooting.output (-a) (f s) (H s)-X s) c < 0 := by
  rw [←u.integral,(z.inverse_laws hs hd).1,←u.slope] at h
  rw [deriv_fun_sub (z.inverse_near hs hd).1 hx,sub_neg]
  exact lt_of_mul_lt_mul_right (by linarith only [h])
    (u.d.v.labels (left_mem_Icc.mpr u.d.v.pos.le)).2.le

end Swing
end
end FourCycles.Shooting
