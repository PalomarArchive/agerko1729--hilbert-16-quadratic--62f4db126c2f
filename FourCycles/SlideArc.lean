module

public import FourCycles.SlideMotion
public import FourCycles.CubicStar

@[expose] public section

/-! # Launch variations on measured, ordinary arc families -/
namespace FourCycles.Slide
open Set Filter Cubic
open scoped Topology
noncomputable section
variable {M τ : ℝ → ℝ} {E x : ℝ}

theorem path_regular (hm : 0 < M x) (hx : M x < x)
    (hM : ContDiffAt ℝ 1 M x) (hd : ContDiffAt ℝ 2 τ x)
    (he : deriv M =ᶠ[𝓝 x] fun u => Real.exp (-τ u)) :
    ∀ᶠ y in 𝓝 x, Motion (path M τ) y := by
  filter_upwards [hM.continuousAt.eventually_const_lt hm,
    hM.continuousAt.eventually_lt continuousAt_id hx, he,
    hM.eventually (by norm_num),hd.eventually (by norm_num)] with y h₁ h₂ h₃ h₄ h₅
  have h₆ : ContDiffAt ℝ 1 (deriv τ) y := h₅.derivWithin (by norm_num)
  exact path_motion h₁ h₂ (h₃ ▸ (h₄.differentiableAt (by norm_num)).hasDerivAt)
    (h₅.differentiableAt (by norm_num)) (h₆.differentiableAt (by norm_num))

theorem arc_path (v : Arc M E) :
    (path M v.τ).z E = v.z (v.τ E) ∧ (path M v.τ).u E = v.T (v.τ E) ∧
    (path M v.τ).g E = v.G (v.τ E) := by
  have hi : speed E = v.p := by
    unfold speed
    rw [show 2*E=v.p^2 by linarith [v.launch],Real.sqrt_sq (v.n_pos.trans v.p_gt).le]
  have ho : speed (M E) = v.n := by
    unfold speed
    rw [show 2*M E=v.n^2 by linarith [v.terminal],Real.sqrt_sq v.n_pos.le]
  simp only [path,hi,ho,v.z_eq,v.T_eq,v.G_eq,iteratedDeriv_succ (n := 1),iteratedDeriv_one,and_self]

theorem arc_motion (v : Arc M E) (h : ContDiffAt ℝ 1 M E) :
    ∀ᶠ x in 𝓝 E, Motion (path M v.τ) x := by
  have hn := v.n_pos
  have hp := v.p_gt
  have h₁ : 0 < M E := by rw [v.terminal]; positivity
  have h₂ : M E < E := by nlinarith [v.terminal,v.launch]
  exact path_regular h₁ h₂ h v.smooth v.energy

theorem A_at_star {t z : ℝ} (ht : 0 < t) (hz : 0 < z) (hb : z ≤ zStar t) :
    0 < A t z := by
  have he : e t*Real.exp (t/3) < 1 := by
    rw [e,← Real.exp_add,Real.exp_lt_one_iff]
    linarith
  have hh : e t*(1+zStar t) < 1-zStar t := by
    rw [zStar_exp]
    field_simp
    linarith
  apply A_pos hz (hb.trans_lt (zStar_lt_one _))
  exact (mul_le_mul_of_nonneg_left (by linarith : 1+z ≤ 1+zStar t) (e_pos t).le).trans_lt
    (hh.trans_le (sub_le_sub_left hb 1))

theorem measured_pos (v : Arc M E) {r : ℝ} (a : Response.Order.Varying r)
    (ht : v.τ E = r) (hz : v.z r = a.z r) (hu : v.T r = a.T r)
    (hs : ∀ t ∈ Ioo 0 r, a.input t < 2/9) :
    0 < (path M v.τ).u E ∧ 0 < A r ((path M v.τ).z E) := by
  have hr := v.duration_pos.trans_eq ht
  have h := Ordinary.Neutral.above a hs (right_mem_Ioc.mpr hr)
  obtain ⟨hv,hw,_⟩ := arc_path v
  rw [ht,hz] at hv
  rw [ht,hu] at hw
  have h₁ : 0 < a.z r := hz ▸ v.z_pos r ⟨hr,ht.ge⟩
  have h₂ : 0 < zStar r := h₁.trans h.1
  have h₃ : 0 < TStar r := by unfold TStar; positivity
  rw [hv,hw]
  exact ⟨h₃.trans h.2,A_at_star hr h₁ h.1.le⟩

end
end FourCycles.Slide
