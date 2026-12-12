module

public import FourCycles.SlopeDuration
public import FourCycles.TurnExpansion
public import FourCycles.ResponseOrder

@[expose] public section

/-!
# Comparison curves of physical excursions

Recover the velocity-ratio system with input equal to the derivative
of the folded force. Work in a regular transverse row coordinate up
to the boundary, where folded force and its slope may be singular.
-/

open Set Filter
open scoped Topology ContDiff

namespace FourCycles.Response.Traversal
noncomputable section

variable {M τ : ℝ → ℝ} {E x t : ℝ} (v : Traversal M τ E)

def force (x : ℝ) := -v.b x / v.a x
def slope (x : ℝ) := deriv v.force x / v.a x
def p (t : ℝ) := speed v.f (E,v.X t)
def n (t : ℝ) := speed v.g (E,v.X t)
def σ (t : ℝ) := v.force (v.X t) * (v.p t + v.n t) / (4 * (v.p t * v.n t))
def input (t : ℝ) := v.slope (v.X t)

theorem force_smooth (hx : x ∈ Ioc 0 v.h) : ContDiffAt ℝ ω v.force x :=
  ((v.cb _ (Ioc_subset_Icc_self hx)).neg).div (v.ca _ (Ioc_subset_Icc_self hx)) (v.damping x hx).ne'

theorem slope_eq (hx : x ∈ Ioc 0 v.h) :
    discriminant v.a v.b x = v.a x^3 * (1/4-v.slope x) := by
  have ha := (v.ca _ (Ioc_subset_Icc_self hx)).differentiableAt (by simp)
  have hb := (v.cb _ (Ioc_subset_Icc_self hx)).differentiableAt (by simp)
  have hn := (v.damping x hx).ne'
  have he := (hb.hasDerivAt.neg.fun_div ha.hasDerivAt hn).deriv
  change deriv v.force x = _ at he
  rw [slope,he,discriminant,Pi.neg_apply]
  field_simp
  ring

theorem velocities (ht : t ∈ Ioc 0 (τ E)) : 0 < v.n t ∧ v.n t < v.p t :=
  (v.branches (v.X_regular ht)).speeds

theorem z_eq (t : ℝ) : v.z t = (v.p t - v.n t)/(v.p t + v.n t) := rfl

theorem speed_derivatives (ht : t ∈ Ioo 0 (τ E)) :
    HasDerivAt v.p ((v.force (v.X t) + v.p t) * v.n t / (v.p t + v.n t)) t ∧
    HasDerivAt v.n ((v.force (v.X t) - v.n t) * v.p t / (v.p t + v.n t)) t := by
  have hx := v.X_interior ht
  have hs := v.branches (Ioo_subset_Ico_self hx)
  have hp := hs.left.positive.ne'
  have hn := hs.right.positive.ne'
  have ha := (v.damping _ (Ioo_subset_Ioc_self hx)).ne'
  have hsum := (add_pos hs.left.positive hs.right.positive).ne'
  have hsum' := (add_pos hs.right.positive hs.left.positive).ne'
  have ke := (((hs.left.kinetic.const_mul 2).sqrt (mul_ne_zero two_ne_zero hs.left.pos.ne')).comp t (v.X_deriv ht))
  have kn := (((hs.right.kinetic.const_mul 2).sqrt (mul_ne_zero two_ne_zero hs.right.pos.ne')).comp t (v.X_deriv ht))
  change HasDerivAt v.p (2 * (-v.a (v.X t) * v.p t + v.b (v.X t)) / (2*v.p t) * (v.rate (v.X t))⁻¹) t at ke
  change HasDerivAt v.n (2 * (v.a (v.X t) * v.n t + v.b (v.X t)) / (2*v.n t) * (v.rate (v.X t))⁻¹) t at kn
  refine ⟨ke.congr_deriv ?_,kn.congr_deriv ?_⟩ <;> unfold p n rate force <;> field_simp <;> ring

theorem force_derivative (ht : t ∈ Ioo 0 (τ E)) :
    HasDerivAt (v.force ∘ v.X) (-v.input t * v.p t * v.n t / (v.p t + v.n t)) t := by
  have hx := Ioo_subset_Ioc_self (v.X_interior ht)
  have h := (v.force_smooth hx).differentiableAt (by simp)
  apply (h.hasDerivAt.comp t (v.X_deriv ht)).congr_deriv
  have ha := (v.damping _ hx).ne'
  obtain ⟨hn,hp⟩ := v.velocities (Ioo_subset_Ioc_self ht)
  have hp' := hn.trans hp
  change deriv v.force (v.X t) * (-v.a (v.X t)*(1/v.p t+1/v.n t))⁻¹ = _
  unfold input slope
  field_simp
  ring

/-- Response equations of Lemma 3.5. -/
theorem input_equations (ht : t ∈ Ioo 0 (τ E)) :
    HasDerivAt v.z ((1-(v.z t)^2)*(1/2-2*v.z t*v.σ t)) t ∧
    HasDerivAt v.σ (-(1+3*(v.z t)^2)*(v.σ t)^2+v.z t*v.σ t-v.input t/4) t := by
  obtain ⟨hn,hp⟩ := v.velocities (Ioo_subset_Ioc_self ht)
  obtain ⟨hd,he⟩ := v.speed_derivatives ht
  have hv := (add_pos (hn.trans hp) hn).ne'
  have h := hd.add he
  have hP := hn.trans hp
  have hσ := ((v.force_derivative ht).mul h).fun_div ((hd.mul he).const_mul 4)
    (by change 4 * (v.p t * v.n t) ≠ 0; positivity)
  refine ⟨((hd.sub he).fun_div h hv).congr_deriv ?_, hσ.congr_deriv ?_⟩
  · simp only [Pi.sub_apply, Pi.add_apply,σ,v.z_eq]
    field_simp
    ring
  · simp only [Function.comp_apply, Pi.mul_apply, Pi.add_apply,σ,v.z_eq]
    field_simp
    ring

theorem T_cont : ContinuousOn v.T (Ioc 0 (τ E)) := by
  intro t ht
  have hx := v.X_regular ht
  have h := v.branches hx
  have hc : ContinuousAt (fun x => scale v.f v.g (E,x)) (v.X t) :=
    ((Real.continuous_exp.continuousAt.comp (h.clock.continuousAt.div_const 2)).mul
      (continuousAt_const.mul (h.left.kinetic.continuousAt.sub h.right.kinetic.continuousAt))).div
      h.left.label.continuousAt h.df.ne'
  exact ((v.variation_cont hx).mul hc).comp_continuousWithinAt ((v.X_cont.mono Ioc_subset_Icc_self) t ht)

/-- Positive signed-root parameter as a function of remaining time. -/
def root (t : ℝ) := Real.sqrt (v.h - v.X t)

theorem root_zero : v.root 0 = 0 := by
  have h := v.XT (right_mem_Icc.mpr v.pos.le)
  rw [v.stop] at h
  simp [root,h]

theorem root_eq (ht : t ∈ Ioc 0 (τ E)) : 0 < v.root t ∧ v.offset (v.root t) = v.X t := by
  have h := sub_pos.mpr (v.X_regular ht).2
  exact ⟨Real.sqrt_pos.mpr h, by rw [offset,root,Real.sq_sqrt h.le,sub_sub_cancel]⟩

theorem root_lim : Tendsto v.root (𝓝[>] 0) (𝓝[>] 0) := by
  have hc : ContinuousOn v.root (Icc 0 (τ E)) := (continuousOn_const.sub v.X_cont).sqrt
  have ht := (hc 0 (left_mem_Icc.mpr v.duration_pos.le)).tendsto
  rw [v.root_zero] at ht
  have hi : ∀ᶠ t in 𝓝[>] 0, t ∈ Ioo 0 (τ E) := Ioo_mem_nhdsGT v.duration_pos
  exact tendsto_nhdsWithin_iff.mpr ⟨ht.mono_left (le_inf nhdsWithin_le_nhds
    (le_principal_iff.mpr (hi.mono fun _ h => Ioo_subset_Icc_self h))),
    hi.mono fun _ h => (v.root_eq (Ioo_subset_Ioc_self h)).1⟩

namespace Profile

variable {v : Traversal M τ E} (q : v.Profile)

theorem actual : ∀ᶠ t in 𝓝[>] 0, let w := v.root t
    v.z t = q.r w ∧ t = q.d w ∧ v.p t = w*q.p w ∧ v.n t = w*q.p (-w) ∧
      v.U (v.X t) = q.u w ∧ v.R (v.X t) = q.u (-w) := by
  filter_upwards [Ioo_mem_nhdsGT v.duration_pos,v.root_lim.eventually q.values,
    v.root_lim.eventually q.eqs] with t ht hv he
  have hh := (v.root_eq (Ioo_subset_Ioc_self ht)).2
  rw [hh] at hv he
  exact ⟨hv.1,(v.TX (Ioo_subset_Icc_self ht)).symm.trans hv.2,he⟩

theorem split_odd {f : ℝ → ℝ} (hc : ContDiffAt ℝ ω f 0) (ho : ∀ w, f (-w) = -f w) :
    ∃ g : ℝ → ℝ, ContDiffAt ℝ ω g 0 ∧ HasDerivAt g 0 0 ∧ g 0 = deriv f 0 ∧
      ∀ᶠ w in 𝓝 0, f w = w*g w := by
  obtain ⟨G,hG,he⟩ := Turn.odd_factor hc (Eventually.of_forall ho)
  let g := fun w => deriv f 0 + w^2 * G w
  have hg : ContDiffAt ℝ ω g 0 := contDiffAt_const.add ((contDiffAt_id.pow 2).mul hG)
  have hd : HasDerivAt g 0 0 := by
    apply ((((hasDerivAt_id' (0:ℝ)).pow 2).mul (hG.differentiableAt (by simp)).hasDerivAt).const_add
      (deriv f 0)).congr_deriv
    norm_num
  refine ⟨g,hg,hd,by simp [g],?_⟩
  filter_upwards [he] with w hw
  rw [hw]; unfold g; ring

theorem d_pos : 0 < deriv q.d 0 := by
  rw [q.d_deriv]
  exact div_pos (mul_pos (by norm_num) (v.damping v.h ⟨v.pos,le_rfl⟩)) q.p_pos

include q in
theorem z_lim : Tendsto (fun t => v.z t/t) (𝓝[>] 0) (𝓝 (1/6)) := by
  obtain ⟨r,hr,_,hr₀,her⟩ := split_odd q.smooth_r q.odd_r
  obtain ⟨d,hd,_,hd₀,hed⟩ := split_odd q.smooth_d q.odd_d
  have hdn : d 0 ≠ 0 := hd₀.symm ▸ q.d_pos.ne'
  have he : r 0 / d 0 = 1/6 := by rw [hr₀,q.r_deriv,← hd₀]; field_simp
  have ht := (hr.continuousAt.div hd.continuousAt hdn).tendsto.comp
    (v.root_lim.mono_right nhdsWithin_le_nhds)
  rw [Pi.div_apply,he] at ht
  apply ht.congr'
  filter_upwards [q.actual, Ioo_mem_nhdsGT v.duration_pos,
    v.root_lim.eventually (her.filter_mono nhdsWithin_le_nhds),
    v.root_lim.eventually (hed.filter_mono nhdsWithin_le_nhds)] with t h ht hr hd
  have hn := (v.root_eq (Ioo_subset_Ioc_self ht)).1.ne'
  dsimp only [Function.comp_apply,Pi.div_apply]
  conv_rhs => rw [h.1,hr]; rhs; rw [h.2.1,hd]
  rw [mul_div_mul_left _ _ hn]

theorem reflected {f : ℝ → ℝ} (hc : ContDiffAt ℝ ω f 0) :
    ContDiffAt ℝ ω (fun w => f (-w)) 0 :=
  (by simpa only [neg_zero] using hc : ContDiffAt ℝ ω f (-0)).comp 0 contDiffAt_id.neg

theorem even_deriv {f : ℝ → ℝ} (hc : ContDiffAt ℝ ω f 0)
    (he : ∀ᶠ w in 𝓝 0, f (-w) = f w) : HasDerivAt f 0 0 := by
  have h := (hc.differentiableAt (by simp)).hasDerivAt
  have hd := (show HasDerivAt f (deriv f 0) (-0) by rwa [neg_zero]).comp 0 (hasDerivAt_neg (0:ℝ))
  have hh := hd.unique (h.congr_of_eventuallyEq he)
  exact h.congr_deriv (by linarith)

private def sig (w : ℝ) := v.force (v.offset w) * (q.p w+q.p (-w)) / (4*(q.p w*q.p (-w)))

private theorem sig_smooth : ContDiffAt ℝ ω q.sig 0 := by
  have hc : ContDiffAt ℝ ω v.offset 0 := by unfold offset; fun_prop
  have hh : v.offset 0 ∈ Ioc 0 v.h := by rw [v.offset_zero]; exact ⟨v.pos,le_rfl⟩
  have hp := q.p_pos
  exact (((v.force_smooth hh).comp 0 hc).mul (q.speed.add (reflected q.speed))).div
    (contDiffAt_const.mul (q.speed.mul (reflected q.speed))) (by simp [hp.ne'])

private theorem sig_value : q.sig 0 = 1 / deriv q.d 0 := by
  have hb := q.square_turn
  have hc := (v.damping v.h ⟨v.pos,le_rfl⟩).ne'
  have hp := q.p_pos.ne'
  rw [sig,v.offset_zero,force,neg_zero,q.d_deriv]
  field_simp
  nlinarith only [hb]

private theorem sig_deriv : HasDerivAt q.sig 0 0 := by
  apply even_deriv q.sig_smooth
  exact Eventually.of_forall fun w => by
    rw [sig, sig, neg_neg, show v.offset (-w) = v.offset w by unfold offset; ring]
    rw [add_comm (q.p (-w)),mul_comm (q.p (-w))]

include q in
theorem sigma_lim : Tendsto (fun t => v.σ t - 1/t) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨d,hd,hd',hd₀,hed⟩ := split_odd q.smooth_d q.odd_d
  have hn : d 0 ≠ 0 := hd₀.symm ▸ q.d_pos.ne'
  let f := fun w => q.sig w - 1/d w
  have hf : ContDiffAt ℝ ω f 0 := q.sig_smooth.sub (contDiffAt_const.div hd hn)
  have he : f 0 = 0 := by simp [f,hd₀,q.sig_value]
  have hf' : deriv f 0 = 0 := by
    have h := (q.sig_deriv.sub ((hasDerivAt_const 0 (1:ℝ)).fun_div hd' hn)).deriv
    change deriv f 0 = _ at h
    simpa using h
  obtain ⟨F,hF,hF₀,hF'⟩ := Turn.first_factor hf he
  have hu := v.root_lim.mono_right nhdsWithin_le_nhds
  have ht := hF.continuousAt.tendsto.comp hu
  rw [hF₀,hf'] at ht
  apply ht.congr'
  filter_upwards [q.actual,Ioo_mem_nhdsGT v.duration_pos,hu.eventually hF',hu.eventually hed,
    hu.eventually (hd.continuousAt.eventually_ne hn)] with t ha ht hF hd hn
  let w := v.root t
  obtain ⟨hw,he⟩ := v.root_eq (Ioo_subset_Ioc_self ht)
  have hh : t = w*d w := ha.2.1.trans hd
  have hs : v.σ t = q.sig w / w := by
    rw [σ,ha.2.2.1,ha.2.2.2.1,sig]
    change v.offset w = v.X t at he
    rw [he]
    change v.force (v.X t) * (w*q.p w+w*q.p (-w)) / (4*(w*q.p w*(w*q.p (-w)))) = _
    have hn : w ≠ 0 := hw.ne'
    field_simp
  change F w = v.σ t - 1/t
  rw [hs,hh]
  change q.sig w - 1/d w = w*F w at hF
  have hn : w ≠ 0 := hw.ne'
  apply mul_left_cancel₀ hn
  rw [← hF]
  field_simp

/-- The cooperative response system with the measured force input. -/
def curve : Order.Curve (τ E) where
  z := v.z
  σ := v.σ
  input := v.input
  zmem := fun _ ht => v.z_bounds ht
  zcont := fun _ ht => (v.ratio_cont ht).mono Ioc_subset_Icc_self
  zd := fun _ ht => (v.input_equations ht).1
  σd := fun _ ht => (v.input_equations ht).2
  zlim := q.z_lim
  σlim := q.sigma_lim

end Profile
end
end FourCycles.Response.Traversal
