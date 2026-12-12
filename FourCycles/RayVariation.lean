module

public import FourCycles.SectionTransfer
public import FourCycles.RayFamily

@[expose] public section

/-!
# Variations of the ray displacement in the normalized chart

The center of the ray may depend analytically on both coefficients.
The intermediate and terminal passages are obtained from the actual
quadratic flow. This file discharges the variation inputs of the
selection argument for a regular family of such ray returns.
-/

namespace FourCycles.Variation

open Set Filter Restoration Confinement
open scoped Topology

noncomputable section

variable {p : Params} {a : Plane → Plane}

def ray (p : Params) (a : Plane → Plane) (u : Input) := delta (p.vary u.2).field (a u.2) u.1

private def data (p : Params) (a : Plane → Plane) (u : Input) : Flow.Data × ℝ :=
  ((Flow.coefficients (p.vary u.2).field,a u.2),u.1)

private def sec (a : Plane → Plane) (u : Input) := launch (a u.2) u.1

variable {x : ℝ}

private theorem data_zero : data p a (point x 0) = ((Flow.coefficients p.field,a 0),x) := by
  simp [data]

private theorem data_smooth (ha : AnalyticAt ℝ a 0) :
    ContDiffAt ℝ 2 (data p a) (point x 0) :=
  ((vary_smooth p).contDiffAt.prodMk (ha.contDiffAt.comp (point x 0) contDiffAt_snd)).prodMk contDiffAt_fst

private theorem sec_smooth (ha : AnalyticAt ℝ a 0) : ContDiffAt ℝ 2 (sec a) (point x 0) :=
  (ha.contDiffAt.comp (point x 0) contDiffAt_snd).add (contDiffAt_fst.prodMk contDiffAt_const)

private theorem sec_tangent (ha : AnalyticAt ℝ a 0) : fderiv ℝ (sec a) (point x 0) radial = (1,0) := by
  have hd : HasDerivAt (fun t => point t 0) radial x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x (0:Plane))
  have he := ((sec_smooth (x := x) ha).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt x hd
  exact he.unique (launch_deriv (a 0) x)

theorem launch_positive {m : Plane} (he : p.field.eval m = 0) (hy : 0 < m.2) (hx : 0 < x) :
    0 < (p.field.eval (launch m x)).2 := by
  have ht := congrArg Prod.snd he
  simp only [Params.field_eval,launch,Prod.fst_add,Prod.snd_add,add_zero,Prod.snd_zero] at *
  linarith [mul_pos hx hy]

private theorem sec_next (p : Params) (a : Plane → Plane) (u : Input) :
    sec a (next (ray p a) u) = a u.2 + (rayReturn (p.vary u.2).field (a u.2) u.1,0) := by
  simp [sec,launch,next,radial,ray,delta]

private theorem off_mark {m : Plane} (hp : p.admissible) (hm : p.field.eval m = 0) :
    m.2 ≠ p.A := by
  intro e
  have hh := congrArg Prod.snd hm
  rw [p.field_eval] at hh
  change m.1 * m.2 + p.A/(1+2*p.q) = 0 at hh
  have hx : m.1 = p.xNull p.A := by
    rw [p.xNull_eq,eq_div_iff hp.1.ne']
    simp only [e,Params.t,div_eq_mul_inv] at *
    linarith
  have hz : m = (p.xNull p.A,p.A) := Prod.ext hx e
  rw [hz,p.field_nullcline hp.1.ne'] at hm
  have hr : p.R p.A = 0 := congrArg Prod.fst hm
  have hh := coefficient_pos hp
  simp [hr] at hh

theorem ray_germ_at (ha : AnalyticAt ℝ a 0) (hy : 0 < (a 0).2)
    (he : p.field.eval (a 0) = 0) (h : HasRay p.field (a 0) x) (hz : ray p a (point x 0) = 0) :
    ∃ g : Germ p (ray p a) x, g.start = launch (a 0) x := by
  obtain ⟨T,hT,f,H,h₀,_,hno,hf⟩ := h.chart he
  let u := point x 0
  let E := fun y => enter (data p a y)
  let time := H.time ∘ E
  let z := fun y t => a y.2 + H.flow (E y,t)
  have e₀ : E u = (Flow.coefficients (p.field.about (a 0)),f 0) := by
    simp only [E,u,data_zero,enter,aboutCoeff,Flow.field_coefficients,h₀]
  have eT : time u = T := by simp only [time,Function.comp_apply,e₀,H.time_eq]
  have ed : ContDiffAt ℝ 2 (data p a) u := data_smooth ha
  have ec : ContDiffAt ℝ 2 E u := (enter_smooth.of_le (by simp)).contDiffAt.comp u ed
  have et : ContDiffAt ℝ 1 time u := by
    have hh := H.analytic_time
    rw [←e₀] at hh
    exact hh.contDiffAt.comp u (ec.of_le (by norm_num))
  have hdisp : ContDiffAt ℝ 2 (ray p a) u := by
    have hh := (h.family he).1
    rw [←data_zero (p := p) (a := a) (x := x)] at hh
    exact hh.contDiffAt.comp u ed
  have hh : ∀ᶠ y in 𝓝 u, z y 0 = sec a y ∧ z y (time y) = sec a (next (ray p a) y) ∧
      ∀ t ∈ Icc 0 (time y), HasDerivAt (z y) ((p.vary y.2).field.eval (z y t)) t := by
    have hg := H.regular
    rw [←e₀] at hg
    rw [←data_zero (p := p) (a := a) (x := x)] at hf
    have hup : time u < T+H.δ := by rw [eT]; linarith [H.pos]
    filter_upwards [ec.continuousAt.eventually hg,ed.continuousAt.eventually hf,
      et.continuousAt.eventually (gt_mem_nhds hup)] with y hg hf ht
    have ev (t : ℝ) (h : t ∈ Icc 0 (time y)) :
        HasDerivAt (fun s => H.flow (E y,s)) (((p.vary y.2).field.about (a y.2)).eval (H.flow (E y,t))) t :=
      (hg.2 t ⟨by linarith [H.pos,h.1],h.2.trans_lt ht⟩).2
    refine ⟨?_,?_,Field.about_arc ev⟩
    · change a y.2 + H.flow (E y,0) = _
      rw [hg.1]
      rfl
    · rw [sec_next]
      exact congrArg (a y.2 + ·) hf.2
  have hfirst : ∀ g : ℝ → Plane, g 0 = sec a u →
      (∀ t ∈ Icc 0 (time u), HasDerivAt g (p.field.eval (g t)) t) →
      ∀ t ∈ Ioo 0 (time u), g t ≠ g 0 := by
    intro g hg hd t ht he
    have hr := hh.self_of_nhds
    rw [show p.vary u.2 = p from p.vary_zero] at hr
    have hu := Field.segment_unique hd hr.2.2 (hg.trans hr.1.symm) (Ioo_subset_Icc_self ht)
    have hi : t ∈ Ioo 0 T := by rwa [eT] at ht
    have hv : z u t = a 0 + f t := by
      simp only [z,e₀,H.agrees t (Ioo_subset_Icc_self hi)]
      rfl
    have hf : f t = (x,0) := add_left_cancel (hv.symm.trans (hu.symm.trans (he.trans hg)))
    exact hno _ hi (hf.symm ▸ (show (x,(0:ℝ)) ∈ Rotation.ray from ⟨h.pos,rfl⟩))
  have hor : wedge (p.field.eval (sec a u)) (fderiv ℝ (sec a) u radial) < 0 := by
    rw [sec_tangent ha]
    simpa [wedge,sec,u] using launch_positive he hy h.pos
  have hl : (sec a u).2 = (a 0).2 := by simp [sec,u,launch]
  let g : Germ p (ray p a) x :=
    ⟨sec a,time,eT.symm ▸ hT,hz,hdisp,sec_smooth ha,et,hor,hh.mono (fun y hy => ⟨z y,hy⟩),
      hl.symm ▸ hy,fun hp => hl.trans_ne (off_mark hp he),hfirst⟩
  exact ⟨g,rfl⟩

theorem ray_germ (_hp : p.admissible) (ha : AnalyticAt ℝ a 0) (hy : 0 < (a 0).2)
    (hs : p.field.attractingFocus (a 0)) (h : HasRay p.field (a 0) x) (hz : ray p a (point x 0) = 0) :
    ∃ g : Germ p (ray p a) x, g.start = launch (a 0) x :=
  ray_germ_at ha hy hs.1.1 h hz

theorem ray_moments_neutral {D : Family} {L R : ℝ}
    (hp : p.admissible) (a : Plane → Plane) (ha : AnalyticAt ℝ a 0)
    (hy : 0 < (a 0).2) (hs : p.field.attractingFocus (a 0))
    (hd : D = fun u => delta (p.vary u.2).field (a u.2) u.1)
    (hr : ∀ x, Neutral (slice D 0) L R x → HasRay p.field (a 0) x) : Moments D p L R := by
  change D = ray p a at hd
  subst D
  choose G hg using fun x (hx : Neutral (slice (ray p a) 0) L R x) =>
    ray_germ hp ha hy hs (hr x hx) hx.1.2
  apply moments_of_germs hp G
  · intro x hx
    rw [hg]
    exact launch_positive hs.1.1 hy (hr x hx).pos
  · intro x y hx hy hxy
    rw [hg,hg]
    simp [launch,hxy]

/-- Lemmas 5.12 and 5.13 for the genuine return displacement on
a varying ray across a compact interval of regular launches. -/
theorem ray_moments {D : Family} {L R : ℝ}
    (hp : p.admissible) (a : Plane → Plane) (ha : AnalyticAt ℝ a 0)
    (hy : 0 < (a 0).2) (hs : p.field.attractingFocus (a 0))
    (hd : D = fun u => delta (p.vary u.2).field (a u.2) u.1)
    (hr : ∀ x ∈ Icc L R, HasRay p.field (a 0) x) : Moments D p L R :=
  ray_moments_neutral hp a ha hy hs hd (fun x hx => hr x (Ioo_subset_Icc_self hx.1.1))

/-- Horizontal positivity and the infinitesimal comparison, including
cubic contacts with either sign and contacts of arbitrarily high order. -/
theorem ray_derivatives (hp : p.admissible) (ha : AnalyticAt ℝ a 0) (hy : 0 < (a 0).2)
    (hs : p.field.attractingFocus (a 0)) (h : HasRay p.field (a 0) x)
    (hz : slice (ray p a) 0 x = 0) (hd : deriv (slice (ray p a) 0) x = 0) :
    0 < Db (ray p a) x ∧
      (iteratedDeriv 2 (slice (ray p a) 0) x = 0 → deriv (ratio (ray p a)) x < 0) := by
  obtain ⟨g,_⟩ := ray_germ hp ha hy hs h hz
  obtain ⟨u,_⟩ := g.transfer hp
  have w : Regular u.maps p (ray p a) (x,0) := u.regular
  exact ⟨(w.neutral hp hz hd).1,u.regular.ratio_derivative hp u.ascending u.horizontal hd⟩

/-- Strict comparison between two neutral ray returns. Regularity of
the intervening launches need not be postulated. -/
theorem ray_order {y : ℝ} (hp : p.admissible) (ha : AnalyticAt ℝ a 0) (hy : 0 < (a 0).2)
    (hs : p.field.attractingFocus (a 0)) (h : HasRay p.field (a 0) x) (k : HasRay p.field (a 0) y)
    (hz : slice (ray p a) 0 x = 0) (hd : deriv (slice (ray p a) 0) x = 0)
    (hz' : slice (ray p a) 0 y = 0) (hd' : deriv (slice (ray p a) 0) y = 0) (hxy : x < y) :
    ratio (ray p a) y < ratio (ray p a) x := by
  obtain ⟨f,hf⟩ := ray_germ hp ha hy hs h hz
  obtain ⟨g,hg⟩ := ray_germ hp ha hy hs k hz'
  obtain ⟨u,s,h₁,h₂⟩ := f.transfer hp
  obtain ⟨v,t,h₃,h₄⟩ := g.transfer hp
  have h₅ : u.path.y s = v.path.y t := by simp [Trajectory.y,h₂,h₄,hf,hg,launch]
  have h₆ : u.path.x s < v.path.x t := by simpa [Trajectory.x,h₂,h₄,hf,hg,launch] using hxy
  have h₇ : 0 < u.path.Q s := by
    rw [Trajectory.Q,h₂,hf,shift_zero]
    exact launch_positive hs.1.1 hy h.pos
  have he := u.ascending.order_at v.ascending hp h₁ h₃ h₅ h₇ h₆
  exact u.regular.ratio_order hp u.ascending v.ascending he hd hd'

end
end FourCycles.Variation
