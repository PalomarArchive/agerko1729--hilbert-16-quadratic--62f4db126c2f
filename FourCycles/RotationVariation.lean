module

public import FourCycles.DoubleRotation
public import FourCycles.RayFamily
public import FourCycles.AffineVariation

@[expose] public section

/-!
# First variation of the clockwise quadratic rotation

On the marked horizontal ray the displacement increases with the
rotation parameter. The forcing of the determinant equation is the
negative square of the vertical velocity.
-/

open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace FourCycles.DoubleParams

variable (p : DoubleParams) (a : Plane)

def twistGap (z : Plane) := rayReturn (p.twist z.1).field a z.2 - z.2
def twistData (z : Plane) : Flow.Data × ℝ := ((Flow.coefficients (p.twist z.1).field,a),z.2)

theorem twist_coefficients : ContDiff ℝ ω (fun c => Flow.coefficients (p.twist c).field) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [Flow.coefficients,twist,Perko.Chart.field,chart] <;> fun_prop

theorem twist_smooth : ContDiff ℝ ω (p.twistData a) :=
  ((p.twist_coefficients.comp contDiff_fst).prodMk contDiff_const).prodMk contDiff_snd

variable {p a} {c x : ℝ}

theorem twist_regular_ray (he : p.field.eval a = 0)
    (h : Confinement.HasRay (p.twist c).field a x) :
    AnalyticAt ℝ (p.twistGap a) (c,x) ∧
      ∀ᶠ y in 𝓝 (c,x), Confinement.HasRay (p.twist y.1).field a y.2 := by
  obtain ⟨ha,hh⟩ := h.family ((p.twist_stationary _ _).mpr he)
  have hg : p.twistGap a = Confinement.rayDisp ∘ p.twistData a := by
    ext z
    simp [twistGap,twistData,Confinement.rayDisp,Confinement.delta]
  rw [hg]
  change AnalyticAt ℝ Confinement.rayDisp (p.twistData a (c,x)) at ha
  change ∀ᶠ w in 𝓝 (p.twistData a (c,x)), Confinement.HasRay (Flow.field w.1.1) w.1.2 w.2 at hh
  refine ⟨ha.comp (p.twist_smooth a).contDiffAt.analyticAt,?_⟩
  filter_upwards [(p.twist_smooth a).continuous.continuousAt.eventually hh] with y hy
  simpa [twistData] using hy

theorem twist_ray_of_hit (he : p.field.eval a = 0) (ha : 0 < a.2) (hx : 0 < x)
    (hh : (p.twist c).field.FirstHit (markRay a) (launch a x) (launch a x)) :
    Confinement.HasRay (p.twist c).field a x := by
  have hf := rayReturn_eq hx hh
  have hv : ((p.twist c).field.eval (launch a x)).2 ≠ 0 := by
    rw [Perko.Chart.launch_vertical ((p.twist_stationary _ _).mpr he)]
    exact (mul_pos hx ha).ne'
  exact ⟨hx,hf.symm ▸ hx,hv,hf.symm ▸ hv,hf.symm ▸ hh⟩

private theorem mixed {f : Plane → Plane} {w : Plane} {ψ : ℝ → Plane} {t : ℝ} {u v : Plane}
    (hs : ContDiffAt ℝ 2 f w) (dψ : HasDerivAt ψ u t) (e : ψ t = w) :
    HasDerivAt (fun s => fderiv ℝ f (ψ s) v) (fderiv ℝ (fderiv ℝ f) w u v) t := by
  have hc : ContDiffAt ℝ 1 (fderiv ℝ f) w := hs.fderiv_right (by norm_num)
  have hd := (hc.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq t dψ e.symm
  simpa only [Function.comp_apply,map_zero,add_zero] using hd.clm_apply (hasDerivAt_const t v)

private theorem column {f : Plane → Plane} {t : ℝ}
    (hc : ContDiffAt ℝ 2 f (c,t))
    (hode : ∀ᶠ w in 𝓝 (c,t),
      HasDerivAt (fun s => f (w.1,s)) ((p.twist w.1).field.eval (f w)) w.2) :
    let ξ := fun u => fderiv ℝ f (c,u) (1,0)
    let F := (p.twist c).field
    HasDerivAt ξ (Retention.jac F (f (c,t)) (ξ t) + ((F.eval (f (c,t))).2,0)) t := by
  let F := (p.twist c).field
  have hs : IsSymmSndFDerivAt ℝ f (c,t) := hc.isSymmSndFDerivAt (by simp)
  have h₁ := (hasDerivAt_id c).prodMk (hasDerivAt_const c t)
  have h₂ := (hasDerivAt_const t c).prodMk (hasDerivAt_id t)
  have hm := mixed (v := (1,0)) hc h₂ rfl
  have hn := mixed (v := (0,1)) hc h₁ rfl
  have heq : ∀ᶠ u in 𝓝 c, fderiv ℝ f (u,t) (0,1) =
      F.eval (f (u,t)) + (u-c) • (((F.eval (f (u,t))).2,0) : Plane) := by
    filter_upwards [h₁.continuousAt.eventually hode,
      h₁.continuousAt.eventually (hc.eventually (by simp))] with u hu hd
    have hx := (hd.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t u).prodMk (hasDerivAt_id t))
    rw [show fderiv ℝ f (u,t) (0,1) = (p.twist u).field.eval (f (u,t)) from hx.unique hu]
    unfold F
    rw [twist_eval,twist_eval]
    ext <;> simp
    ring
  have hd := Retention.field_rate F ((hc.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt c h₁)
  have hy := hd.differentiableAt.snd.hasDerivAt.prodMk (hasDerivAt_const c (0:ℝ))
  have ht := hd.add (((hasDerivAt_id c).sub_const c).smul hy)
  have hr := hn.unique (ht.congr_of_eventuallyEq heq)
  simp only [Function.comp_apply,id_eq,sub_self,zero_smul,one_smul,zero_add] at hr
  rw [hs (0,1) (1,0),hr] at hm
  exact hm

private theorem positive {f : Plane → Plane} {τ D : ℝ → ℝ} (ht : 0 < τ c)
    (ht' : DifferentiableAt ℝ τ c) (hd : DifferentiableAt ℝ D c)
    (hz : D c = 0) (hv : 0 < ((p.twist c).field.eval (launch a x)).2)
    (ha : ∀ᶠ u in 𝓝 c, f (u,0) = launch a x)
    (hb : ∀ᶠ u in 𝓝 c, f (u,τ u) = launch a (x+D u))
    (hc : ∀ t ∈ Icc 0 (τ c), ContDiffAt ℝ 2 f (c,t))
    (hode : ∀ t ∈ Icc 0 (τ c), ∀ᶠ w in 𝓝 (c,t),
      HasDerivAt (fun s => f (w.1,s)) ((p.twist w.1).field.eval (f w)) w.2) :
    0 < deriv D c := by
  let F := (p.twist c).field
  let z := fun t => f (c,t)
  let ξ := fun t => fderiv ℝ f (c,t) (1,0)
  let V := F.eval (launch a x)
  have h₀ : 0 ∈ Icc 0 (τ c) := ⟨le_rfl,ht.le⟩
  have h₁ : τ c ∈ Icc 0 (τ c) := ⟨ht.le,le_rfl⟩
  have z₀ : z 0 = launch a x := ha.self_of_nhds
  have z₁ : z (τ c) = launch a x := by simpa [hz] using hb.self_of_nhds
  have dz (t : ℝ) (h : t ∈ Icc 0 (τ c)) : HasDerivAt z (F.eval (z t)) t :=
    (hode t h).self_of_nhds
  have dξ (t : ℝ) (h : t ∈ Icc 0 (τ c)) :
      HasDerivAt ξ (Retention.jac F (z t) (ξ t) + ((F.eval (z t)).2,0)) t :=
    column (hc t h) (hode t h)
  have ξ₀ : ξ 0 = 0 := by
    have h := ((hc _ h₀).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt c
      ((hasDerivAt_id c).prodMk (hasDerivAt_const c (0:ℝ)))
    exact h.unique ((hasDerivAt_const c (launch a x)).congr_of_eventuallyEq ha)
  have ξ₁ : ξ (τ c) + deriv τ c • V = (deriv D c,0) := by
    have h := ((hc _ h₁).differentiableAt (by norm_num)).hasFDerivAt
    have h' := h.comp_hasDerivAt c ((hasDerivAt_id c).prodMk ht'.hasDerivAt)
    have h'' := (launch_deriv a (x+D c)).scomp c (hd.hasDerivAt.const_add x)
    have heq := h'.unique (h''.congr_of_eventuallyEq hb)
    have ht₁ := h.comp_hasDerivAt (τ c) ((hasDerivAt_const (τ c) c).prodMk (hasDerivAt_id (τ c)))
    have he : fderiv ℝ f (c,τ c) (0,1) = V := (ht₁.unique (dz _ h₁)).trans (congrArg _ z₁)
    rw [show (1,deriv τ c) = ((1,0):Plane) + deriv τ c • ((0,1):Plane) by simp,
      map_add,map_smul,he] at heq
    simpa only [Prod.smul_mk,smul_eq_mul,mul_one,mul_zero] using heq
  let b := fun t => F.trace (z t)
  let w := fun t => Real.exp (-(∫ s in 0..t, b s))
  have hcont (t : ℝ) (h : t ∈ Icc 0 (τ c)) : ∀ᶠ s in 𝓝 t, ContinuousAt b s := by
    have htr : Continuous F.trace := by unfold Field.trace Poly.dx Poly.dy; fun_prop
    have hx' : ContinuousAt (fun u => (c,u)) t := continuousAt_const.prodMk continuousAt_id
    filter_upwards [hx'.eventually ((hc _ h).eventually (by simp))] with s hs
    exact htr.continuousAt.comp (hs.continuousAt.comp_of_eq (continuousAt_const.prodMk continuousAt_id) rfl)
  have dw (t : ℝ) (h : t ∈ Icc 0 (τ c)) : HasDerivAt w (w t * -b t) t := by
    have h' := hcont t h
    obtain ⟨l,r,ht₁,hu⟩ := mem_nhds_iff_exists_Ioo_subset.mp h'
    have hm := ContinuousAt.stronglyMeasurableAtFilter (μ := volume) isOpen_Ioo (fun s hs => hu hs) t ht₁
    have hi : ContinuousOn b (uIcc 0 t) := by
      rw [uIcc_of_le h.1]
      exact fun s hs => (hcont s ⟨hs.1,hs.2.trans h.2⟩).self_of_nhds.continuousWithinAt
    exact (intervalIntegral.integral_hasDerivAt_right hi.intervalIntegrable hm h'.self_of_nhds).neg.exp
  let A := fun t => w t * wedge (F.eval (z t)) (ξ t)
  let B := fun t => w t * (F.eval (z t)).2^2
  have dA (t : ℝ) (h : t ∈ uIcc 0 (τ c)) : HasDerivAt (-A) (B t) t := by
    rw [uIcc_of_le ht.le] at h
    convert! ((dw t h).mul (Retention.variation_rate F (dz t h) (dξ t h))).neg using 1
    dsimp [b,wedge,B]
    ring
  have bc : ContinuousOn B (Icc 0 (τ c)) := fun t h =>
    ((dw t h).continuousAt.mul ((Retention.field_rate F (dz t h)).continuousAt.snd.pow 2)).continuousWithinAt
  have hpos : 0 < ∫ t in 0..τ c, B t := by
    apply intervalIntegral.integral_pos ht bc
    · intro t _
      exact mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    exact ⟨0,h₀,mul_pos (Real.exp_pos _) (by rw [z₀]; exact sq_pos_of_pos hv)⟩
  rw [←uIcc_of_le ht.le] at bc
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt dA bc.intervalIntegrable] at hpos
  have hval : -A (τ c) - (-A 0) = (w (τ c) * V.2) * deriv D c := by
    unfold A
    rw [z₁,ξ₀,show ξ (τ c) = (deriv D c,0) - deriv τ c • V from eq_sub_of_add_eq ξ₁]
    dsimp [V,wedge]
    ring
  rw [Pi.neg_apply,Pi.neg_apply,hval] at hpos
  exact pos_of_mul_pos_right hpos (mul_pos (Real.exp_pos _) hv).le

theorem twist_increases (he : p.field.eval a = 0) (ha : 0 < a.2) (hx : 0 < x)
    (hh : (p.twist c).field.FirstHit (markRay a) (launch a x) (launch a x)) :
    0 < deriv (fun t => p.twistGap a (t,x)) c := by
  let r := twist_ray_of_hit he ha hx hh
  have he' := (p.twist_stationary c a).mpr he
  obtain ⟨T,hT,z,H,h₀,_,_,hf⟩ := r.chart he'
  let d := fun t => p.twistData a (t,x)
  let E := Confinement.enter ∘ d
  let τ := H.time ∘ E
  let f := fun w : Plane => a + H.flow (E w.1,w.2)
  have e₀ : E c = (Flow.coefficients ((p.twist c).field.about a),z 0) := by
    simp [E,d,twistData,Confinement.enter,Confinement.aboutCoeff,h₀]
  have ht₀ : τ c = T := by simp only [τ,Function.comp_apply,e₀,H.time_eq]
  have dD : ContDiff ℝ ω d := (p.twist_smooth a).comp (contDiff_id.prodMk contDiff_const)
  have dE : ContDiff ℝ ω E := Confinement.enter_smooth.comp dD
  have ht := H.analytic_time
  have hg := H.regular
  rw [←e₀] at hg ht
  have dg := dE.continuous.continuousAt.eventually hg
  have dt : DifferentiableAt ℝ τ c := (ht.comp dE.contDiffAt.analyticAt).differentiableAt
  have dd : DifferentiableAt ℝ (fun t => p.twistGap a (t,x)) c :=
    (twist_regular_ray he r).1.differentiableAt.comp (f := fun t : ℝ => (t,x)) c
      (differentiableAt_id.prodMk (differentiableAt_const _))
  have sub : Icc 0 (τ c) ⊆ Ioo (-H.δ) (T+H.δ) := by
    rw [ht₀]
    exact fun t h => ⟨by linarith [h.1,H.pos],by linarith [h.2,H.pos]⟩
  refine positive (f := f) (p := p) (a := a) (x := x) (ht₀.symm ▸ hT) dt dd
    (sub_eq_zero.mpr (rayReturn_eq hx hh)) ?_ ?_ ?_ ?_ ?_
  · rw [Perko.Chart.launch_vertical he']; exact mul_pos hx ha
  · filter_upwards [dg] with t h
    exact congrArg (a + ·) h.1
  · have hed : ((Flow.coefficients (p.twist c).field,a),x) = d c := rfl
    rw [hed] at hf
    filter_upwards [dD.continuous.continuousAt.eventually hf] with t ht
    have heq : H.flow (E t,τ t) = (rayReturn (p.twist t).field a x,0) := by
      simpa only [d,twistData,Flow.field_coefficients,E,τ,Function.comp_apply] using ht.2
    simp [f,heq,launch,twistGap]
  · intro t h
    have hu : ContDiff ℝ ω (fun v : Plane => (E v.1,v.2)) :=
      (dE.comp contDiff_fst).prodMk contDiff_snd
    exact contDiffAt_const.add
      ((hg.self_of_nhds.2 t (sub h)).1.contDiffAt.comp (c,t) (hu.of_le (by simp)).contDiffAt)
  intro t h
  filter_upwards [prod_mem_nhds dg (isOpen_Ioo.mem_nhds (sub h))] with w hw
  have hv := (hw.1.2 _ hw.2).2
  change HasDerivAt _ (((p.twist w.1).field.about a).eval (H.flow (E w.1,w.2))) w.2 at hv
  rw [Field.eval_about] at hv
  exact hv.const_add a

end FourCycles.DoubleParams
