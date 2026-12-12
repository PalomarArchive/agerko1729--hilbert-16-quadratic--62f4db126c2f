module

public import FourCycles.RadialChart
public import FourCycles.RayFamily
public import FourCycles.AffineVariation

@[expose] public section

/-!
# First variation of radial expansion

On the marked horizontal ray the displacement increases with the
expansion parameter. The forcing of the determinant equation is the
negative angular velocity multiplied by the squared radius.
-/

open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace FourCycles.DoubleParams

variable (p : DoubleParams) (a : Plane)

def expandGap (z : Plane) := rayReturn (p.expand a z.1) a z.2 - z.2
def expandData (z : Plane) : Flow.Data × ℝ := ((Flow.coefficients (p.expand a z.1),a),z.2)

theorem expansion_coefficients : ContDiff ℝ ω (fun c => Flow.coefficients (p.expand a c)) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [Flow.coefficients,expand,field,Perko.Chart.field,chart] <;> fun_prop

theorem expansion_smooth : ContDiff ℝ ω (p.expandData a) :=
  (((p.expansion_coefficients a).comp contDiff_fst).prodMk contDiff_const).prodMk contDiff_snd

variable {p a} {c x : ℝ}

theorem expansion_regular_ray (he : p.field.eval a = 0)
    (h : Confinement.HasRay (p.expand a c) a x) :
    AnalyticAt ℝ (p.expandGap a) (c,x) ∧
      ∀ᶠ y in 𝓝 (c,x), Confinement.HasRay (p.expand a y.1) a y.2 := by
  obtain ⟨ha,hh⟩ := h.family ((p.expand_stationary _ _).mpr he)
  have hg : p.expandGap a = Confinement.rayDisp ∘ p.expandData a := by
    ext z
    simp [expandGap,expandData,Confinement.rayDisp,Confinement.delta]
  rw [hg]
  change AnalyticAt ℝ Confinement.rayDisp (p.expandData a (c,x)) at ha
  change ∀ᶠ w in 𝓝 (p.expandData a (c,x)), Confinement.HasRay (Flow.field w.1.1) w.1.2 w.2 at hh
  refine ⟨ha.comp (p.expansion_smooth a).contDiffAt.analyticAt,?_⟩
  filter_upwards [(p.expansion_smooth a).continuous.continuousAt.eventually hh] with y hy
  simpa [expandData] using hy

theorem expansion_ray_of_hit (he : p.field.eval a = 0) (ha : 0 < a.2) (hx : 0 < x)
    (hh : (p.expand a c).FirstHit (markRay a) (launch a x) (launch a x)) :
    Confinement.HasRay (p.expand a c) a x := by
  have hf := rayReturn_eq hx hh
  have hv : ((p.expand a c).eval (launch a x)).2 ≠ 0 := by
    rw [expand_launch ((p.expand_stationary _ _).mpr he)]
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
      HasDerivAt (fun s => f (w.1,s)) ((p.expand a w.1).eval (f w)) w.2) :
    let ξ := fun u => fderiv ℝ f (c,u) (1,0)
    let F := (p.expand a c)
    HasDerivAt ξ (Retention.jac F (f (c,t)) (ξ t) + (f (c,t)-a)) t := by
  let F := (p.expand a c)
  have hs : IsSymmSndFDerivAt ℝ f (c,t) := hc.isSymmSndFDerivAt (by simp)
  have h₁ := (hasDerivAt_id c).prodMk (hasDerivAt_const c t)
  have h₂ := (hasDerivAt_const t c).prodMk (hasDerivAt_id t)
  have hm := mixed (v := (1,0)) hc h₂ rfl
  have hn := mixed (v := (0,1)) hc h₁ rfl
  have heq : ∀ᶠ u in 𝓝 c, fderiv ℝ f (u,t) (0,1) =
      F.eval (f (u,t)) + (u-c) • (f (u,t)-a) := by
    filter_upwards [h₁.continuousAt.eventually hode,
      h₁.continuousAt.eventually (hc.eventually (by simp))] with u hu hd
    have hx := (hd.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t u).prodMk (hasDerivAt_id t))
    rw [show fderiv ℝ f (u,t) (0,1) = (p.expand a u).eval (f (u,t)) from hx.unique hu]
    unfold F
    rw [expand_eval,expand_eval]
    module
  have hd := Retention.field_rate F ((hc.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt c h₁)
  have hy := ((hc.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt c h₁).sub_const a
  have ht := hd.add (((hasDerivAt_id c).sub_const c).smul hy)
  have hr := hn.unique (ht.congr_of_eventuallyEq heq)
  simp only [Function.comp_apply,id_eq,sub_self,zero_smul,one_smul,zero_add] at hr
  rw [hs (0,1) (1,0),hr] at hm
  exact hm

private theorem positive {f : Plane → Plane} {τ D : ℝ → ℝ} (ht : 0 < τ c)
    (ht' : DifferentiableAt ℝ τ c) (hd : DifferentiableAt ℝ D c)
    (hpos : ∀ t ∈ Icc 0 (τ c), 0 < wedge (f (c,t)-a) ((p.expand a c).eval (f (c,t))))
    (hz : D c = 0) (hv : 0 < ((p.expand a c).eval (launch a x)).2)
    (ha : ∀ᶠ u in 𝓝 c, f (u,0) = launch a x)
    (hb : ∀ᶠ u in 𝓝 c, f (u,τ u) = launch a (x+D u))
    (hc : ∀ t ∈ Icc 0 (τ c), ContDiffAt ℝ 2 f (c,t))
    (hode : ∀ t ∈ Icc 0 (τ c), ∀ᶠ w in 𝓝 (c,t),
      HasDerivAt (fun s => f (w.1,s)) ((p.expand a w.1).eval (f w)) w.2) :
    0 < deriv D c := by
  let F := (p.expand a c)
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
      HasDerivAt ξ (Retention.jac F (z t) (ξ t) + (z t-a)) t :=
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
  let B := fun t => w t * wedge (z t-a) (F.eval (z t))
  have dA (t : ℝ) (h : t ∈ uIcc 0 (τ c)) : HasDerivAt (-A) (B t) t := by
    rw [uIcc_of_le ht.le] at h
    convert! ((dw t h).mul (Retention.variation_rate F (dz t h) (dξ t h))).neg using 1
    dsimp [b,wedge,B]
    ring
  have bc : ContinuousOn B (Icc 0 (τ c)) := by
    intro t h
    have hd' := (dw t h).continuousAt
    have he : ContinuousAt (fun u => z u-a) t := (dz t h).continuousAt.sub continuousAt_const
    have hf := (Retention.field_rate F (dz t h)).continuousAt
    exact (hd'.mul ((he.fst.mul hf.snd).sub (he.snd.mul hf.fst))).continuousWithinAt
  have hpos : 0 < ∫ t in 0..τ c, B t := by
    apply intervalIntegral.integral_pos ht bc
    · intro t h
      exact (mul_pos (Real.exp_pos _) (hpos t (Ioc_subset_Icc_self h))).le
    exact ⟨0,h₀,mul_pos (Real.exp_pos _) (hpos 0 h₀)⟩
  rw [←uIcc_of_le ht.le] at bc
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt dA bc.intervalIntegrable] at hpos
  have hval : -A (τ c) - (-A 0) = (w (τ c) * V.2) * deriv D c := by
    unfold A
    rw [z₁,ξ₀,show ξ (τ c) = (deriv D c,0) - deriv τ c • V from eq_sub_of_add_eq ξ₁]
    dsimp [V,wedge]
    ring
  rw [Pi.neg_apply,Pi.neg_apply,hval] at hpos
  exact pos_of_mul_pos_right hpos (mul_pos (Real.exp_pos _) hv).le

theorem expansion_increases (he : p.field.eval a = 0) (ha : 0 < a.2) (hx : 0 < x)
    (hh : (p.expand a c).FirstHit (markRay a) (launch a x) (launch a x)) :
    0 < deriv (fun t => p.expandGap a (t,x)) c := by
  let r := expansion_ray_of_hit he ha hx hh
  have he' := (p.expand_stationary a c).mpr he
  obtain ⟨T,hT,z,H,h₀,_,_,hf⟩ := r.chart he'
  let d := fun t => p.expandData a (t,x)
  let E := Confinement.enter ∘ d
  let τ := H.time ∘ E
  let f := fun w : Plane => a + H.flow (E w.1,w.2)
  have e₀ : E c = (Flow.coefficients ((p.expand a c).about a),z 0) := by
    simp [E,d,expandData,Confinement.enter,Confinement.aboutCoeff,h₀]
  have ht₀ : τ c = T := by simp only [τ,Function.comp_apply,e₀,H.time_eq]
  have dD : ContDiff ℝ ω d := (p.expansion_smooth a).comp (contDiff_id.prodMk contDiff_const)
  have dE : ContDiff ℝ ω E := Confinement.enter_smooth.comp dD
  have ht := H.analytic_time
  have hg := H.regular
  rw [←e₀] at hg ht
  have dg := dE.continuous.continuousAt.eventually hg
  have dt : DifferentiableAt ℝ τ c := (ht.comp dE.contDiffAt.analyticAt).differentiableAt
  have dd : DifferentiableAt ℝ (fun t => p.expandGap a (t,x)) c :=
    (expansion_regular_ray he r).1.differentiableAt.comp (f := fun t : ℝ => (t,x)) c
      (differentiableAt_id.prodMk (differentiableAt_const _))
  have sub : Icc 0 (τ c) ⊆ Ioo (-H.δ) (T+H.δ) := by
    rw [ht₀]
    exact fun t h => ⟨by linarith [h.1,H.pos],by linarith [h.2,H.pos]⟩
  have hf₀ : ∀ᶠ t in 𝓝 c, f (t,0) = launch a x := by
    filter_upwards [dg] with t h
    exact congrArg (a + ·) h.1
  have hode : ∀ s ∈ Icc 0 (τ c), ∀ᶠ w in 𝓝 (c,s),
      HasDerivAt (fun t => f (w.1,t)) ((p.expand a w.1).eval (f w)) w.2 := by
    intro t h
    filter_upwards [prod_mem_nhds dg (isOpen_Ioo.mem_nhds (sub h))] with w hw
    have hv := (hw.1.2 _ hw.2).2
    change HasDerivAt _ (((p.expand a w.1).about a).eval (H.flow (E w.1,w.2))) w.2 at hv
    rw [Field.eval_about] at hv
    exact hv.const_add a
  obtain ⟨L,⟨u,hu⟩,hs,_⟩ := expand_hit he' ha hx hh
  have hL : RadialSeparation.Around L a := ⟨hs,he',by rwa [expand_dx],p.expand_hor _ _⟩
  have hsame : EqOn (fun t => f (c,t)) (fun t => L.z (t+u)) (Icc 0 (τ c)) :=
    Field.segment_unique (fun t h => (hode t h).self_of_nhds) (fun t _ => L.ode.shift u t)
      (by simpa [hu] using hf₀.self_of_nhds)
  have hpos : ∀ t ∈ Icc 0 (τ c), 0 < wedge (f (c,t)-a) ((p.expand a c).eval (f (c,t))) :=
    fun t h => hL.angular ⟨t+u,(hsame h).symm⟩
  refine positive (f := f) (p := p) (a := a) (x := x) (ht₀.symm ▸ hT) dt dd hpos
    (sub_eq_zero.mpr (rayReturn_eq hx hh)) ?_ hf₀ ?_ ?_ hode
  · rw [expand_launch he']; exact mul_pos hx ha
  · have hed : ((Flow.coefficients (p.expand a c),a),x) = d c := rfl
    rw [hed] at hf
    filter_upwards [dD.continuous.continuousAt.eventually hf] with t ht
    have heq : H.flow (E t,τ t) = (rayReturn (p.expand a t) a x,0) := by
      simpa only [d,expandData,Flow.field_coefficients,E,τ,Function.comp_apply] using ht.2
    simp [f,heq,launch,expandGap]
  · intro t h
    have hu : ContDiff ℝ ω (fun v : Plane => (E v.1,v.2)) :=
      (dE.comp contDiff_fst).prodMk contDiff_snd
    exact contDiffAt_const.add
      ((hg.self_of_nhds.2 t (sub h)).1.contDiffAt.comp (c,t) (hu.of_le (by simp)).contDiffAt)

end FourCycles.DoubleParams
