module

public import FourCycles.StableMoment
public import FourCycles.StableEntry

@[expose] public section

/-! # Variation of the displacement on a moving equilibrium ray -/

open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace FourCycles.One.Stable.Drive
open Confinement
variable (g : Drive) (p : Params) {c x : ℝ}

theorem analytic_mark {b : Plane} (hp : p.saddleRange) (hy : 0 < b.2)
    (hs : (g.shift p c).field.eval b = 0) (hd : 0 < (g.shift p c).field.det b) :
    ∃ a : ℝ → Plane, a c = b ∧ AnalyticAt ℝ a c ∧ ∀ᶠ u in 𝓝 c, (g.shift p u).field.eval (a u) = 0 := by
  have he := Params.nullcline_of_mark hy hs
  rw [he,Params.field_nullcline _ hy.ne'] at hs
  have hR : (g.shift p c).R b.2 = 0 := congrArg Prod.fst hs
  have hq := hp.2.2.2
  let f (w : ℝ × ℝ) := (g.shift p w.1).R w.2
  have hx : ContDiffAt ℝ ω (fun w : ℝ × ℝ => (g.shift p w.1).xNull w.2) (c,b.2) := by
    unfold Params.xNull shift
    fun_prop (disch := exact mul_ne_zero hq hy.ne')
  have hc : ContDiffAt ℝ ω f (c,b.2) := by
    unfold f Params.R
    simp only [shift] at hx ⊢
    fun_prop
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have hz : fderiv ℝ f (c,b.2) (0,1) ≠ 0 := by
    have hh := (hc.differentiableAt hn).hasFDerivAt.comp_hasDerivAt b.2
      ((hasDerivAt_const b.2 c).prodMk (hasDerivAt_id b.2))
    have heq : fderiv ℝ f (c,b.2) (0,1) = slope (g.shift p c) b.2 := by
      have ht : HasDerivAt (g.shift p c).R (fderiv ℝ f (c,b.2) (0,1)) b.2 := by
        simpa only [Function.comp_def,id_eq,f] using hh
      exact ht.unique (slope_deriv (g.shift p c) hy.ne')
    rw [heq]
    rw [he,det_eq (g.shift p c) hy.ne'] at hd
    exact right_ne_zero_of_mul hd.ne'
  have hi : (fderiv ℝ f (c,b.2) ∘L .inr ℝ ℝ ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hz),?_⟩
    ext
    simp
  let Y := hc.implicitFunction hn hi
  have h₀ : Y c = b.2 := hc.implicitFunction_apply_self hn hi
  have haY : AnalyticAt ℝ Y c := (hc.contDiffAt_implicitFunction hn hi).analyticAt
  let a (u : ℝ) := ((g.shift p u).xNull (Y u),Y u)
  have ha₀ : a c = b := by simp only [a,h₀]; exact he.symm
  have ha : AnalyticAt ℝ a c := by
    rw [← h₀] at hx
    exact (hx.analyticAt.comp (f := fun u => (u,Y u)) (x := c)
      (analyticAt_id.prod haY)).prod haY
  refine ⟨a,ha₀,ha,?_⟩
  filter_upwards [hc.eventually_apply_implicitFunction hn hi,
    haY.continuousAt.eventually_ne (h₀.trans_ne hy.ne')] with u hh hy'
  have heq : (g.shift p u).R (Y u) = 0 := by
    change (g.shift p u).R (Y u) = (g.shift p c).R b.2 at hh
    simpa only [hR] using hh
  change (g.shift p u).field.eval ((g.shift p u).xNull (Y u),Y u) = 0
  rw [Params.field_nullcline _ hy',heq]
  rfl


def gap (a : ℝ → Plane) (z : Plane) := delta (g.shift p z.1).field (a z.1) z.2
def data (a : ℝ → Plane) (z : Plane) : Flow.Data × ℝ := ((Flow.coefficients (g.shift p z.1).field,a z.1),z.2)

variable {a : ℝ → Plane}

theorem analytic_data (ha : AnalyticAt ℝ a c) : AnalyticAt ℝ (g.data p a) (c,x) :=
  (((g.coefficients p).contDiffAt.analyticAt.comp analyticAt_fst).prod
    (ha.comp (x := (c,x)) analyticAt_fst)).prod analyticAt_snd

theorem regular (ha : AnalyticAt ℝ a c) (w : Cross (g.shift p c) (a c) x) :
    AnalyticAt ℝ (g.gap p a) (c,x) ∧
      ∀ᶠ y in 𝓝 (c,x), HasRay (g.shift p y.1).field (a y.1) y.2 := by
  obtain ⟨hs,hh⟩ := w.ray.family w.zero
  have hg : g.gap p a = rayDisp ∘ g.data p a := by
    ext z
    simp [gap,data,rayDisp]
  rw [hg]
  change AnalyticAt ℝ rayDisp (g.data p a (c,x)) at hs
  change ∀ᶠ w in 𝓝 (g.data p a (c,x)), HasRay (Flow.field w.1.1) w.1.2 w.2 at hh
  refine ⟨hs.comp (g.analytic_data p ha),?_⟩
  filter_upwards [(g.analytic_data p ha).continuousAt.eventually hh] with y hy
  simpa [data] using hy

variable {p g}

private theorem mixed {f : Plane → Plane} {w : Plane} {ψ : ℝ → Plane} {t : ℝ} {u v : Plane}
    (hs : ContDiffAt ℝ 2 f w) (dψ : HasDerivAt ψ u t) (e : ψ t = w) :
    HasDerivAt (fun s => fderiv ℝ f (ψ s) v) (fderiv ℝ (fderiv ℝ f) w u v) t := by
  have hc : ContDiffAt ℝ 1 (fderiv ℝ f) w := hs.fderiv_right (by norm_num)
  have hd := (hc.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq t dψ e.symm
  simpa only [Function.comp_apply,map_zero,add_zero] using hd.clm_apply (hasDerivAt_const t v)

private theorem column {f : Plane → Plane} {t : ℝ}
    (hc : ContDiffAt ℝ 2 f (c,t))
    (hode : ∀ᶠ w in 𝓝 (c,t),
      HasDerivAt (fun s => f (w.1,s)) ((g.shift p w.1).field.eval (f w)) w.2) :
    let ξ := fun u => fderiv ℝ f (c,u) (1,0)
    let F := (g.shift p c).field
    HasDerivAt ξ (Retention.jac F (f (c,t)) (ξ t) + (g.eval (f (c,t)).2,0)) t := by
  let F := (g.shift p c).field
  have hs : IsSymmSndFDerivAt ℝ f (c,t) := hc.isSymmSndFDerivAt (by simp)
  have h₁ := (hasDerivAt_id c).prodMk (hasDerivAt_const c t)
  have h₂ := (hasDerivAt_const t c).prodMk (hasDerivAt_id t)
  have hm := mixed (v := (1,0)) hc h₂ rfl
  have hn := mixed (v := (0,1)) hc h₁ rfl
  have heq : ∀ᶠ u in 𝓝 c, fderiv ℝ f (u,t) (0,1) =
      F.eval (f (u,t)) + (u-c) • ((g.eval (f (u,t)).2,0) : Plane) := by
    filter_upwards [h₁.continuousAt.eventually hode,
      h₁.continuousAt.eventually (hc.eventually (by simp))] with u hu hd
    have hx := (hd.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t u).prodMk (hasDerivAt_id t))
    rw [show fderiv ℝ f (u,t) (0,1) = (g.shift p u).field.eval (f (u,t)) from hx.unique hu]
    exact g.field_shift p c u _
  have hψ := (hc.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt c h₁
  have hd := Retention.field_rate F hψ
  have hy := (((g.smooth.differentiable (by simp)) _).comp c hψ.differentiableAt.snd).hasDerivAt.prodMk
    (hasDerivAt_const c (0:ℝ))
  have ht := hd.add (((hasDerivAt_id c).sub_const c).smul hy)
  have hr := hn.unique (ht.congr_of_eventuallyEq heq)
  simp only [Function.comp_apply,id_eq,sub_self,zero_smul,one_smul,zero_add] at hr
  rw [hs (0,1) (1,0),hr] at hm
  exact hm

private theorem positive {f : Plane → Plane} {τ D : ℝ → ℝ} (ht : 0 < τ c)
    (ht' : DifferentiableAt ℝ τ c) (hd : DifferentiableAt ℝ D c)
    (hz : D c = 0) (q : 0 < p.A ∧ 0 < p.q) (hg : ∀ y > 0, 0 < g.eval y)
    (da : DifferentiableAt ℝ a c) (R : Cross (g.shift p c) (a c) x)
    (hn : deriv (rayReturn (g.shift p c).field (a c)) x = 1)
    (hno : ∀ t ∈ Ioo 0 (τ c), f (c,t) ≠ launch (a c) x)
    (ha : ∀ᶠ u in 𝓝 c, f (u,0) = launch (a u) x)
    (hb : ∀ᶠ u in 𝓝 c, f (u,τ u) = launch (a u) (x+D u))
    (hc : ∀ t ∈ Icc 0 (τ c), ContDiffAt ℝ 2 f (c,t))
    (hode : ∀ t ∈ Icc 0 (τ c), ∀ᶠ w in 𝓝 (c,t),
      HasDerivAt (fun s => f (w.1,s)) ((g.shift p w.1).field.eval (f w)) w.2) :
    0 < deriv D c := by
  let F := (g.shift p c).field
  let z := fun t => f (c,t)
  let ξ := fun t => fderiv ℝ f (c,t) (1,0)
  let V := F.eval (launch (a c) x)
  have h₀ : 0 ∈ Icc 0 (τ c) := ⟨le_rfl,ht.le⟩
  have h₁ : τ c ∈ Icc 0 (τ c) := ⟨ht.le,le_rfl⟩
  have z₀ : z 0 = launch (a c) x := ha.self_of_nhds
  have z₁ : z (τ c) = launch (a c) x := by simpa [hz] using hb.self_of_nhds
  have dz (t : ℝ) (h : t ∈ Icc 0 (τ c)) : HasDerivAt z (F.eval (z t)) t :=
    (hode t h).self_of_nhds
  have dξ (t : ℝ) (h : t ∈ Icc 0 (τ c)) :
      HasDerivAt ξ (Retention.jac F (z t) (ξ t) + (g.eval (z t).2,0)) t :=
    column (hc t h) (hode t h)
  have hv := R.visit.up
  have ξ₀ : ξ 0 = deriv a c := by
    have h := ((hc _ h₀).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt c
      ((hasDerivAt_id c).prodMk (hasDerivAt_const c (0:ℝ)))
    exact h.unique ((da.hasDerivAt.add_const (x,0)).congr_of_eventuallyEq ha)
  have ξ₁ : ξ (τ c) + deriv τ c • V = deriv a c + (deriv D c,0) := by
    have h := ((hc _ h₁).differentiableAt (by norm_num)).hasFDerivAt
    have h' := h.comp_hasDerivAt c ((hasDerivAt_id c).prodMk ht'.hasDerivAt)
    have h'' := da.hasDerivAt.add ((hd.hasDerivAt.const_add x).prodMk (hasDerivAt_const c (0:ℝ)))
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
  let B := fun t => w t * (F.eval (z t)).2 * g.eval (z t).2
  have dA (t : ℝ) (h : t ∈ uIcc 0 (τ c)) : HasDerivAt (-A) (B t) t := by
    rw [uIcc_of_le ht.le] at h
    convert! ((dw t h).mul (Retention.variation_rate F (dz t h) (dξ t h))).neg using 1
    dsimp [b,wedge,B]
    ring
  have bv : wedge (deriv (launch (a c)) x) (F.eval (launch (a c) x)) ≠ 0 := by
    rw [(launch_deriv (a c) x).deriv]
    simpa [wedge] using hv.ne'
  have hm := (Return.section_multiplier (n := 1) le_rfl ⟨R.ray.pos,lt_add_one x⟩ ht
    ((launch_analytic (a c)).of_le le_top).contDiffAt (R.ray.regular R.zero).1.continuousAt R.fix bv
    (R.visit.near.mono fun _ h => h.2) z₀ z₁ hno dz).2
  have wT : w (τ c) = 1 := by
    unfold w
    rw [Real.exp_neg,←hm,hn,inv_one]
  have w₀ : w 0 = 1 := by simp [w]
  have hy (t : ℝ) (h : t ∈ Icc 0 (τ c)) : 0 < (z t).2 :=
    R.upper ((R.L.arc_iff dz h).mpr (z₀.symm ▸ R.launch_mem))
  let u : Variation.Trajectory (g.shift p c) :=
    ⟨τ c,ht,z,w,z₁.trans z₀.symm,dz,hy,w₀,fun t h => (dw t h).congr_deriv (mul_comm _ _),
      fun _ _ => Real.exp_pos _⟩
  have bc : ContinuousOn B (Icc 0 (τ c)) := fun t h =>
    (((dw t h).continuousAt.mul (Retention.field_rate F (dz t h)).continuousAt.snd).mul
      (g.smooth.continuous.continuousAt.comp (dz t h).continuousAt.snd)).continuousWithinAt
  have hpos : 0 < ∫ t in 0..τ c, B t :=
    g.horizontal_pos u q hg (by change 0 < (F.eval (z 0)).2;rw [z₀];exact hv) wT
  rw [←uIcc_of_le ht.le] at bc
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt dA bc.intervalIntegrable] at hpos
  have hval : -A (τ c) - (-A 0) = (w (τ c) * V.2) * deriv D c := by
    unfold A
    rw [z₀,z₁,w₀,wT,ξ₀,show ξ (τ c) = deriv a c + (deriv D c,0) - deriv τ c • V from eq_sub_of_add_eq ξ₁]
    dsimp [V,wedge]
    ring
  rw [Pi.neg_apply,Pi.neg_apply,hval] at hpos
  exact pos_of_mul_pos_right hpos (mul_pos (Real.exp_pos _) hv).le

theorem increases (ha : AnalyticAt ℝ a c) (q : 0 < p.A ∧ 0 < p.q) (hs : ∀ y > 0, 0 < g.eval y)
    (R : Cross (g.shift p c) (a c) x) (hn : deriv (rayReturn (g.shift p c).field (a c)) x = 1) :
    0 < deriv (fun t => g.gap p a (t,x)) c := by
  obtain ⟨T,hT,z,H,h₀,_,hno,hf⟩ := R.ray.chart R.zero
  let d := fun t => g.data p a (t,x)
  let E := Confinement.enter ∘ d
  let τ := H.time ∘ E
  let f := fun w : Plane => a w.1 + H.flow (E w.1,w.2)
  have e₀ : E c = (Flow.coefficients ((g.shift p c).field.about (a c)),z 0) := by
    simp [E,d,data,Confinement.enter,Confinement.aboutCoeff,h₀]
  have ht₀ : τ c = T := by simp only [τ,Function.comp_apply,e₀,H.time_eq]
  have dD : AnalyticAt ℝ d c := (g.analytic_data p ha).comp (f := fun t => (t,x)) (x := c) (analyticAt_id.prod analyticAt_const)
  have dE : AnalyticAt ℝ E c := Confinement.enter_smooth.contDiffAt.analyticAt.comp dD
  have ht := H.analytic_time
  have hg := H.regular
  rw [←e₀] at hg ht
  have dg := dE.continuousAt.eventually hg
  have dt : DifferentiableAt ℝ τ c := (ht.comp dE).differentiableAt
  have dd : DifferentiableAt ℝ (fun t => g.gap p a (t,x)) c :=
    ((g.regular p ha R).1.comp (f := fun t => (t,x)) (x := c) (analyticAt_id.prod analyticAt_const)).differentiableAt
  have sub : Icc 0 (τ c) ⊆ Ioo (-H.δ) (T+H.δ) := by
    rw [ht₀]
    exact fun t h => ⟨by linarith [h.1,H.pos],by linarith [h.2,H.pos]⟩
  refine positive (f := f) (ht₀.symm ▸ hT) dt dd (sub_eq_zero.mpr R.fix)
    q hs ha.differentiableAt R hn ?_ ?_ ?_ ?_ ?_
  · intro t ht he
    rw [ht₀] at ht
    have hz := H.agrees t (Ioo_subset_Icc_self ht)
    rw [←e₀] at hz
    exact hno _ ht (hz ▸ (add_left_cancel he).symm ▸ (show (x,(0:ℝ)) ∈ Rotation.ray from ⟨R.ray.pos,rfl⟩))
  · filter_upwards [dg] with t h
    exact congrArg (a t + ·) h.1
  · have hed : ((Flow.coefficients (g.shift p c).field,a c),x) = d c := rfl
    rw [hed] at hf
    filter_upwards [dD.continuousAt.eventually hf] with t ht
    have heq : H.flow (E t,τ t) = (rayReturn (g.shift p t).field (a t) x,0) := by
      simpa only [d,data,Flow.field_coefficients,E,τ,Function.comp_apply] using ht.2
    simp [f,heq,launch,gap,delta]
  · intro t h
    have hu : ContDiffAt ℝ 2 (fun v : Plane => (E v.1,v.2)) (c,t) :=
      (dE.contDiffAt.comp (c,t) contDiffAt_fst).prodMk contDiffAt_snd
    exact (ha.contDiffAt.comp (c,t) contDiffAt_fst).add
      ((hg.self_of_nhds.2 t (sub h)).1.contDiffAt.comp (c,t) hu)
  intro t h
  filter_upwards [prod_mem_nhds dg (isOpen_Ioo.mem_nhds (sub h))] with w hw
  have hv := (hw.1.2 _ hw.2).2
  change HasDerivAt _ (((g.shift p w.1).field.about (a w.1)).eval (H.flow (E w.1,w.2))) w.2 at hv
  rw [Field.eval_about] at hv
  exact hv.const_add (a w.1)

end FourCycles.One.Stable.Drive
end
