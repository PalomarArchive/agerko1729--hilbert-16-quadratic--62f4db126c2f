module

public import FourCycles.CubicOrdinary
public import Mathlib.Analysis.ODE.PicardLindelof

@[expose] public section

/-!
# Differential law for the model's normalized force

The derivative at a tangent match is computed from the section
coefficients in the closure chart. Local solutions of the chart
ODE therefore satisfy both frozen response laws at the match.
-/

noncomputable section
namespace FourCycles.Cubic.Reflected

open Set Filter ModelFlight Closure
open scoped Topology ContDiff

variable {t z T : ℝ} (m : Datum t z T) (ha : 0 < m.c.coeff.a₁)

def slope (a : Variation) := a.a₀*a.a₂/a.a₁^2-3*a.a₀^2*a.a₃/a.a₁^3

include ha in
theorem slope_eq : m.wave.S 0 = slope m.c.coeff := by
  have hs : 0 < m.poly.s := div_pos ha (mul_pos (by norm_num) m.poly.A_pos)
  change deriv m.poly.W 0 = _
  rw [(m.poly.W_deriv (m.regular_shape ha)).deriv]
  simp only [Polynomial.shape,mul_zero,add_zero,Real.sqrt_sq hs.le]
  change 2/9 - (2*m.poly.s^3-m.poly.s*m.poly.c+m.poly.d*m.poly.A)/9/m.poly.s^3 =
    m.c.a₀*m.poly.c/m.c.coeff.a₁^2-3*m.c.a₀^2*m.poly.d/m.c.coeff.a₁^3
  rw [←m.square,←m.linear_eq]
  have hA := m.poly.A_pos
  field_simp
  ring

theorem J_end : m.wave.J t = Strip.ratioForce (t,z,T) := by
  rw [Response.Order.Wave.J,m.wave.zero,Response.Order.Wave.speed,m.endpoints.1,m.endpoints.2]
  change m.poly.W 0/(m.c.p+m.c.n) = _
  rw [m.speed]
  simp only [Strip.ratioForce,Motion.L,Motion.R,Motion.coeff,Motion.size,m.toMatch.coeff_eq,
    m.toMatch.size_eq,m.toMatch.endpoints.1,m.toMatch.endpoints.2,sub_neg_eq_add]
  rfl

private theorem force_derivative {z A B C D p n μ α u : ℝ}
    (hp : 0 < p) (hn : 0 < n) (hb : B ≠ 0)
    (hu : u*B = μ*A-α^2*B) (hμ : μ = α/(p+n)) (hα : α = p*n)
    (hz : (1-z^2)/4 = α/(p+n)^2) :
    (((z/2*A-2*α^2*C-2*u*C)*B-A*((z/2+α)*B-μ*C-3*α^2*D-3*u*D))/B^2*(p+n) -
      A/B*(u/p+u/n))/(p+n)^2 =
      -(1-z^2)*(A*C/B^2-3*A^2*D/B^3)/4-(A/B/(p+n))^2 := by
  have hu' := (eq_div_iff hb).mpr hu
  rw [show -(1-z^2)*(A*C/B^2-3*A^2*D/B^3)/4 =
    -((1-z^2)/4)*(A*C/B^2-3*A^2*D/B^3) by ring, hz,hu',hμ,hα]
  field_simp
  ring

include ha in
theorem J_path {X Y : ℝ → ℝ} (hx : ContDiffAt ℝ 1 X t) (hy : ContDiffAt ℝ 1 Y t)
    (he : X t = z) (hf : Y t = T) (hX : deriv X t = Motion.velocity (t,z,T))
    (hY : deriv Y t = T/(2*z)-Response.B t z) :
    HasDerivAt (Strip.ratioForce ∘ Motion.path X Y)
      (-(1-X t^2)*m.wave.S 0/4-(Strip.ratioForce (t,z,T))^2) t := by
  subst z; subst T
  let c := m.c
  let q : Motion.Match (Motion.path X Y t) := m.toMatch
  obtain ⟨_,u,hu,h₀,h₁,hV⟩ := (Motion.smooth_path_jet q hx hy).2 ha.ne' hX hY
  let A := fun x => Motion.size (Motion.path X Y x)
  let B := fun x => (Motion.coeff (Motion.path X Y x)).a₁
  let V := fun x => Motion.L (Motion.path X Y x)-Motion.R (Motion.path X Y x)
  have hA : A t = c.a₀ := m.toMatch.size_eq
  have hB : B t = c.coeff.a₁ := congrArg Variation.a₁ m.toMatch.coeff_eq
  have hC : V t = c.p+c.n := by
    change Chart.L (X t)-Chart.R (X t) = _
    rw [m.toMatch.endpoints.1,m.toMatch.endpoints.2,sub_neg_eq_add]
  have hb : B t ≠ 0 := hB.symm ▸ ha.ne'
  have hv : V t ≠ 0 := hC.symm ▸ (add_pos c.p_pos c.n_pos).ne'
  have hμ : c.μ = c.α/(c.p+c.n) := by
    rw [c.mu_eq]
    apply (eq_div_iff (add_pos c.p_pos c.n_pos).ne').mpr
    linear_combination c.α*c.normalized_energy.1
  have hz : (1-X t^2)/4 = c.α/(c.p+c.n)^2 := by
    have hh : (c.p-c.n)/(c.p+c.n) = X t := m.asymmetry
    nth_rw 1 [←hh]
    rw [Coordinates.α]
    have hp := c.p_pos
    have hn := c.n_pos
    field_simp
    ring
  apply ((h₀.div h₁ hb).div hV hv).congr_deriv
  rw [slope_eq m ha]
  change (((c.tangent.a₀-2*u*c.coeff.a₂)*B t-A t*(c.tangent.a₁-3*u*c.coeff.a₃)) /
    B t^2*V t-A t/B t*(u/c.p+u/c.n))/(V t)^2 =
      -(1-X t^2)*slope c.coeff/4-(A t/B t/V t)^2
  rw [hA,hB,hC]
  exact force_derivative c.p_pos c.n_pos ha.ne' hu hμ rfl hz

private theorem local_ode {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {f : V → V} {x : V} (h : ContDiffAt ℝ 1 f x) (t : ℝ) :
    ∃ a : ℝ → V, a t = x ∧ ContDiffAt ℝ 1 a t ∧ ∀ᶠ y in 𝓝 t, HasDerivAt a (f (a y)) y := by
  obtain ⟨a,ha,ε,hε,hd⟩ := h.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ t
  have ht : t ∈ Ioo (t-ε) (t+ε) := ⟨by linarith,by linarith⟩
  have hg : ∀ᶠ y in 𝓝 t, HasDerivAt a (f (a y)) y :=
    (show ∀ᶠ y in 𝓝 t, y ∈ Ioo (t-ε) (t+ε) from isOpen_Ioo.mem_nhds ht).mono hd
  have hv : ∀ᶠ y in 𝓝 t, ContDiffAt ℝ 1 f (a y) :=
    (hd t ht).continuousAt.eventually (ha.symm ▸ (h.eventually (by simp)))
  obtain ⟨U,hU,ho,ht⟩ := mem_nhds_iff.mp (hg.and hv)
  have hs : ContDiffOn ℝ 1 a U := by
    apply (contDiffOn_one_iff_derivWithin ho.uniqueDiffOn).mpr
    refine ⟨fun x hx => (hU hx).1.differentiableAt.differentiableWithinAt,?_⟩
    have hc : ContinuousOn (f ∘ a) U :=
      fun x hx => ((hU hx).2.continuousAt.comp (hU hx).1.continuousAt).continuousWithinAt
    exact hc.congr (fun x hx => (hU hx).1.hasDerivWithinAt.derivWithin (ho.uniqueDiffOn _ hx))
  exact ⟨a,ha,hs.contDiffAt (ho.mem_nhds ht),hg⟩

private theorem clock_id {a : ℝ → ℝ} (he : a t = t) (h : ∀ᶠ y in 𝓝 t, HasDerivAt a 1 y) :
    ∀ᶠ y in 𝓝 t, a y = y := by
  obtain ⟨l,r,ht,hh⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  have hsub : uIcc t s ⊆ Ioo l r := ordConnected_Ioo.uIcc_subset ht hs
  have hd : (∫ _ in t..s, (1:ℝ)) = a s-a t :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y hy => hh (hsub hy)) intervalIntegrable_const
  rw [he,intervalIntegral.integral_const,smul_eq_mul,mul_one] at hd
  linarith only [hd]

theorem solution (h : ModelDomain t z T) :
    ∃ X Y : ℝ → ℝ, X t = z ∧ Y t = T ∧ ContDiffAt ℝ 1 X t ∧ ContDiffAt ℝ 1 Y t ∧
      ∀ᶠ s in 𝓝 t, HasDerivAt X (Motion.velocity (s,X s,Y s)) s ∧
        HasDerivAt Y (Y s/(2*X s)-Response.B s (X s)) s := by
  have hf : ContDiffAt ℝ 1 (fun x => ((1:ℝ),Cap.field x)) (t,z,T) :=
    contDiffAt_const.prodMk (Cap.field_smooth h)
  obtain ⟨v,he,hs,hv⟩ := local_ode hf t
  let X := fun y => (v y).2.1
  let Y := fun y => (v y).2.2
  have he' : (v t).1 = t := by rw [he]
  have hc := clock_id (t := t) (a := fun y => (v y).1) he'
    (hv.mono fun s hd => (hasFDerivAt_fst (𝕜 := ℝ) (p := v s)).comp_hasDerivAt s hd)
  refine ⟨X,Y,by simp [X,he],by simp [Y,he],hs.snd.fst,hs.snd.snd,?_⟩
  filter_upwards [hv,hc] with s hd hc
  have hu : v s = (s,X s,Y s) := Prod.ext hc rfl
  rw [hu] at hd
  have hs := (hasFDerivAt_snd (𝕜 := ℝ) (p := v s)).comp_hasDerivAt s hd
  have h₁ := (hasFDerivAt_fst (𝕜 := ℝ) (p := (Prod.snd ∘ v) s)).comp_hasDerivAt s hs
  have h₂ := (hasFDerivAt_snd (𝕜 := ℝ) (p := (Prod.snd ∘ v) s)).comp_hasDerivAt s hs
  exact ⟨h₁,h₂⟩

variable {M : ℝ → ℝ} {E σ r : ℝ} {a : Arc M E} {p : Response.Order.Profile r}

theorem actual_response (h : Ordinary.Aligned a p) (ht : t ∈ Ioo 0 r) :
    ResponseAt a.z p.toWave.J t (p.S (p.U t)) := by
  rw [h.ratio]
  refine ⟨?_,(p.toWave.zk ht).differentiableAt,p.toWave.Jd ht⟩
  filter_upwards [isOpen_Ioo.mem_nhds ht] with y hy
  exact (p.toWave.zk hy).deriv

theorem instantaneous (h : Ordinary.Aligned a p) (ht : t ∈ Ioo 0 r)
    (hm : ModelDomain t (a.z t) (a.T t)) (m : Datum t (a.z t) (a.T t))
    (ha : 0 < m.c.coeff.a₁)
    (hs : p.toWave.J t = m.wave.J t → Nonempty (Test σ (p.S (p.U t)) (m.wave.S 0))) :
    Nonempty (Cap.Instant a p.toWave.J σ t) := by
  obtain ⟨X,Y,hx,hy,hX,hY,hv⟩ := solution hm
  obtain ⟨h₁,h₂⟩ := hv.self_of_nhds
  let J := Strip.ratioForce ∘ Motion.path X Y
  have he : J t = m.wave.J t := by simp only [J,Function.comp_apply,Motion.path,hx,hy,J_end]
  have h₃ := h₁
  rw [hx,hy] at h₃
  let v : Cap.Frozen a t := ⟨X,Y,hx,hy,h₃,h₂⟩
  have hw : ResponseAt X J t (m.wave.S 0) := by
    refine ⟨?_,h₁.differentiableAt,?_⟩
    · filter_upwards [hv] with y hy
      rw [hy.1.deriv,Strip.velocity_eq]
      rfl
    rw [he,J_end]
    exact J_path m ha hX hY hx hy h₃.deriv (by rw [h₂.deriv,hx,hy])
  exact ⟨⟨v,J,_,_,actual_response h ht,hw,
    hv.mono (fun _ hy => hy.1.deriv.symm),fun h => hs (h.trans he)⟩⟩

end FourCycles.Cubic.Reflected
