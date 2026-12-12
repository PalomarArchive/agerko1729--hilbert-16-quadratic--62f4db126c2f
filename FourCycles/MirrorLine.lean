module

public import FourCycles.AffineEdge
public import FourCycles.CubicReflected
public import FourCycles.JacobiReference

@[expose] public section

/-! # The affine edge of the reflected polynomial models, §8.3 -/

noncomputable section
namespace FourCycles.Cubic.Reflected
open Set Filter Response.Order ModelFlight Closure Ordinary
open scoped Topology
variable {r t μ : ℝ} {p : Profile r}

private theorem exp_mid {x : ℝ} (hx : 0 < x) : 2*(Real.exp x-1) < x*(Real.exp x+1) := by
  let f := fun x : ℝ => (x-1)*Real.exp x+1
  have hf (x : ℝ) : HasDerivAt f (x*Real.exp x) x := by
    apply ((((hasDerivAt_id' x).sub_const 1).mul (Real.hasDerivAt_exp x)).add_const 1).congr_deriv
    ring
  have hi : StrictMonoOn f (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (fun y _ => (hf y).continuousAt.continuousWithinAt)
    rw [interior_Ici]
    intro y hy
    rw [(hf y).deriv]
    exact mul_pos hy (Real.exp_pos y)
  let g := fun x : ℝ => x*(Real.exp x+1)-2*(Real.exp x-1)
  have hg (x : ℝ) : HasDerivAt g (f x) x := by
    apply (((hasDerivAt_id' x).mul ((Real.hasDerivAt_exp x).add_const 1)).sub
      (((Real.hasDerivAt_exp x).sub_const 1).const_mul 2)).congr_deriv
    unfold f
    ring
  have hj : StrictMonoOn g (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (fun y _ => (hg y).continuousAt.continuousWithinAt)
    rw [interior_Ici]
    intro y hy
    rw [(hg y).deriv]
    exact (show 0=f 0 by simp [f]).trans_lt (hi (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy.le) hy)
  exact sub_pos.mp ((show 0=g 0 by simp [g]).trans_lt (hj (mem_Ici.mpr le_rfl) hx.le hx))

theorem quarter_zero (ht : 0 < t) : Jacobi.Reference.quarter.z t < Strip.zZero t := by
  let p := Jacobi.Reference.quarter
  let X := Real.exp (t/2)
  have hX : 0 < X := Real.exp_pos _
  have hp := p.apos ht
  have hn := p.bpos ht
  have hA : p.A t = X-1-t/2 := by simp [p,Jacobi.Reference.A,Jacobi.Reference.E,Jacobi.Reference.C,
    Jacobi.Reference.S,Jacobi.Reference.quarter,X]
  have hB : p.B t = X⁻¹-1+t/2 := by simp [p,Jacobi.Reference.B,Jacobi.Reference.E,Jacobi.Reference.C,
    Jacobi.Reference.S,Jacobi.Reference.quarter,X]
  rw [Strip.zZero_exp]
  change (p.A t-p.B t)/(p.A t+p.B t) < (X-1)/(X+1)
  rw [div_lt_div_iff₀ (add_pos hp hn) (by positivity),hA,hB]
  linarith only [exp_mid (half_pos ht),mul_inv_cancel₀ hX.ne']

theorem constant_zero (h : constant p.toCurve μ) (hu : μ < 1/4) (ht : t ∈ Ioc 0 r) :
    p.z t < Strip.zZero t := by
  let v := Jacobi.Reference.quarter.response r
  have he : constant v (1/4) := by
    intro y hy
    change Jacobi.Reference.quarter.l=1/4
    norm_num [Jacobi.Reference.quarter,Jacobi.Reference.l]
  exact (h.lt he hu ht).trans (quarter_zero ht.1)

structure Line (p : Profile r) (μ : ℝ) : Prop where
  lower : 2/9 < μ
  upper : μ < 1/4
  fixed : constant p.toCurve μ

theorem Line.above (e : Line p μ) (ht : t ∈ Ioc 0 r) : zStar t < p.z t :=
  (Neutral.varying r).toCurve.strict_forward p.toCurve le_rfl ht (by simp)
    (fun _ hs => e.lower.trans_eq (e.fixed _ ⟨hs.1,hs.2.trans_le ht.2⟩).symm)

theorem Line.range (e : Line p μ) (ht : t ∈ Ioc 0 r) : p.z t ∈ Ioo (zStar t) (Strip.zZero t) :=
  ⟨e.above ht,constant_zero e.fixed e.upper ht⟩

theorem Line.take (e : Line p μ) (ht : t ∈ Ioc 0 r) : Line (p.take ht) μ :=
  ⟨e.lower,e.upper,fun s hs => e.fixed s ⟨hs.1,hs.2.trans_le ht.2⟩⟩

theorem Line.strip (e : Line p μ) (ht : t ∈ Ioc 0 r) : p.T t = Strip.Ta t (p.z t) := by
  have h := Strip.reflected_hits ht.1 (e.range ht)
  obtain ⟨m,hm⟩ := Model.affine h.1
  obtain ⟨ν,hν⟩ := Model.constant_input hm
  have hl := (e.take ht).fixed
  have hi := hl.unique (w := m.wave.toCurve) hν m.readings.1.symm ⟨ht.1,le_rfl⟩
  rw [←hi] at hν
  have hv := constant.equal (v := (p.take ht).toVarying) (w := m.varying) hl hν ⟨ht.1,le_rfl⟩
  exact hv.2.trans m.readings.2.1

theorem Line.positive (e : Line p μ) (ht : t ∈ Ioc 0 r) : 0 < p.T t := by
  rw [e.strip ht]
  exact Strip.Ta_pos (Strip.reflected_hits ht.1 (e.range ht)).1

theorem Line.below (e : Line p μ) (ht : t ∈ Ioc 0 r) : p.T t < TStar t := by
  rw [e.strip ht]
  exact Strip.reflected_below ht.1 (e.range ht)

theorem Line.model (e : Line p μ) (ht : t ∈ Ioc 0 r) :
    ∃ m : Datum t (p.z t) (p.T t), m.poly.d=0 ∧ constant m.wave.toCurve μ := by
  have h := (Strip.reflected_hits ht.1 (e.range ht)).1
  rw [←e.strip ht] at h
  obtain ⟨m,hm⟩ := Model.affine h
  obtain ⟨ν,hν⟩ := Model.constant_input hm
  have he := (e.take ht).fixed.unique (w := m.wave.toCurve) hν m.readings.1.symm ⟨ht.1,le_rfl⟩
  exact ⟨m,hm,he.symm ▸ hν⟩

theorem Line.speed (e : Line p μ) (ht : t ∈ Ioc 0 r) :
    Motion.velocity (t,p.z t,p.T t)*p.T t = Slide.A t (p.z t) := by
  obtain ⟨m,hm,_⟩ := e.model ht
  rw [←Model.k_end m]
  exact Slide.affine_rate m hm

theorem Line.rate_lim (e : Line p μ) (hr : 0 < r) :
    Tendsto p.toWave.k (𝓝[<] r) (𝓝 (Motion.velocity (r,p.z r,p.T r))) := by
  obtain ⟨m,hm,hc⟩ := e.model ⟨hr,le_rfl⟩
  have hs : EqOn p.z m.wave.z (Ioo 0 r) := fun x hx =>
    (constant.equal (v := p.toVarying) (w := m.varying) e.fixed hc (Ioo_subset_Ioc_self hx)).1
  have he : m.wave.k =ᶠ[𝓝[<] r] p.toWave.k := by
    filter_upwards [Ioo_mem_nhdsLT hr] with x hx
    have hg : p.z =ᶠ[𝓝 x] m.wave.z := (show ∀ᶠ y in 𝓝 x, y ∈ Ioo 0 r from
      isOpen_Ioo.mem_nhds hx).mono hs
    rw [←(m.wave.zk hx).deriv,←(p.toWave.zk hx).deriv,hg.deriv_eq]
  rw [←Model.k_end m]
  exact (m.wave.k_lim hr (Model.Wc (m.toMatch.affine_signs hm).1)).congr' he

theorem Line.model_deriv (e : Line p μ) (ht : t ∈ Ioo 0 r) :
    deriv p.z t = Motion.velocity (t,p.z t,p.T t) := by
  have h := (e.take (Ioo_subset_Ioc_self ht)).rate_lim ht.1
  have he : (p.take (Ioo_subset_Ioc_self ht)).toWave.k = p.toWave.k :=
    funext (p.toWave.k_take (Ioo_subset_Ioc_self ht))
  rw [he] at h
  exact (p.toWave.zk ht).deriv.trans (tendsto_nhds_unique
    (p.toWave.kd ht).continuousAt.continuousWithinAt h)


theorem Line.inverse (e : Line p μ) (ht : t ∈ Ioc 0 r) :
    Strip.affineInverse (t,p.T t)=p.z t := by
  obtain ⟨hv,he⟩ := Strip.low_spec ht.1 ⟨e.positive ht,e.below ht⟩
  exact (Strip.reflected_graph ht.1).injOn hv (e.range ht) (he.trans (e.strip ht))

theorem Line.middle (e : Line p μ) (ht : t ∈ Ioc 0 r) : (t,p.z t,p.T t) ∈ Cap.middle :=
  ⟨(e.range ht).1,(e.range ht).2,(e.strip ht).trans_lt (Strip.reflected_hits ht.1 (e.range ht)).2⟩

theorem Line.domain (e : Line p μ) (ht : t ∈ Ioc 0 r) : ModelDomain t (p.z t) (p.T t) :=
  ⟨ht.1,Or.inr ⟨e.range ht,(e.strip ht).ge,(e.middle ht).2.2⟩⟩

theorem Line.fitted (e : Line p μ) (ht : t ∈ Ioc 0 r) :
    Cap.R t (p.z t) (p.T t)=Cap.K t (p.z t) (p.T t) := by
  unfold Cap.R Cap.K
  rw [Cap.reflected_middle (e.middle ht),Cap.affine_eq ht.1 ⟨e.positive ht,e.below ht⟩,e.inverse ht]
  change Motion.response (t,p.z t,p.T t) = Motion.response (t,p.z t,Strip.Ta t (p.z t))
  rw [e.strip ht]

variable {M : ℝ → ℝ} {E : ℝ} {a : Arc M E}

theorem Line.band (e : Line p μ) (h : Ordinary.Aligned a p) : Cap.Band a := by
  refine ⟨h.toMeasured,?_,?_⟩
  · rw [h.clock,h.response]
    exact fun _ ht => e.positive ht
  unfold Cap.affineZ
  rw [h.clock,h.ratio,h.response]
  exact fun _ ht => (e.inverse (Ioo_subset_Ioc_self ht)).ge

theorem Line.residual (e : Line p μ) (h : Ordinary.Aligned a p) (ht : t ∈ Ioo 0 (a.τ E)) :
    DifferentiableAt ℝ (a.fitted Cap.R) t ∧ a.residual Cap.R t=0 := by
  have hx : t ∈ Ioo 0 r := ⟨ht.1,ht.2.trans_eq h.clock⟩
  have hd : ModelDomain t (a.z t) (a.T t) := by
    rw [h.ratio,h.response]
    exact e.domain (Ioo_subset_Ioc_self hx)
  obtain ⟨m,hm⟩ := hd.polynomial
  have hv := Motion.moving (X := a.z) (Y := a.T) (t := t) m
    (h.az t ht).differentiableAt (h.aT t ht).differentiableAt
  change HasDerivAt (Motion.response ∘ Cap.data a)
    (Motion.rate (t,a.z t,a.T t) m (deriv a.z t) (deriv a.T t)) t at hv
  have hk : deriv a.z t = Motion.velocity (t,a.z t,a.T t) := by
    rw [h.ratio,h.response]
    exact e.model_deriv hx
  rw [(h.first t ht).deriv,Motion.regular_rate m _ hm.ne',hk,sub_self,mul_zero,add_zero] at hv
  have he : a.fitted Cap.R =ᶠ[𝓝 t] Motion.response ∘ Cap.data a := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    change Cap.reflected (y,a.z y,a.T y) = Motion.response (y,a.z y,a.T y)
    rw [h.ratio,h.response]
    exact Cap.reflected_middle (e.middle (Ioo_subset_Ioc_self hy))
  refine ⟨(hv.congr_of_eventuallyEq he).differentiableAt,?_⟩
  rw [Arc.residual,(hv.congr_of_eventuallyEq he).deriv,he.eq_of_nhds]
  exact sub_self _

theorem Line.side (e : Line p μ) (h : Ordinary.Actual a p) : Side a Cap.R 1 := by
  have hv := e.band h.toAligned
  have he : EqOn (a.gap Cap.R 1) (a.gap Cap.K 1) (Ioc 0 (a.τ E)) := by
    intro t ht
    unfold Arc.gap Arc.fitted
    rw [h.ratio,h.response,e.fitted ⟨ht.1,ht.2.trans_eq h.clock⟩]
  obtain ⟨_,hu⟩ := h.turn
  refine ⟨(h.toMeasured.ordinary_cont hv.positive).congr he,?_,?_⟩
  · obtain ⟨c,hc⟩ := hu.initial (σ := 1) hv
    refine ⟨c,?_⟩
    filter_upwards [hc,Ioo_mem_nhdsGT a.duration_pos] with t ht hx
    rw [he (Ioo_subset_Ioc_self hx)]
    exact ht
  intro l b hl _ hb
  refine ⟨∅,fun t ht _ => ?_⟩
  obtain ⟨hf,hr⟩ := e.residual h.toAligned ⟨hl.trans ht.1,ht.2.trans hb⟩
  exact ⟨hf,by rw [hr,mul_zero]⟩

theorem line_side (h : Ordinary.Actual a p) (e : Line p μ) : Side a Cap.R 1 :=
  e.side h

end FourCycles.Cubic.Reflected
