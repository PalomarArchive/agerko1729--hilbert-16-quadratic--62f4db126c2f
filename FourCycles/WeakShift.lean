module

public import FourCycles.WeakShape
public import FourCycles.WeakThree
public import FourCycles.SectionLimit

@[expose] public section

/-! # A weak competitor becomes admissible by decreasing the constant term -/

namespace FourCycles.Confinement
open Set Filter
open scoped Topology
noncomputable section

def lower (p : Params) (t : ℝ) : Params := {p with j := p.j + t}
theorem lower_eq (p : Params) (t : ℝ) : p.vary (0,t) = lower p t := by
  simp [lower,Params.vary]

@[simp] theorem lower_0 (p : Params) : lower p 0 = p := by simp [lower]

theorem lower_R (p : Params) (t y : ℝ) : (lower p t).R y = p.R y + t := by
  unfold lower Params.R Params.xNull
  ring

theorem lower_α (p : Params) (t : ℝ) : (lower p t).α = p.α - t/(1+p.A) := by
  unfold Params.α
  rw [lower_R]
  change -(p.R p.A+t)/(1+p.A) = _
  ring

theorem lower_β (p : Params) (t : ℝ) : (lower p t).β = p.β + t/(1+p.A) := by
  unfold Params.β
  rw [lower_R]
  change (p.R (-1)+t)/(1+p.A) = _
  ring

variable {p : Params} (A : Outer p)

theorem Outer.weak_shape (A : Outer p) (hz : p.α = 0) : ∃ w : Saddle.Shape p, Saddle.CubicWeak w :=
  Saddle.cubic_weak A.bounds hz (A.weak_ratio hz) A.flight.choose

theorem Outer.lower_adm (A : Outer p) (hz : p.α = 0) :
    ∀ᶠ t in 𝓝[<] (0:ℝ), (lower p t).admissible := by
  obtain ⟨w,hw⟩ := A.weak_shape hz
  have hA := A.pos.1.trans_le A.pos.2
  have hb : Continuous (fun t => (lower p t).β) := by simp_rw [lower_β]; fun_prop
  have hβ := A.bounds.angular.2.2.2.trans A.bounds.β_gt
  have hr : ContinuousAt (fun t => p.θ/(lower p t).β) 0 :=
    continuousAt_const.div hb.continuousAt (by simpa using hβ.ne')
  have he : ∀ᶠ t in 𝓝 (0:ℝ), p.θ < (lower p t).β ∧ p.f p.p < p.θ/(lower p t).β :=
    (continuousAt_const.eventually_lt hb.continuousAt (by simpa using A.bounds.β_gt)).and
      (continuousAt_const.eventually_lt hr (by simpa using A.weak_ratio hz))
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t he ht
  refine ⟨hA,A.bounds.angular,?_,he.1,hw.star,he.2⟩
  rw [lower_α,hz,zero_sub]
  exact neg_pos.mpr (div_neg_of_neg_of_pos ht (by linarith))

def lowerData (p : Params) (a : Plane → Plane) (t : ℝ) : Flow.Data :=
  (Flow.coefficients (lower p t).field,a (0,t))

theorem lower_lim {a : Plane → Plane} (ha : ContinuousAt a 0) :
    Tendsto (lowerData p a) (𝓝 (0:ℝ)) (𝓝 (Flow.coefficients p.field,a 0)) := by
  have hf : ContinuousAt (fun u => (Flow.coefficients (p.vary u).field,a u)) 0 :=
    (analytic_vary p).continuous.continuousAt.prodMk ha
  have ht : Tendsto (fun t : ℝ => ((0:ℝ),t)) (𝓝 0) (𝓝 (0:Plane)) :=
    continuousAt_const.prodMk continuousAt_id
  have hh := hf.tendsto.comp ht
  simp only [Function.comp_def,lower_eq,Params.vary_zero] at hh
  exact hh

theorem Outer.lower_sink (A : Outer p) (hz : p.α = 0) {a : Plane → Plane}
    (ha₀ : a 0 = A.b) (ha : AnalyticAt ℝ a 0)
    (he : ∀ᶠ u in 𝓝 (0:Plane), (p.vary u).field.eval (a u) = 0) :
    ∀ᶠ t in 𝓝[<] (0:ℝ), (lower p t).field.attractingFocus (a (0,t)) ∧ 0 < (a (0,t)).2 := by
  have ht : Tendsto (fun t : ℝ => ((0:ℝ),t)) (𝓝 0) (𝓝 (0:Plane)) :=
    continuousAt_const.prodMk continuousAt_id
  have hm : Tendsto (lowerData p a) (𝓝 (0:ℝ)) (𝓝 (Flow.coefficients p.field,A.b)) :=
    ha₀ ▸ lower_lim ha.continuousAt
  have hc : Continuous (fun w : Flow.Data => (Flow.field w.1).trace w.2 ^ 2 -
      4*(Flow.field w.1).det w.2) := by
    unfold Flow.field Field.trace Field.det Poly.dx Poly.dy
    fun_prop
  have hd := hm.eventually (hc.continuousAt.eventually_lt continuousAt_const (sub_neg.mpr A.good.2))
  have heq := ht.eventually he
  simp only [lower_eq] at heq
  have hA := A.pos.1.trans_le A.pos.2
  have hAy : A.b.2 = p.A := congrArg Prod.snd (A.weak_data hz).1
  have hR := (equilibrium_form p A.bounds.bounds A.pos.1.le A.good.1).2.2
  have hs := (slope_deriv p A.pos.1.ne').deriv.trans_lt
    (slope_neg p A.bounds.bounds A.pos.1 (.inl A.pos.2))
  have hy := hm.snd_nhds.snd_nhds
  have hsig := hy.eventually (eventually_nhdsWithin_sign_eq_of_deriv_neg hs hR)
  filter_upwards [heq.filter_mono nhdsWithin_le_nhds,hd.filter_mono nhdsWithin_le_nhds,
    (hy.eventually (Ioi_mem_nhds A.pos.1)).filter_mono nhdsWithin_le_nhds,
    hsig.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t heq hd hp hsign ht
  let q := lower p t
  let z := a (0,t)
  change q.field.eval z = 0 at heq
  change 0 < z.2 at hp
  have he : z = (q.xNull z.2,z.2) := by
    have hh := congrArg Prod.snd heq
    rw [Params.field_eval] at hh
    refine Prod.ext ?_ rfl
    rw [Params.xNull_eq,eq_div_iff hp.ne']
    simp only [Params.t,div_eq_mul_inv,Prod.snd_zero] at hh ⊢
    linarith only [hh]
  have hzero : q.R z.2 = 0 := by
    have hh := heq
    rw [he,q.field_nullcline hp.ne'] at hh
    exact congrArg Prod.fst hh
  have hpos : 0 < p.R z.2 := by
    rw [lower_R] at hzero
    change t < 0 at ht
    linarith
  have hbound : z.2 < p.A := by
    change SignType.sign (p.R z.2) = SignType.sign (A.b.2-z.2) at hsign
    rwa [hAy,sign_pos hpos,eq_comm,sign_eq_one_iff,sub_pos] at hsign
  refine ⟨⟨⟨heq,sub_neg.mp hd⟩,?_⟩,hp⟩
  change q.field.trace z < 0
  rw [he,q.trace_nullcline hp.ne' (show 1+2*p.q ≠ 0 by linarith [A.bounds.angular.1])]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hbound) (by linarith)) hp


end
end FourCycles.Confinement
