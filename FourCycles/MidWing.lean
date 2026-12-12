module

public import FourCycles.MidNormal
public import FourCycles.SaddleFolding
public import FourCycles.SourcePole
public import FourCycles.MiddleForce

@[expose] public section

/-! # The regular interior wing and its unbounded height (§8.3) -/
open Set Filter
open scoped Topology
noncomputable section
namespace FourCycles.Saddle.Middle
variable {p : Params} {x : ℝ}

theorem Range.unbounded (h : Range p) (t : ℝ) :
    ∃ y, 0 < y ∧ y < p.A ∧ t < height p y := by
  let K₀ := fun x => -x^2/p.k+(1-p.A)*x/p.q-p.A/(1+p.q)
  have ha := h.A
  have hq := h.q
  have hc : ContinuousAt (fun x => K₀ x+(|t-F p p.A|+1)*x^2) 0 := by unfold K₀;fun_prop
  have hv : K₀ 0+(|t-F p p.A|+1)*0^2 < 0 := by
    simp only [K₀,zero_pow (by decide : 2 ≠ 0),neg_zero,zero_div,mul_zero,add_zero,zero_sub,neg_lt_zero]
    positivity
  obtain ⟨y,hy,hb,hd⟩ := ((show ∀ᶠ y in 𝓝[>] (0:ℝ), 0 < y from self_mem_nhdsWithin).and
    (((eventually_lt_nhds (lt_min ha zero_lt_one)).and (hc.eventually_lt continuousAt_const hv)).filter_mono
      nhdsWithin_le_nhds)).exists
  have he : K₀ y=y^2*K p y := by
    unfold K₀ K
    field_simp [h.k.ne]
  rw [he] at hd
  have hf : K p y < -(|t-F p p.A|+1) :=
    (mul_lt_mul_iff_right₀ (sq_pos_of_pos hy)).mp (by linarith only [hd])
  have hg : 1 ≤ S p y := by
    simpa only [S,Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hy (lt_min_iff.mp hb).2.le h.k.le
  refine ⟨y,hy,(lt_min_iff.mp hb).1,?_⟩
  rw [height,ite_eq_right h.index,add_zero]
  change t < F p p.A-S p y*K p y
  have hn : K p y ≤ 0 := by linarith only [hf,abs_nonneg (t-F p p.A)]
  linarith only [mul_le_mul_of_nonpos_right hg hn,le_abs_self (t-F p p.A),hf]

theorem Range.all_left (h : Range p) (hx : 0 < x) :
    0 < left p x ∧ left p x < p.A ∧ height p (left p x)=x ∧
      HasDerivAt (left p) (heightD p (left p x))⁻¹ x := by
  obtain ⟨y,hy,ha,hv⟩ := h.unbounded x
  obtain ⟨hh,hr⟩ := left_spec p h.reg hy ha ⟨hx,hv.le⟩
  exact ⟨hy.trans_le hh,hr⟩

theorem low_y (p : Params) (x : ℝ) : (Measure.lower p).y x=p.A-x := by
  change p.A+(-1)*x=_
  ring

theorem low_deriv (p : Params) (x : ℝ) : HasDerivAt (Measure.lower p).y (-1) x := by
  rw [funext (low_y p)]
  exact (hasDerivAt_id' x).const_sub _

theorem Range.drag (h : Range p) (hx : x < p.A) :
    (Measure.lower p).a x = -heightD p ((Measure.lower p).y x) := by
  have hy : 0 < (Measure.lower p).y x := by rw [low_y];exact sub_pos.mpr hx
  rw [Response.Side.a,Measure.weight rfl hy,Perko.Chart.back_damping,chart_damping p hy h.reg.2.2.2]
  change -(-1)*_ * _ / _=_
  unfold heightD Params.h
  ring

theorem Range.pull (h : Range p) (hx : x ∈ Ioo 0 p.A) :
    -(Measure.lower p).b x/(Measure.lower p).a x=W p ((Measure.lower p).y x) := by
  have hy : 0 < (Measure.lower p).y x := by rw [low_y];exact sub_pos.mpr hx.2
  have hm : (Measure.lower p).y x < p.A := by rw [low_y];exact sub_lt_self _ hx.1
  have hS := S_pos p hy
  have hn := (sub_neg.mpr hm).ne
  rw [h.drag hx.2,Response.Side.b,Measure.weight rfl hy,Perko.Chart.back_force,chart_R]
  change -((-1)*_ * _ / _) / _ = _
  unfold W heightD
  field_simp

theorem Gate.increase (h : Gate p) : StrictMonoOn
    (fun x => -(Measure.lower p).b x/(Measure.lower p).a x-p.γ*height p ((Measure.lower p).y x)) (Ioo 0 p.A) := by
  let j := fun y => W p y-p.γ*height p y
  have hd (y : ℝ) (hy : y ∈ Ioo 0 p.A) : HasDerivAt j ((slope p y-p.γ)*heightD p y) y := by
    rw [sub_mul]
    exact (W_deriv_all p h.reg h.toRange.index hy.1 hy.2.ne).sub
      ((height_derivative p h.reg hy.1).const_mul p.γ)
  have ha : StrictAntiOn j (Ioo 0 p.A) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo _ _) (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
    rw [interior_Ioo]
    intro y hy
    rw [(hd y hy).deriv]
    exact mul_neg_of_pos_of_neg (sub_pos.mpr (h.left_high hy.1 hy.2)) (heightD_left p hy.1 hy.2)
  intro x hx y hy hxy
  simp only [h.toRange.pull hx,h.toRange.pull hy,low_y]
  exact ha ⟨sub_pos.mpr hy.2,sub_lt_self _ hy.1⟩ ⟨sub_pos.mpr hx.2,sub_lt_self _ hx.1⟩ (sub_lt_sub_left hxy _)

def Gate.wing (h : Gate p) : Shooting.Wing where
  a := (Measure.lower p).a
  b := (Measure.lower p).b
  G := height p ∘ (Measure.lower p).y
  γ := p.γ
  L := p.A
  rate := lt_trans (by norm_num) h.toRange.gamma
  pos x hx := by
    rw [h.toRange.drag hx.2,low_y,neg_pos]
    exact heightD_left p (sub_pos.mpr hx.2) (sub_lt_self _ hx.1)
  smoothA x hx := (Measure.lower p).smooth_a (by rw [low_y];exact sub_pos.mpr hx.2)
  smoothB x hx := (Measure.lower p).smooth_b (by rw [low_y];exact sub_pos.mpr hx.2)
  smoothG x hx := by
    have hy : 0 < (Measure.lower p).y x := by rw [low_y]; exact sub_pos.mpr hx.2
    have hh : AnalyticAt ℝ (Measure.lower p).y x := by unfold Response.Side.y;fun_prop
    exact ((Source.analytic_height h.reg h.toRange.q hy).comp hh).contDiffAt
  slope x hx := by
    have hy : 0 < (Measure.lower p).y x := by rw [low_y]; exact sub_pos.mpr hx.2
    rw [h.toRange.drag hx.2]
    simpa only [mul_neg_one] using (height_derivative p h.reg hy).comp x (low_deriv p x)
  origin := by rw [Function.comp_apply,low_y,sub_zero,height_zero]
  unbounded t := by
    obtain ⟨y,hy,ha,ht⟩ := h.toRange.unbounded t
    refine ⟨p.A-y,⟨sub_pos.mpr ha,sub_lt_self _ hy⟩,?_⟩
    simpa only [Function.comp_apply,low_y,sub_sub_cancel] using ht
  increase := h.increase

end FourCycles.Saddle.Middle
