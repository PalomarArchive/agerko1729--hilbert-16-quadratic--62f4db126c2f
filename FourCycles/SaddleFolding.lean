module

public import FourCycles.Folding
public import FourCycles.BackChart
public import FourCycles.WeakLines

@[expose] public section

/-! # Folding the saddle flights in the physical chart -/

namespace FourCycles.Saddle.Measure
open Set Filter
open scoped Topology
noncomputable section

variable {p : Params} {M τ : ℝ → ℝ} {E h : ℝ}

abbrev upper (p : Params) := Response.upperSide (chart p).back p.A
abbrev lower (p : Params) := Response.lowerSide (chart p).back p.A

variable {s : Response.Side (chart p).back} (d : s.Data M τ E h)
  (hp : p.saddleRange) (hk : s.k = 1)

include hk in
theorem weight {y : ℝ} (hy : 0 < y) : s.weight y = S p y/y := by
  rw [Response.Side.weight,hk,one_mul,S,Real.rpow_def_of_pos hy]
  change Real.exp (-p.q*Real.log y) = Real.exp (Real.log y*p.k)/y
  rw [show Real.log y*p.k = (-p.q*Real.log y)+Real.log y by unfold Params.k; ring,
    Real.exp_add,Real.exp_log hy,mul_div_cancel_right₀ _ hy.ne']

include hp hk

theorem drag {x : ℝ} (hy : 0 < s.y x) : d.v.a x = heightD p (s.y x)*s.e := by
  rw [d.drag,Response.Side.a,weight hk hy,Perko.Chart.back_damping,chart_damping p hy hp.2.2.2]
  unfold heightD Params.h
  ring

theorem force {x : ℝ} (hy : 0 < s.y x) (he : s.y x ≠ p.A) : d.v.force x = W p (s.y x) := by
  have hS := S_pos p hy
  have hn := sub_ne_zero.mpr he
  have ha : s.e ≠ 0 := by intro h; have hu := s.unit; rw [h] at hu; norm_num at hu
  rw [Response.Traversal.force,drag d hp hk hy,d.force,Response.Side.b,weight hk hy,
    Perko.Chart.back_force,chart_R]
  unfold W heightD
  field_simp

theorem hd {x : ℝ} (hy : 0 < s.y x) : HasDerivAt (height p ∘ s.y) (d.v.a x) x := by
  rw [drag d hp hk hy]
  have hf : HasDerivAt s.y s.e x := by
    simpa only [mul_one] using! ((hasDerivAt_id x).const_mul s.e).const_add s.m
  exact (height_derivative p hp hy).comp x hf

omit hp hk

theorem high_top (d : (upper p).Data M τ E h) : p.A < (upper p).y d.v.h := by
  change p.A < p.A+1*d.v.h
  linarith [d.v.pos]

theorem low_top (d : (lower p).Data M τ E h) : (lower p).y d.v.h < p.A := by
  change p.A+(-1)*d.v.h < p.A
  linarith [d.v.pos]

theorem high_row (d : (upper p).Data M τ E h) {x : ℝ} (hx : x ∈ Ioc 0 d.v.h) :
    p.A < (upper p).y x := by
  change p.A < p.A+1*x
  linarith [hx.1]

theorem low_row (d : (lower p).Data M τ E h) (hlo : 0 < (lower p).y d.v.h)
    {x : ℝ} (hx : x ∈ Ioc 0 d.v.h) : (lower p).y x ∈ Ioo 0 p.A := by
  change 0 < p.A+(-1)*d.v.h at hlo
  change 0 < p.A+(-1)*x ∧ p.A+(-1)*x < p.A
  constructor <;> linarith [hx.1,hx.2]

def outer (d : (upper p).Data M τ E h) (hp : p.saddleRange) (hq : p.q ≠ -1) :
    d.v.Folding where
  H := height p ∘ (upper p).y
  W := W p ∘ right p
  S := slope p ∘ right p
  origin := by simp [Response.Side.y,upper,Response.upperSide,height_zero]
  height x hx := by
    apply hd d hp rfl
    change 0 < p.A+1*x
    linarith [hp.1,hx.1]
  folded x hx := by
    have hy := high_row d (Ioo_subset_Ioc_self hx)
    simp only [Function.comp_apply,right_inv p hp hy.le]
    exact force d hp rfl (hp.1.trans hy) hy.ne'
  slope u hu := by
    obtain ⟨hy,_,_,hd⟩ := right_spec p hp (high_top d) hu
    have h := hp.1.trans hy
    simpa only [Function.comp_apply,mul_assoc,mul_inv_cancel₀ (heightD_ne p h hy.ne'),mul_one]
      using (W_deriv_all p hp hq h hy.ne').comp u hd

def inner (d : (lower p).Data M τ E h) (hp : p.saddleRange) (hq : p.q ≠ -1)
    (hlo : 0 < (lower p).y d.v.h) : d.v.Folding where
  H := height p ∘ (lower p).y
  W := W p ∘ left p
  S := slope p ∘ left p
  origin := by simp [Response.Side.y,lower,Response.lowerSide,height_zero]
  height x hx := by
    apply hd d hp rfl
    change 0 < p.A+(-1)*d.v.h at hlo
    change 0 < p.A+(-1)*x
    linarith [hx.2]
  folded x hx := by
    obtain ⟨hy,hl⟩ := low_row d hlo (Ioo_subset_Ioc_self hx)
    simp only [Function.comp_apply,left_inv p hp hy hl.le]
    exact force d hp rfl hy hl.ne
  slope u hu := by
    obtain ⟨hy,hl,_,hd⟩ := left_spec p hp hlo (low_top d) hu
    have h := hlo.trans_le hy
    simpa only [Function.comp_apply,mul_assoc,mul_inv_cancel₀ (heightD_ne p h hl.ne),mul_one]
      using (W_deriv_all p hp hq h hl.ne).comp u hd

/-- Continuous continuation in the row variable at zero trace. -/
def base (p : Params) (y : ℝ) := -p.γ*F p y-p.θ*S p y+p.β*J p y

theorem base_c (hp : p.saddleRange) (hq : p.q ≠ -1) : ContinuousAt (base p) p.A :=
  (((F_deriv_regular p hp.2.1 hp.2.2.1 (by intro h; apply hq; linarith)
    hp.1).continuousAt.const_mul _).sub ((S_deriv p hp.1).continuousAt.const_mul _)).add
      ((J_deriv p hp.1).continuousAt.const_mul _)

theorem base_eq (hp : p.saddleRange) (hq : p.q ≠ -1) (hz : p.α = 0)
    {y : ℝ} (hy : 0 < y) (ha : y ≠ p.A) : W p y = base p y := by
  rw [force_regular p hp.1 hp.2.1 hp.2.2.1 (by intro h; apply hq; linarith)
    hp.2.2.2 hy ha,hz,zero_mul,add_zero]
  rfl

private theorem last {f : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hc : ContinuousOn f (Icc 0 r)) : Tendsto f (𝓝[<] r) (𝓝 (f r)) :=
  (hc r ⟨hr.le,le_rfl⟩).tendsto.mono_left (nhdsWithin_le_of_mem
    (Filter.mem_of_superset (Ioo_mem_nhdsLT hr) Ioo_subset_Icc_self))

theorem row_lim (hm : s.m = p.A) : Tendsto d.y (𝓝[<] (τ E)) (𝓝 p.A) := by
  have hc : Continuous s.y := by unfold Response.Side.y; fun_prop
  have hh := last d.v.duration_pos (hc.comp_continuousOn d.v.X_cont)
  simpa only [Function.comp_apply,d.v.Xstart,Response.Side.y,mul_zero,add_zero,hm] using! hh

def sigma (p : Params) (E H : ℝ) := base p p.A * (Real.sqrt (2*E)+Real.sqrt (2*H)) /
  (4*(Real.sqrt (2*E)*Real.sqrt (2*H)))

include hp hk in
theorem sigma_lim (hm : s.m = p.A) (hq : p.q ≠ -1) (hz : p.α = 0)
    (hy : ∀ x ∈ Ioo 0 d.v.h, 0 < s.y x ∧ s.y x ≠ p.A) :
    Tendsto d.v.σ (𝓝[<] (τ E)) (𝓝 (sigma p E (M E))) := by
  have hv : Tendsto (d.v.force ∘ d.v.X) (𝓝[<] (τ E)) (𝓝 (base p p.A)) := by
    apply ((base_c hp hq).tendsto.comp (row_lim d hm)).congr'
    filter_upwards [Ioo_mem_nhdsLT d.v.duration_pos] with t ht
    obtain ⟨ha,hb⟩ := hy _ (d.v.X_interior ht)
    exact ((force d hp hk ha hb).trans (base_eq hp hq hz ha hb)).symm
  have hi := last d.v.duration_pos d.v.speed_cont.1
  have ho := last d.v.duration_pos d.v.speed_cont.2
  obtain ⟨hn,he⟩ := d.v.velocities (right_mem_Ioc.mpr d.v.duration_pos)
  have he' := hn.trans he
  unfold sigma
  rw [←d.v.speed_start.1,←d.v.speed_start.2]
  exact (hv.mul (hi.add ho)).div ((tendsto_const_nhds.mul (hi.mul ho))) (by positivity)

end
end FourCycles.Saddle.Measure
