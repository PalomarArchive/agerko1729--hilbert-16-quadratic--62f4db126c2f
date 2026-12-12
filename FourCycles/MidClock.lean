module

public import FourCycles.MidWing
public import FourCycles.MidJet

@[expose] public section

/-! # The height differential operator in the bounded middle coordinate -/
open Set Filter
open scoped Topology
noncomputable section
namespace FourCycles.Saddle.Middle
variable {p : Params} {x y : ℝ}

def rate (p : Params) (y : ℝ) := y^3/((1+y)^3*S p y*(y-p.A))

theorem rate_eq (hy : 0 < y) (he : y ≠ p.A) :
    1/(1+y)^2*(heightD p y)⁻¹=rate p y := by
  have := (S_pos p hy).ne'
  unfold rate heightD
  field_simp

theorem rate_d (hy : 0 < y) (he : y ≠ p.A) :
    HasDerivAt (rate p) (rate p y*((3-p.k)/y-3/(1+y)-1/(y-p.A))) y := by
  have hs := S_pos p hy
  have hn := sub_ne_zero.mpr he
  have hb : (1+y)^3*S p y*(y-p.A) ≠ 0 := mul_ne_zero (by positivity) hn
  have h := hasDerivAt_id' y
  convert! (h.pow 3).div ((((h.const_add 1).pow 3).mul (S_deriv p hy)).mul (h.sub_const p.A)) hb using 1
  unfold rate Sd
  simp only [Pi.pow_apply,Pi.mul_apply]
  field_simp
  ring

theorem Gate.log_rate (h : Gate p) (hy : 0 < y) (he : y ≠ p.A) :
    (3-p.k)/y-3/(1+y)-1/(y-p.A)=h.model.L (z y)/(1+y)^2 := by
  have ha := h.toRange.A
  have hz : 1-z y=1/(1+y) := by unfold z;field_simp;ring
  have hh : z y-p.p=(y-p.A)/((1+y)*(1+p.A)) := by unfold z Params.p;field_simp;ring
  change _ = ((4-(h.w.b+h.w.c)/(1-z y))/(z y)-1/(z y-p.p))/(1+y)^2
  rw [hz,hh,h.w.sum]
  unfold z
  field_simp
  ring

/-- Data for either inverse height branch at a regular row. -/
structure Reading (p : Params) (Y : ℝ → ℝ) (x : ℝ) : Prop where
  pos : 0 < Y x
  apart : Y x ≠ p.A
  smooth : ContDiffAt ℝ 2 Y x
  diff : ∀ᶠ t in 𝓝 x, HasDerivAt Y (heightD p (Y t))⁻¹ t

theorem Range.read_left (h : Range p) (hx : 0 < x) : Reading p (left p) x := by
  obtain ⟨hy,ha,he,hd⟩ := h.all_left hx
  refine ⟨hy,ha.ne,?_,(eventually_gt_nhds hx).mono fun _ ht => (h.all_left ht).2.2.2⟩
  exact inverse_smooth (left p) (fun t ht => by
    obtain ⟨hu,hv,_,hd⟩ := h.all_left ht
    exact ⟨hu,(heightD_left p hu hv).ne,hd⟩) 2 hx

theorem Range.read_right (h : Range p) (hy : p.A < y) (hx : x ∈ Ioc 0 (height p y)) :
    Reading p (right p) x := by
  obtain ⟨ha,_,he,hd⟩ := right_spec p h.reg hy hx
  have hi := h.A.trans ha
  have hz := (height_derivative p h.reg hi).deriv.trans_ne (heightD_right p hi ha).ne'
  have hm : AnalyticAt ℝ (right p) x := by
    rw [←he,←analyticAt_comp_iff_of_deriv_ne_zero (Source.analytic_height h.reg h.q hi) hz]
    apply analyticAt_id.congr
    filter_upwards [eventually_gt_nhds ha] with t ht
    exact (right_inv p h.reg ht.le).symm
  refine ⟨hi,ha.ne',hm.contDiffAt,?_⟩
  obtain ⟨u,hu⟩ := exists_gt y
  have hu' := hy.trans hu
  have hh := hx.2.trans_lt (height_mono p h.reg hy.le hu'.le hu)
  filter_upwards [Ioo_mem_nhds hx.1 hh] with t ht
  exact (right_spec p h.reg hu' ⟨ht.1,ht.2.le⟩).2.2.2

namespace Reading
variable {Y : ℝ → ℝ} (v : Reading p Y x)
include v

theorem regular : ContDiffAt ℝ 2 (z ∘ Y) x := by
  have h := v.pos
  have hh : ContDiffAt ℝ 2 z (Y x) := by unfold z;fun_prop (disch := positivity)
  exact hh.comp x v.smooth

theorem near : ∀ᶠ t in 𝓝 x, 0 < Y t ∧ Y t ≠ p.A :=
  (continuousAt_const.eventually_lt v.smooth.continuousAt v.pos).and
    (v.smooth.continuousAt.eventually_ne v.apart)

theorem first : ∀ᶠ t in 𝓝 x, HasDerivAt (z ∘ Y) (rate p (Y t)) t := by
  filter_upwards [v.near,v.diff] with t ht hd
  rw [←rate_eq ht.1 ht.2]
  exact (z_deriv ht.1).comp t hd

theorem second (h : Gate p) :
    iteratedDeriv 2 (z ∘ Y) x=h.model.L (z (Y x))*(rate p (Y x))^2 := by
  apply second_eq v.first
  have hd := (rate_d v.pos v.apart).comp x v.diff.self_of_nhds
  rw [h.log_rate v.pos v.apart] at hd
  convert! hd using 1
  rw [← rate_eq v.pos v.apart]
  ring

omit v in
theorem affine (g : ℝ → ℝ) (a b x : ℝ) (hs : ContDiffAt ℝ 2 g x) :
    iteratedDeriv 2 (fun t => a+b*g t) x=b*iteratedDeriv 2 g x := by
  have he : HasDerivAt (fun t : ℝ => a+b*t) b (g x) := by
    simpa only [mul_one] using ((hasDerivAt_id' (g x)).const_mul b).const_add a
  have hu : iteratedDeriv 2 (fun t : ℝ => a+b*t) (g x)=0 := by
    apply second_eq _ (hasDerivAt_const (g x) b)
    exact Eventually.of_forall (fun t => by
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul b).const_add a)
  rw [show (fun t => a+b*g t)=(fun t => a+b*t) ∘ g from rfl,
    iteratedDeriv_comp_two (by fun_prop) hs,hu,he.deriv]
  ring

/-- Jets for an affine multiple of the slope in the height variable. -/
theorem jet (h : Gate p) {k : ℝ → ℝ} {b : ℝ}
    (he : k =ᶠ[𝓝 x] fun t => p.γ+b*h.model.F (z (Y t)))
    (hs : ContDiffAt ℝ 2 h.model.F (z (Y x))) :
    ContDiffAt ℝ 2 k x ∧
    deriv k x = b*deriv h.model.F (z (Y x))*rate p (Y x) ∧
    iteratedDeriv 2 k x = b*bend (h.model.L (z (Y x))) h.model.F (z (Y x))*(rate p (Y x))^2 := by
  let g := h.model.F ∘ (z ∘ Y)
  change k =ᶠ[𝓝 x] (fun t => p.γ+b*g t) at he
  have hg : ContDiffAt ℝ 2 g x := hs.comp x v.regular
  have hu := v.first.self_of_nhds
  have hd := (hs.differentiableAt (by norm_num)).hasDerivAt.comp x hu
  change HasDerivAt g _ _ at hd
  refine ⟨(contDiffAt_const.add (contDiffAt_const.mul hg)).congr_of_eventuallyEq he,?_,?_⟩
  · rw [he.deriv_eq,((hd.const_mul b).const_add p.γ).deriv];ring
  rw [he.iteratedDeriv_eq 2,affine _ _ _ _ hg]
  unfold g
  change ContDiffAt ℝ 2 h.model.F ((z ∘ Y) x) at hs
  rw [iteratedDeriv_comp_two hs v.regular,hu.deriv,v.second h,Function.comp_apply]
  unfold bend
  ring

end Reading
end FourCycles.Saddle.Middle
