module

public import FourCycles.JacobiBand

@[expose] public section

/-!
# Concavity of the inverse power of the exterior deficit

The proof uses the same three positive summands as in the
Jacobi test. The inequality `5 f'^2 ≤ 3 f f''` in height
reduces to a polynomial test on each summand.
-/

noncomputable section
namespace FourCycles.Jacobi
open Set Filter
open scoped Topology BigOperators

namespace Profiles
namespace Packed

def base (d : Data P) (i : Form) : P :=
  match i with
  | .cubic => (d.D*d.R-2*d.J)*d.X+d.J*d.x
  | .first => d.x
  | .third => d.x*(d.k*d.M^2*d.X^2-d.k*d.M*(d.H*d.R+d.M+d.J)*d.x*d.X+
    (d.C*d.R^2+d.k*d.J*(d.H*d.R+d.M))*d.x^2)

def check (s : Side) (i : Form) : P :=
  let d := chart s (.var 0) (.var 1) (.var 2)
  let a := row s i
  3*a.A*base d i - 5*d.x*(d.M*d.X-d.J*d.x)*a.Q^2

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
theorem check_sound (s : Side) (i : Form) : Packing.Poly.Test 140 (check s i) := by
  cases s <;> cases i <;> decide +kernel

end Packed

namespace Data

def base (d : Data ℝ) (i : Form) : ℝ :=
  match i with
  | .cubic => (d.D*d.R-2*d.J)*d.X+d.J*d.x
  | .first => d.x
  | .third => d.x*(d.k*d.M^2*d.X^2-d.k*d.M*(d.H*d.R+d.M+d.J)*d.x*d.X+
    (d.C*d.R^2+d.k*d.J*(d.H*d.R+d.M))*d.x^2)

def Good (d : Data ℝ) (i : Form) : Prop :=
  5*d.x*d.n*(d.h i).Q^2 ≤ 3*d.A (d.h i)*d.base i

variable (d : Data ℝ) (i : Form)

theorem rescale_base (r z : ℝ) : (d.rescale r z).base i = factor r z i*d.base i := by
  cases i <;> simp only [base,rescale,factor] <;> ring

theorem rescale_good {r z : ℝ} (hr : 0 < r) (hz : 0 < z) (he : d.Good i) :
    (d.rescale r z).Good i := by
  let c := factor r z i
  let a := d.rescale r z
  have hh := d.rescale_values r z i hz.ne'
  have hq : (a.h i).Q = c*(d.h i).Q := congrArg Values.Q hh
  have ha : a.A (a.h i) = r*z^2*c*d.A (d.h i) := congrArg Values.A hh
  have hb : a.base i = c*d.base i := d.rescale_base i r z
  have hn : a.n = r*z*d.n := by simp only [n,a,rescale]; ring
  change 5*a.x*a.n*(a.h i).Q^2 ≤ 3*a.A (a.h i)*a.base i
  rw [ha,hb,hq,hn,show a.x = z*d.x by rfl]
  have hc : 0 ≤ r*z^2*c^2 := by positivity
  unfold Good at he
  linarith only [mul_le_mul_of_nonneg_left he hc]

theorem test {t u r : ℝ} (s : Side) (i : Form) (ht : 0 < t) (hu : 0 < u) (hr : 0 < r) :
    (chart s t u r).Good i := by
  let x : Fin 3 → ℝ := ![t,u,r]
  have hx : ∀ j, 0 ≤ x j := by intro j; fin_cases j <;> simp [x,ht.le,hu.le,hr.le]
  have he := Packing.Poly.sound (Packed.check_sound s i) hx
  have hb (d : Data Packed.P) : Packing.Poly.eval x (Packed.base d i) = (Packed.realData x d).base i := by
    cases i <;> simp [Packed.base,Packed.realData,base]
  let a := Packed.chart s (.var 0) (.var 1) (.var 2)
  let b := Packed.row s i
  simp only [Packed.check,Packing.Poly.eval_sub,Packing.Poly.eval_mul,Packing.Poly.eval_pow,
    Packing.Poly.eval_ofNat,hb] at he
  have ha : Packed.realData x a = chart s t u r := by
    rw [show a = Packed.chart s (.var 0) (.var 1) (.var 2) by rfl,Packed.eval_chart]
    rfl
  have hh : Packed.realValues x b = values (chart s t u r) (triple (chart s t u r) i) := Packed.eval_row x s i
  change 0 ≤ 3*(Packed.realValues x b).A*(Packed.realData x a).base i -
    5*(Packed.realData x a).x*(Packed.realData x a).n*(Packed.realValues x b).Q^2 at he
  rw [ha,hh] at he
  exact sub_nonneg.mp he

theorem profile_eq (hv : d.Valid) :
    d.profileAt i d.x = d.U^2*d.base i/d.x^i.order := by
  have hx := hv.x
  cases i <;> simp only [profileAt,U,base,Form.order,q₀,q₁,q₂] <;> field_simp
  ring

theorem deficit (hv : d.Valid) (he : Tests (values d (d.h i))) (h : d.Good i) :
    0 < d.profileAt i d.x ∧ d.Euler i ≤ 3*d.rate (d.h i)*d.profileAt i d.x := by
  have hx := hv.x
  have hn := hv.N
  have hu : 0 < d.U := sub_pos.mpr hv.X
  have hq : 0 < (d.h i).Q := he.Q
  have ha : 0 < d.A (d.h i) := he.A
  unfold Good at h
  have hb : 0 < d.base i :=
    pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) h) (by positivity)
  rw [d.profile_eq i hv]
  refine ⟨by positivity,?_⟩
  unfold rate B b Euler
  field_simp
  linarith only [h]

end Data

end Profiles

namespace Angular.Regular

open Profiles
variable {a : Angular} (g : a.Regular) {w : ℝ}

include g in
theorem good (hw : w ∈ Ioo 0 a.cap) (i : Form) : (a.data w).Good i := by
  obtain ⟨s,t,u,r,ht,hu,hr,he⟩ := g.representative hw
  rw [←he]
  let d := chart s t u r
  have hv := Profiles.valid s ht hu hr
  exact d.rescale_good i (inv_pos.mpr hv.R) (inv_pos.mpr (hv.x.trans hv.X)) (Data.test s i ht hu hr)

end Angular.Regular

namespace Profiles.Path

variable (p : Path) 

def f (i : Fin 3) (x : ℝ) := p.k i*p.params.profileAt (which i) (p.x x)
def power (x : ℝ) := p.loss x^(-(2/3:ℝ))
def delta (x : ℝ) := (2/3:ℝ)*p.power x*p.blend.B x/p.loss x

namespace Regular

variable {p} {x : ℝ} (h : p.Regular x) (hg : ∀ i, (p.cut x).Good i)
include h hg

theorem pointwise (i : Fin 3) :
    0 < p.params.profileAt (which i) (p.x x) ∧
    p.blend.β i x ≤ 3*p.blend.c i x*p.f i x := by
  obtain ⟨ha,he⟩ := (p.cut x).deficit (which i) h.valid (h.tests _) (hg _)
  refine ⟨ha,?_⟩
  have hh := mul_le_mul_of_nonneg_left he (p.nonneg i)
  change p.k i*(p.cut x).Euler (which i)/p.A x ≤
    3*((p.cut x).rate ((p.cut x).h (which i))/p.A x)*
      (p.k i*(p.cut x).profileAt (which i) (p.cut x).x)
  have hd := h.density
  field_simp
  linarith only [hh]

theorem positive : 0 < p.loss x := by
  obtain ⟨j,hj⟩ := p.positive
  exact Finset.sum_pos' (fun i _ => mul_nonneg (p.nonneg i) (h.pointwise hg i).1.le)
    ⟨j,Finset.mem_univ j,mul_pos hj (h.pointwise hg j).1⟩

/-- Weighted Cauchy inequality for the three positive deficit
terms. A term with vanishing coefficient causes no division. -/
theorem sum_bound : p.blend.B x^2 ≤ 3*p.loss x*p.blend.K x := by
  let z := p.blend.B x/p.loss x
  have hi (i : Fin 3) :
      2*z*p.blend.β i x ≤ z^2*p.f i x+3*(p.blend.β i x*p.blend.c i x) := by
    by_cases he : p.k i = 0
    · simp [f,blend,he]
    have hh := h.pointwise hg i
    have hf : 0 < p.f i x := mul_pos ((p.nonneg i).lt_of_ne' he) hh.1
    apply le_of_mul_le_mul_right _ hf
    linarith only [sq_nonneg (z*p.f i x-p.blend.β i x),
      mul_le_mul_of_nonneg_left hh.2 (h.nonneg i)]
  have hv := Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum] at hv
  change 2*z*p.blend.B x ≤ z^2*p.loss x+3*p.blend.K x at hv
  have hp := h.positive hg
  unfold z at hv
  field_simp at hv
  linarith only [hv]

theorem power_deriv : HasDerivAt p.power (p.delta x) x := by
  have hp := h.positive hg
  apply (h.loss.rpow_const (p := -(2/3:ℝ)) (Or.inl hp.ne')).congr_deriv
  rw [Real.rpow_sub hp,Real.rpow_one]
  unfold delta power
  ring

theorem delta_deriv : HasDerivAt p.delta
    (10/9*p.power x/p.loss x^2*(p.blend.B x^2-3*p.loss x*p.blend.K x)) x := by
  have hp := h.positive hg
  have hb := h.B
  have hh := ((h.power_deriv hg).const_mul (2/3)).mul (Blend.Bd hb h.β)
  apply (hh.div h.loss hp.ne').congr_deriv
  simp only [delta,Pi.mul_apply,Blend.d]
  field_simp
  ring

end Regular

end Profiles.Path

namespace Angular
variable (a : Angular)

def numerator (w : ℝ) :=
  a.B*(1-w)^2*a.j^2*(a.D-a.j-a.Z w)*w^3 +
  a.m*(1-w)^2*a.j*a.c*w^2 + a.m*a.V*(1-w)^2*a.N w*(a.m-(a.H+a.m)*w)

theorem loss_eq {w : ℝ} (hw : w ≠ 0) : a.loss w = a.numerator w/w^3 := by
  have hj := a.jPos
  unfold loss numerator Z
  field_simp

theorem regular_origin {a : Angular} (g : a.Regular) : 0 < a.numerator 0 := by
  have hm := a.mPos
  have hp := g.pole
  simp only [numerator,N,sub_zero,zero_pow (by decide : 3 ≠ 0),zero_pow (by decide : 2 ≠ 0),
    mul_zero,zero_add,one_pow,mul_one]
  positivity

end Angular

namespace Band
open Response Profiles
variable {a : Angular} {p : DoubleParams} {s : Response.Side p.chart}
  (q : Band a s 1 a.cap) (g : a.Regular) {x z : ℝ}

theorem outer_w (hx : x ∈ Ioo 0 (q.ω a.cap)) : q.w x ∈ Ioo 0 a.cap := by
  rw [w,one_mul]
  exact q.rev.interior hx

theorem outer_A (hx : x ∈ Ioo 0 (q.ω a.cap)) : 0 < q.A x := by
  have h := q.habs (Ioo_subset_Ioc_self (q.rev.interior hx))
  change 0 < 1*q.A x at h
  rwa [one_mul] at h

def path := g.path q.w q.A

theorem regular (hx : x ∈ Ioo 0 (q.ω a.cap)) : (q.path g).Regular x :=
  g.path_derivs (q.outer_w hx) (q.outer_A hx) (q.wd hx) (q.Ad hx)

theorem loss (hx : x ∈ Ioo 0 (q.ω a.cap)) : (q.path g).loss x = gamma a.P-q.l x := by
  rw [path,g.path_loss (q.outer_w hx).1.ne',l,Angular.slope,sub_sub_cancel]

theorem curvature (hx : x ∈ Ioo 0 (q.ω a.cap)) :
    HasDerivAt q.l ((q.path g).blend.B x) x := by
  have he : q.l =ᶠ[𝓝 x] fun z => gamma a.P - (q.path g).loss z := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz
    rw [q.loss g hz,sub_sub_cancel]
  simpa only [neg_neg] using (((q.regular g hx).loss.const_sub (gamma a.P)).congr_of_eventuallyEq he)

include g in
theorem deficit_pos (hx : x ∈ Ioo 0 (q.ω a.cap)) : 0 < gamma a.P-q.l x := by
  rw [←q.loss g hx]
  exact (q.regular g hx).positive (g.good (q.outer_w hx))

def Φ (x : ℝ) := ((q.w x)^3/a.numerator (q.w x))^(2/3:ℝ)

theorem w_zero : q.w 0 = 0 := by
  have he := q.rev.left 0 (left_mem_Icc.mpr q.width.le)
  rw [q.origin] at he
  rw [w,he,mul_zero]

theorem Φ_zero : q.Φ 0 = 0 := by simp [Φ,q.w_zero,Real.zero_rpow]

include g in
theorem power_eq (hx : x ∈ Ioo 0 (q.ω a.cap)) : q.Φ x = (gamma a.P-q.l x)^(-(2/3:ℝ)) := by
  have hd := q.deficit_pos g hx
  have hn := (q.outer_w hx).1
  have he : gamma a.P-q.l x = a.numerator (q.w x)/(q.w x)^3 := by
    rw [l,Angular.slope,sub_sub_cancel,a.loss_eq hn.ne']
  unfold Φ
  rw [←inv_div,←he,Real.inv_rpow hd.le,Real.rpow_neg hd.le]

theorem Φd (hx : x ∈ Ioo 0 (q.ω a.cap)) : HasDerivAt q.Φ ((q.path g).delta x) x := by
  apply ((q.regular g hx).power_deriv (g.good (q.outer_w hx))).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  rw [q.power_eq g hy,Path.power,q.loss g hy]

include g in
theorem Φ_cont (hz : z < q.ω a.cap) : ContinuousOn q.Φ (Icc 0 z) := by
  intro u hu
  rcases hu.1.eq_or_lt with rfl | hl
  · have h := (q.rev.cont.mono (Icc_subset_Icc_right hz.le)) _ hu
    have hw : ContinuousWithinAt q.w (Icc 0 z) 0 := continuousWithinAt_const.mul h
    have hc : Continuous a.numerator := by unfold Angular.numerator Angular.Z Angular.N; fun_prop
    have hp : a.numerator (q.w 0) ≠ 0 := by rw [q.w_zero]; exact (Angular.regular_origin g).ne'
    exact ((hw.pow 3).div (hc.continuousAt.comp_continuousWithinAt hw) hp).rpow_const (Or.inr (by norm_num))
  · exact (q.Φd g ⟨hl,hu.2.trans_lt hz⟩).continuousAt.continuousWithinAt

include g in
theorem chord (hz : z < q.ω a.cap) : ConcaveOn ℝ (Icc 0 z) q.Φ := by
  let r := q.path g
  have he (x : ℝ) (hx : x ∈ Ioo 0 z) :
      DifferentiableAt ℝ (deriv q.Φ) x ∧ deriv (deriv q.Φ) x ≤ 0 := by
    have hr : x ∈ Ioo 0 (q.ω a.cap) := ⟨hx.1,hx.2.trans hz⟩
    have ht := q.regular g hr
    have hg := g.good (q.outer_w hr)
    have hd : deriv q.Φ =ᶠ[𝓝 x] r.delta := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with y hy
      exact (q.Φd g hy).deriv
    have hb := (ht.delta_deriv hg).congr_of_eventuallyEq hd
    refine ⟨hb.differentiableAt,?_⟩
    rw [hb.deriv]
    have hs := ht.positive hg
    have hp : 0 ≤ (q.path g).power x := Real.rpow_nonneg hs.le _
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (ht.sum_bound hg))
  apply concaveOn_of_deriv2_nonpos (convex_Icc _ _) (q.Φ_cont g hz)
  · rw [interior_Icc]
    exact fun u hu => (q.Φd g ⟨hu.1,hu.2.trans hz⟩).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    exact fun u hu => (he u hu).1.differentiableWithinAt
  · rw [interior_Icc]
    exact fun u hu => (he u hu).2

end Band

end FourCycles.Jacobi
