module

public import FourCycles.JacobiEuler

@[expose] public section

/-!
# Lifting a height profile to the two projective legs

A smooth germ in height gives a twice differentiable comparison
function even at the turn. Only the projective coordinate is
inverted here. Its derivative stays strictly positive.
-/

noncomputable section
namespace FourCycles.Jacobi
open Set Filter
open scoped Topology

variable {tE tEE T : ℝ}

theorem point_deriv (σ x : ℝ) : HasDerivAt (point σ) σ x := by
  simpa only [point,mul_one] using! ((hasDerivAt_id' x).const_mul σ).const_add (1/2)

namespace SingularFlight

variable (f : SingularFlight tE tEE) {σ x s : ℝ}

def time (σ : ℝ) := f.C.time ∘ point σ

theorem point_xOf (hs : σ^2 = 1) (s : ℝ) : point σ (f.xOf σ s) = f.C.r s := by
  unfold point xOf
  linear_combination (f.C.r s-1/2)*hs

theorem time_xOf (hs : σ^2 = 1) (ht : s ∈ Icc 0 f.C.t) : f.time σ (f.xOf σ s) = s := by
  rw [time,Function.comp_apply,f.point_xOf hs,f.C.time_r ht]

theorem xOf_time (hs : σ^2 = 1) (hx : point σ x ∈ Icc (0:ℝ) 1) :
    f.xOf σ (f.time σ x) = x := by
  rw [time,Function.comp_apply,xOf,f.C.r_time hx,point]
  linear_combination x*hs

theorem time_open (hx : point σ x ∈ Ioo (0:ℝ) 1) : f.time σ x ∈ Ioo 0 f.C.t :=
  f.C.time_open hx

theorem time_deriv (hx : point σ x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (f.time σ) (σ/f.J (point σ x)) x := by
  have hs := f.time_open hx
  have hr := f.C.r_time (Ioo_subset_Icc_self hx)
  have hh := f.rate.eqRate _ (Ioo_subset_Icc_self hs)
  change f.J (f.C.r (f.C.time (point σ x))) = f.C.J (point σ x) at hh
  rw [hr] at hh
  rw [hh,div_eq_mul_inv,mul_comm]
  exact (f.C.time_deriv hx).comp x (point_deriv σ x)

end SingularFlight

namespace Visits

variable {f : SingularFlight tE tEE} (a : Visits f T) {σ x : ℝ}

def heightAt (σ : ℝ) := a.Y ∘ f.time σ

def lift (σ : ℝ) (M : ℝ → ℝ) (x : ℝ) :=
  Real.exp (f.time σ x/10) * Real.sqrt (f.J (point σ x)) * M (a.heightAt σ x)

def liftedSlope (σ : ℝ) (M d : ℝ → ℝ) (x : ℝ) :=
  a.lift σ M x*(1/10 + deriv f.J (point σ x)/2 + d (a.heightAt σ x)*f.vel (f.time σ x))/
    (σ*f.J (point σ x))

theorem model (hs : σ^2 = 1) {s : ℝ} (ht : s ∈ Ioo 0 f.C.t) (M : ℝ → ℝ) :
    a.lift σ M ∘ f.xOf σ =ᶠ[𝓝 s] fun u =>
      Real.exp (u/10) * Real.sqrt (f.J (f.C.r u)) * M (a.Y u) := by
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with u hu
  simp only [lift,heightAt,Function.comp_apply,f.point_xOf hs,f.time_xOf hs hu]

theorem heightAt_deriv (hx : point σ x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (a.heightAt σ) (f.vel (f.time σ x)*(σ/f.J (point σ x))) x := by
  have ht := f.time_open hx
  exact (a.height _ (by rwa [a.duration])).comp x (f.time_deriv hx)

variable {M d : ℝ → ℝ}

theorem lift_deriv (hs : σ^2 = 1) (hx : point σ x ∈ Ioo (0:ℝ) 1)
    (hM : HasDerivAt M (M (a.heightAt σ x)*d (a.heightAt σ x)) (a.heightAt σ x)) :
    HasDerivAt (a.lift σ M) (a.liftedSlope σ M d x) x := by
  have hp := f.rate.pos (Ioo_subset_Icc_self hx)
  have hn : σ ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
  have ht := f.time_open hx
  have hd : DifferentiableAt ℝ (a.lift σ M) x :=
    ((((f.time_deriv hx).div_const 10).exp.differentiableAt).mul
      (((f.rate.diff₀ _ hx).comp x (point_deriv σ x).differentiableAt).sqrt hp.ne')).mul
      (hM.comp x (a.heightAt_deriv hx)).differentiableAt
  have hi := f.xOf_time hs (Ioo_subset_Icc_self hx)
  have he := f.root_first ht (a.height _ (by rwa [a.duration])) hM
    (hi.symm ▸ hd) (a.model hs ht M)
  have hr : f.C.r (f.time σ x) = point σ x := f.C.r_time (Ioo_subset_Icc_self hx)
  rw [hi,hr] at he
  exact hd.hasDerivAt.congr_deriv ((eq_div_iff (mul_ne_zero hn hp.ne')).mpr (by rwa [mul_comm]))

/-- Smooth height data lifting to the Jacobi comparison, including
at the origin on both signed legs. -/
def rootData (hs : σ^2 = 1) (hx : point σ x ∈ Ioo (0:ℝ) 1)
    (hp : 0 < M (a.heightAt σ x))
    (hM : ∀ᶠ y in 𝓝 (a.heightAt σ x), HasDerivAt M (M y*d y) y)
    (hd : DifferentiableAt ℝ d (a.heightAt σ x)) : RootData f σ x := by
  have ht := f.time_open hx
  have hh : f.time σ x ∈ Ioo 0 T := by rwa [a.duration]
  have hy := (a.heightAt_deriv hx).differentiableAt
  have hu := (point_deriv σ x).differentiableAt
  have he : ∀ᶠ z in 𝓝 x, HasDerivAt (a.lift σ M) (a.liftedSlope σ M d z) z := by
    filter_upwards [hu.continuousAt.eventually (isOpen_Ioo.mem_nhds hx),
      hy.continuousAt.eventually hM] with y h₁ h₂
    exact a.lift_deriv hs h₁ h₂
  refine ⟨f.time σ x,ht,f.xOf_time hs (Ioo_subset_Icc_self hx),hs,a.lift σ M,M,a.Y,d,
    a.W (a.heightAt σ x),hp,a.force _ hh,?_,(a.height _ hh).continuousAt.eventually hM,hd,
    a.model hs ht M,he.mono (fun _ h => h.differentiableAt),?_⟩
  · exact Eventually.mono (isOpen_Ioo.mem_nhds hh) (fun _ h => a.height _ h)
  · have hn : σ ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
    have hj := f.rate.pos (Ioo_subset_Icc_self hx)
    have h₁ := (f.rate.diff₁ _ hx).comp x hu
    have h₂ := (hd.comp x hy).mul ((a.force _ hh).differentiableAt.comp x (f.time_deriv hx).differentiableAt)
    have hh' : DifferentiableAt ℝ (a.liftedSlope σ M d) x :=
      (he.self_of_nhds.differentiableAt.mul (((h₁.div_const 2).const_add (1/10)).add h₂)).div
        (((f.rate.diff₀ _ hx).comp x hu).const_mul σ) (mul_ne_zero hn hj.ne')
    exact hh'.congr_of_eventuallyEq (he.mono (fun _ h => h.deriv))

end Visits

theorem open_leg {σ x : ℝ} (hs : σ = -1 ∨ σ = 1) (hx : x ∈ Ico (0:ℝ) (1/2)) :
    point σ x ∈ Ioo (0:ℝ) 1 := by
  unfold point
  rcases hs with rfl | rfl <;> constructor <;> linarith only [hx.1,hx.2]

theorem closed_leg {σ x : ℝ} (hs : σ = -1 ∨ σ = 1) (hx : x ∈ Icc (0:ℝ) (1/2)) :
    point σ x ∈ Icc (0:ℝ) 1 := by
  unfold point
  rcases hs with rfl | rfl <;> constructor <;> linarith only [hx.1,hx.2]

theorem SingularFlight.time_turn (f : SingularFlight tE tEE) (σ : ℝ) : f.time σ 0 = f.C.τ := by
  rw [time,Function.comp_apply,point,mul_zero,add_zero,← f.C.r_turn,f.C.time_r (Ioo_subset_Icc_self f.C.turn)]

namespace Visits

variable {f : SingularFlight tE tEE} (a : Visits f T) {σ : ℝ}

theorem heightAt_cont (hs : σ = -1 ∨ σ = 1) (h : ContinuousOn a.Y (Icc 0 f.C.t)) :
    ContinuousOn (a.heightAt σ) (Icc 0 (1/2)) :=
  (h.comp f.C.time_cont (fun _ hx => f.C.time_mem hx)).comp
    (fun x _ => (point_deriv σ x).continuousAt.continuousWithinAt) (fun _ hx => closed_leg hs hx)

theorem heightAt_anti (hs : σ = -1 ∨ σ = 1) (h : ContinuousOn a.Y (Icc 0 f.C.t)) :
    StrictAntiOn (a.heightAt σ) (Icc 0 (1/2)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (a.heightAt_cont hs h)
  rw [interior_Icc]
  intro x hx
  have hr := open_leg hs (Ioo_subset_Ico_self hx)
  have ht := Ioo_subset_Icc_self (f.time_open hr)
  have hy := f.C.y_pos ht
  have hz := f.rate.pos (Ioo_subset_Icc_self hr)
  have hv : f.vel (f.time σ x) = (1-2*point σ x)*f.C.Y (f.time σ x) := by
    have he := f.C.velocity ht
    rwa [show f.C.r (f.time σ x) = _ from f.C.r_time (Ioo_subset_Icc_self hr)] at he
  rw [(a.heightAt_deriv hr).deriv,hv,←mul_div_assoc]
  apply div_neg_of_neg_of_pos _ hz
  unfold point
  rcases hs with rfl | rfl <;> linarith only [mul_pos hx.1 hy]

end Visits

namespace Motion.Leg

open Response
variable {M τ : ℝ → ℝ} {E d : ℝ} {v : Traversal M τ E} (p : Leg v T d) {σ x : ℝ}

theorem height_turn (σ : ℝ) : p.visits.heightAt σ 0 = p.fold.H := by
  rw [Visits.heightAt,Function.comp_apply,p.F.time_turn σ]
  exact p.fold.Y_turn

theorem height_end (hs : σ = -1 ∨ σ = 1) : p.visits.heightAt σ (1/2) = 0 := by
  simp only [Visits.heightAt,SingularFlight.time,Function.comp_apply]
  rcases hs with rfl | rfl
  · rw [show point (-1) (1/2) = 0 by norm_num [point],←p.F.C.r_start,
      p.F.C.time_r (left_mem_Icc.mpr p.F.C.t_pos.le)]
    exact p.fold.Y_zero.trans p.F.C.r_start.symm
  · rw [show point 1 (1/2) = 1 by norm_num [point],←p.F.C.r_end,
      p.F.C.time_r (right_mem_Icc.mpr p.F.C.t_pos.le)]
    have he := p.fold.Y_last (left_mem_Icc.mpr v.pos.le)
    rwa [last_zero,p.fold.start] at he

theorem height_pos (hx : point σ x ∈ Ioo (0:ℝ) 1) :
    p.visits.heightAt σ x ∈ Ioc 0 p.fold.H := p.fold.Y_mem (p.F.time_open hx)

theorem height_cut (hs : σ = -1 ∨ σ = 1) {y : ℝ} (hy : y ∈ Ioo 0 p.fold.H) :
    ∃ x ∈ Ioo (0:ℝ) (1/2), p.visits.heightAt σ x = y := by
  have he := intermediate_value_Icc' (show (0:ℝ) ≤ 1/2 by norm_num) (p.visits.heightAt_cont hs p.fold.Y_cont)
  rw [p.height_turn,p.height_end hs] at he
  obtain ⟨u,hu,he⟩ := he (Ioo_subset_Icc_self hy)
  refine ⟨u,⟨hu.1.lt_of_ne ?_,hu.2.lt_of_ne ?_⟩,he⟩
  · rintro rfl; rw [p.height_turn] at he; exact hy.2.ne' he
  · rintro rfl; rw [p.height_end hs] at he; exact hy.1.ne he

end Motion.Leg

namespace Motion.Leg

open Response
variable {M τ : ℝ → ℝ} {E d : ℝ} {v : Traversal M τ E} (p : Leg v T d)

/-- The lifted force is evaluated on a slightly extended height
interval, so it has a two-sided derivative at the turning height. -/
structure Law where
  W : ℝ → ℝ
  l : ℝ → ℝ
  matchForce : ∀ y ∈ Ioc 0 p.fold.H, p.fold.W y = W y
  force : ∀ y ∈ Ioc 0 p.fold.H, HasDerivAt W (l y) y
  slope : ∀ y ∈ Ioc 0 p.fold.H, DifferentiableAt ℝ l y

namespace Law

variable {p} (h : p.Law) {x s : ℝ}

theorem height (p : Leg v T d) (hx : x ∈ Ioc 0 v.h) : p.fold.f x ∈ Ioc 0 p.fold.H := by
  have hl := p.fold.mono (left_mem_Icc.mpr v.pos.le) (Ioc_subset_Icc_self hx) hx.1
  rw [p.fold.start] at hl
  exact ⟨hl,p.fold.mono.monotoneOn (Ioc_subset_Icc_self hx) (right_mem_Icc.mpr v.pos.le) hx.2⟩

theorem along (hx : x ∈ Ioc 0 v.h) : v.force x = h.W (p.fold.f x) := by
  rw [← h.matchForce _ (height p hx),Fold.W,Function.comp_apply,p.fold.X_f (Ioc_subset_Icc_self hx)]

private theorem differentiate {F G : ℝ → ℝ} {l : ℝ} (hx : x ∈ Ioc 0 v.h)
    (hF : DifferentiableAt ℝ F x) (hG : HasDerivAt G l (p.fold.f x))
    (he : ∀ z ∈ Ioc 0 v.h, F z = G (p.fold.f z)) :
    deriv F x / v.a x = l := by
  have hi := (hG.comp x (p.fold.derivative _ hx)).hasDerivWithinAt (s := Ioc 0 v.h)
  have hg : HasDerivWithinAt F (l * v.a x) (Ioc 0 v.h) x :=
    hi.congr he (he x hx)
  have hv := uniqueDiffOn_Ioc 0 v.h x hx
  apply (div_eq_iff (v.damping _ hx).ne').mpr
  rw [← hg.derivWithin hv, hF.derivWithin hv]

theorem along_slope (hx : x ∈ Ioc 0 v.h) : v.slope x = h.l (p.fold.f x) :=
  differentiate hx ((v.force_smooth hx).differentiableAt (by simp)) (h.force _ (height p hx))
    (fun _ hu => h.along hu)

theorem a (hs : s ∈ Ioo 0 p.F.C.t) : p.F.C.a s = h.l (p.fold.Y s) := by
  change slopeAlong v s = _
  rw [slopeAlong,profile]
  exact h.along_slope (position v hs)

theorem b (hs : s ∈ Ioo 0 p.F.C.t) : p.F.b s = deriv h.l (p.fold.Y s) :=
  differentiate (position v hs) ((slope_smooth v (position v hs)).differentiableAt (by simp))
    (h.slope _ (p.fold.Y_mem hs)).hasDerivAt (fun _ hu => h.along_slope hu)

theorem folded_deriv (hx : x ∈ Ioo 0 p.fold.H) : HasDerivAt p.fold.W (h.l x) x := by
  apply (h.force _ (Ioo_subset_Ioc_self hx)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz
  exact h.matchForce _ (Ioo_subset_Ioc_self hz)

end Law

end Motion.Leg

namespace Motion.Leg

open Response
variable {M τ : ℝ → ℝ} {E d : ℝ} {v : Traversal M τ E} {p : Leg v T d}

structure Deficit (h : p.Law) where
  Φ : ℝ → ℝ
  μ : ℝ
  below : μ < 1/4
  positive : ∀ y ∈ Ioc 0 p.fold.H, 0 < h.W y
  upper : ∀ y ∈ Ioc 0 p.fold.H, h.l y < μ
  formula : ∀ y ∈ Ioc 0 p.fold.H, Φ y = (μ-h.l y)^(-(2/3:ℝ))
  nonneg : 0 ≤ Φ 0
  chord : ConcaveOn ℝ (Icc 0 p.fold.H) Φ

namespace Deficit

variable {h : p.Law} (q : Deficit h) {x : ℝ}

def V (u : ℝ) := h.W (p.fold.H*u)/p.fold.H
def backwards (p : Leg v T d) (x : ℝ) := 1-p.fold.Y (p.F.C.τ-x)/p.fold.H

theorem domain (p : Leg v T d) (hx : x ∈ Ioc (0:ℝ) 1) : p.fold.H*x ∈ Ioc 0 p.fold.H :=
  ⟨mul_pos p.fold.pos hx.1,mul_le_of_le_one_right p.fold.pos.le hx.2⟩

theorem first (hx : x ∈ Ioc (0:ℝ) 1) :
    HasDerivAt (V (h := h)) (h.l (p.fold.H*x)) x := by
  apply (((h.force _ (domain p hx)).comp x ((hasDerivAt_id' x).const_mul p.fold.H)).div_const p.fold.H).congr_deriv
  rw [mul_one,mul_div_cancel_right₀ _ p.fold.pos.ne']

theorem sampled (hs : x ∈ Ioo 0 p.F.C.t) :
    p.F.C.a x = deriv (V (h := h)) (p.fold.Y x/p.fold.H) := by
  have hy := p.fold.Y_mem hs
  have hm : p.fold.Y x/p.fold.H ∈ Ioc (0:ℝ) 1 :=
    ⟨div_pos hy.1 p.fold.pos, (div_le_one p.fold.pos).mpr hy.2⟩
  rw [(first hm).deriv,mul_div_cancel₀ _ p.fold.pos.ne',h.a hs]

theorem backwards_time (p : Leg v T d) (hx : x ∈ Ico 0 p.F.C.τ) : p.F.C.τ-x ∈ Ioo 0 p.F.C.t :=
  ⟨sub_pos.mpr hx.2,(sub_le_self _ hx.1).trans_lt p.F.C.turn.2⟩

theorem backwards_deriv (p : Leg v T d) (hx : p.F.C.τ-x ∈ Ioo 0 p.F.C.t) :
    HasDerivAt (backwards p) (p.F.vel (p.F.C.τ-x)/p.fold.H) x := by
  have ht := p.visits.height (p.F.C.τ-x) ⟨hx.1,hx.2.trans_eq p.visits.duration.symm⟩
  convert! (((ht.comp x ((hasDerivAt_id' x).const_sub _)).div_const p.fold.H).const_sub 1) using 1
  ring

theorem backwards_second (hx : x ∈ Ico 0 p.F.C.τ) :
    HasDerivAt (deriv (backwards p))
      (deriv (backwards p) x + V (h := h) (1-backwards p x)) x := by
  have ht := backwards_time p hx
  have hd := (hasDerivAt_id' x).const_sub p.F.C.τ
  have he : deriv (backwards p) =ᶠ[𝓝 x] fun u => p.F.vel (p.F.C.τ-u)/p.fold.H := by
    filter_upwards [hd.continuousAt.eventually (isOpen_Ioo.mem_nhds ht)] with u hu
    exact (backwards_deriv p hu).deriv
  have hv : HasDerivAt p.F.vel (-p.F.vel (p.F.C.τ-x)-p.fold.W (p.fold.Y (p.F.C.τ-x))) (p.F.C.τ-x) :=
    p.visits.force _ ⟨ht.1,ht.2.trans_eq p.visits.duration.symm⟩
  apply (((hv.comp x hd).div_const _).congr_of_eventuallyEq he).congr_deriv
  rw [he.eq_of_nhds,V,backwards,sub_sub_cancel,mul_div_cancel₀ _ p.fold.pos.ne',
    h.matchForce _ (p.fold.Y_mem ht)]
  ring

theorem scaled : ConcaveOn ℝ (Icc (0:ℝ) 1) (fun u => q.Φ (p.fold.H*u)) := by
  have hm : ∀ u ∈ Icc (0:ℝ) 1, p.fold.H*u ∈ Icc 0 p.fold.H :=
    fun u hu => ⟨mul_nonneg p.fold.pos.le hu.1,mul_le_of_le_one_right p.fold.pos.le hu.2⟩
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy a b ha hb hs
  simp only [smul_eq_mul]
  rw [show p.fold.H*(a*x+b*y)=a*(p.fold.H*x)+b*(p.fold.H*y) by ring]
  exact q.chord.2 (hm _ hx) (hm _ hy) ha hb hs

def arc : ExteriorArc p.F.C.τ p.F.δ where
  V := V (h := h)
  Φ := fun u => q.Φ (p.fold.H*u)
  μ := q.μ
  diff _ hx := (first hx).differentiableAt
  slope _ hx := by rw [(first hx).deriv]; exact q.upper _ (domain p hx)
  power _ hx := by rw [(first hx).deriv]; exact q.formula _ (domain p hx)
  section_nonneg := by rw [mul_zero]; exact q.nonneg
  concavity := q.scaled
  force := div_pos (q.positive _ (domain p (by norm_num))) p.fold.pos
  muBound := q.below
  deficit := by
    rw [SingularFlight.δ,p.turn_slope,h.along_slope (right_mem_Ioc.mpr v.pos),
      (first (show (1:ℝ) ∈ Ioc 0 1 by norm_num)).deriv,mul_one]
    rfl
  Y := backwards p
  start := by
    rw [backwards,sub_zero,show p.fold.Y p.F.C.τ = p.fold.H from p.fold.Y_turn,div_self p.fold.pos.ne',sub_self]
  rest := by
    rw [(backwards_deriv p (backwards_time p (left_mem_Ico.mpr p.F.C.turn.1))).deriv,sub_zero]
    have he : p.F.vel p.F.C.τ = 0 := (difference v _).trans (speed_turn v)
    rw [he,zero_div]
  first := fun _ hx => (backwards_deriv p (backwards_time p hx)).differentiableAt
  second := fun _ hx => (backwards_second (h := h) hx).differentiableAt
  height := by
    intro x hx
    have hm := p.fold.Y_mem (backwards_time p hx)
    exact ⟨sub_nonneg.mpr ((div_le_one p.fold.pos).mpr hm.2),sub_lt_self _ (div_pos hm.1 p.fold.pos)⟩
  ode := by
    intro x hx
    rw [(backwards_second (h := h) hx).deriv,add_sub_cancel_left]

def incoming (hl : ∀ y ∈ Ioo 0 p.fold.H, 0 ≤ deriv h.l y)
    (hs : 6/25 < q.μ → Nonempty (ProjectedDensity p.fold.W p.fold.H)) : Incoming where
  W := p.fold.W
  n := p.fold.N
  H := p.fold.H
  μ := q.μ
  Φ := q.Φ
  height := p.fold.pos
  positive y hy := (h.matchForce y hy).symm ▸ q.positive y hy
  cont := by
    have hm : ContinuousOn h.W (Ioc 0 p.fold.H) := fun y hy => (h.force y hy).continuousAt.continuousWithinAt
    exact hm.congr h.matchForce
  diff _ hx := (h.folded_deriv hx).differentiableAt
  slope := by
    have hm : MonotoneOn h.l (Ioo 0 p.fold.H) := by
      have hd : DifferentiableOn ℝ h.l (Ioo 0 p.fold.H) := fun _ hx =>
        (h.slope _ (Ioo_subset_Ioc_self hx)).differentiableWithinAt
      apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _) hd.continuousOn
      · rwa [interior_Ioo]
      · rwa [interior_Ioo]
    intro y hy z hz hyz
    rw [(h.folded_deriv hy).deriv,(h.folded_deriv hz).deriv]
    exact hm hy hz hyz
  upper _ hx := (h.folded_deriv hx).deriv.trans_lt (q.upper _ (Ioo_subset_Ioc_self hx))
  below := q.below
  formula _ hx := by rw [(h.folded_deriv hx).deriv]; exact q.formula _ (Ioo_subset_Ioc_self hx)
  start := q.nonneg
  chord := q.chord
  nCont := p.fold.continuous_speed.2.mono Ioc_subset_Icc_self
  nPos _ hx := (p.fold.positive (Ioo_subset_Ico_self hx)).2
  turn := p.fold.turn_speed.2
  speed _ hx := (p.fold.kinetic hx).2
  scale := by
    rintro ⟨x,hx,he⟩
    rw [(h.folded_deriv hx).deriv] at he
    obtain ⟨r⟩ := hs (he.trans_lt (q.upper _ (Ioo_subset_Ioc_self hx)))
    exact ⟨r.T,r.scale⟩

end Deficit

theorem returning {s : ℝ} (ht : s ∈ Ioo 0 p.F.C.t) (hv : p.F.vel s < 0) :
    -p.F.vel s = p.fold.N (p.fold.Y s) := by
  have he : p.F.vel s = eval v v.V s := difference v s
  have hh : p.F.C.τ ≤ s := by
    by_contra! hn
    exact (he ▸ hv).not_ge (speed_out v ⟨ht.1.le,hn⟩).le
  rw [he,p.fold.N_eq ⟨hh,ht.2.le⟩]


end Motion.Leg

end FourCycles.Jacobi
