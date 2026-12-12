module

public import FourCycles.MirrorClock
public import FourCycles.DoubleGraph

@[expose] public section

/-!
# A linear oscillator with prescribed flight duration

Its characteristic roots are distinct and real for slopes below
one quarter. The quotient of the integrated Green function by
the Green function gives the launch speed for *any* positive
duration. The Wronskian controls the incoming speed, both energy
derivatives and uniqueness of the turn.
-/

noncomputable section
namespace FourCycles.Slide.Linear

open Set Real Filter
open scoped Topology ContDiff

def mode (k t : ℝ) := exp (k*t)
def primitive (k t : ℝ) := if k=0 then t else (mode k t-1)/k

theorem mode_d (k t : ℝ) : HasDerivAt (mode k) (k*mode k t) t := by
  apply (((hasDerivAt_id' t).const_mul k).exp).congr_deriv
  unfold mode
  ring

theorem primitive_d (k t : ℝ) : HasDerivAt (primitive k) (mode k t) t := by
  by_cases h : k=0
  · subst k
    simp only [show primitive 0 = id by ext; simp [primitive],mode,zero_mul,exp_zero]
    exact hasDerivAt_id t
  rw [show primitive k=(fun x => (mode k x-1)/k) by ext; rw [primitive,ite_eq_right h]]
  exact (((mode_d k t).sub_const 1).div_const k).congr_deriv (mul_div_cancel_left₀ _ h)

theorem primitive_smooth (k t : ℝ) : ContDiffAt ℝ ω (primitive k) t := by
  by_cases h : k=0
  · rw [show primitive k=id by ext; simp [primitive,h]]
    exact contDiffAt_id
  rw [show primitive k=(fun x => (exp (k*x)-1)/k) by ext; simp [primitive,h,mode]]
  fun_prop

theorem primitive_eq (k t : ℝ) : k*primitive k t=mode k t-1 := by
  by_cases h : k=0
  · simp [h,mode]
  · rw [primitive,ite_eq_right h,mul_div_cancel₀ _ h]

structure Roots (μ : ℝ) where
  a : ℝ
  b : ℝ
  lt : b < a
  sum : a+b= -1
  prod : a*b=μ

variable {μ : ℝ}

def roots (h : μ < 1/4) : Roots μ :=
  let d := Real.sqrt (1/4-μ)
  ⟨-1/2+d,-1/2-d,by have := Real.sqrt_pos.mpr (sub_pos.mpr h); linarith,by ring,
   by linarith only [Real.sq_sqrt (sub_nonneg.mpr h.le)]⟩

namespace Roots
variable (r : Roots μ) {t s : ℝ}

def K (t : ℝ) := (mode r.a t-mode r.b t)/(r.a-r.b)
def L (t : ℝ) := (primitive r.a t-primitive r.b t)/(r.a-r.b)
def U (t : ℝ) := (r.a*mode r.a t-r.b*mode r.b t)/(r.a-r.b)
def V (t : ℝ) := (r.a^2*mode r.a t-r.b^2*mode r.b t)/(r.a-r.b)
def p (t : ℝ) := r.L t/r.K t
def n (t : ℝ) := r.K t-r.p t*r.U t
def energy (t : ℝ) := r.p t^2/2
def finish (t : ℝ) := r.n t^2/2
def graph : Graph := ⟨r.energy,r.finish⟩

theorem gap : 0 < r.a-r.b := sub_pos.mpr r.lt

theorem start : r.K 0=0 ∧ r.L 0=0 ∧ r.U 0=1 := by simp [K,L,U,primitive,mode,r.gap.ne']

theorem Kpos (ht : 0 < t) : 0 < r.K t :=
  div_pos (sub_pos.mpr (exp_lt_exp.mpr (mul_lt_mul_of_pos_right r.lt ht))) r.gap

theorem Kd (t : ℝ) : HasDerivAt r.K (r.U t) t :=
  ((mode_d r.a t).sub (mode_d r.b t)).div_const (r.a-r.b)

theorem Ld (t : ℝ) : HasDerivAt r.L (r.K t) t :=
  ((primitive_d r.a t).sub (primitive_d r.b t)).div_const (r.a-r.b)

theorem Ud (t : ℝ) : HasDerivAt r.U (r.V t) t := by
  apply ((((mode_d r.a t).const_mul r.a).sub ((mode_d r.b t).const_mul r.b)).div_const (r.a-r.b)).congr_deriv
  unfold V
  ring

theorem smoothK (t : ℝ) : ContDiffAt ℝ ω r.K t := by unfold K mode; fun_prop
theorem smoothL (t : ℝ) : ContDiffAt ℝ ω r.L t :=
  ((primitive_smooth r.a t).sub (primitive_smooth r.b t)).div_const _
theorem smoothU (t : ℝ) : ContDiffAt ℝ ω r.U t := by unfold U mode; fun_prop

theorem smoothp (ht : 0 < t) : ContDiffAt ℝ ω r.p t := (r.smoothL t).div (r.smoothK t) (r.Kpos ht).ne'
theorem smoothn (ht : 0 < t) : ContDiffAt ℝ ω r.n t := (r.smoothK t).sub ((r.smoothp ht).mul (r.smoothU t))

theorem law (t : ℝ) : r.V t+r.U t+μ*r.K t=0 := by
  have h := r.gap
  unfold V U K
  field_simp
  linear_combination (r.a*mode r.a t-r.b*mode r.b t)*r.sum-(mode r.a t-mode r.b t)*r.prod

theorem force (t : ℝ) : r.U t+r.K t+μ*r.L t=1 := by
  have h := r.gap
  unfold K L U
  field_simp
  linear_combination (mode r.a t-mode r.b t)*r.sum+
    r.b*primitive_eq r.a t-r.a*primitive_eq r.b t-(primitive r.a t-primitive r.b t)*r.prod

theorem wronskian (t : ℝ) : r.U t^2-r.K t*r.V t=exp (-t) := by
  have he : mode r.a t*mode r.b t=exp (-t) := by rw [mode,mode,←exp_add,←add_mul,r.sum,neg_one_mul]
  have h := r.gap
  rw [←he,U,K,V]
  field_simp
  ring

theorem Lpos (ht : 0 < t) : 0 < r.L t := by
  have h : StrictMonoOn r.L (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (fun x _ => (r.Ld x).continuousAt.continuousWithinAt)
    rw [interior_Ici]
    exact fun x hx => (r.Ld x).deriv.symm ▸ r.Kpos hx
  exact r.start.2.1.symm.trans_lt (h (mem_Ici.mpr le_rfl) ht.le ht)

theorem ppos (ht : 0 < t) : 0 < r.p t := div_pos (r.Lpos ht) (r.Kpos ht)

theorem ratio : StrictAntiOn (fun t => r.U t/r.K t) (Ioi 0) := by
  have hd (t : ℝ) (ht : 0 < t) := (r.Ud t).div (r.Kd t) (r.Kpos ht).ne'
  apply strictAntiOn_of_deriv_neg (convex_Ioi _) (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
  rw [interior_Ioi]
  intro x hx
  change deriv (r.U/r.K) x < 0
  rw [(hd x hx).deriv]
  exact div_neg_of_neg_of_pos (by linarith only [r.wronskian x,exp_pos (-x)]) (sq_pos_of_pos (r.Kpos hx))

theorem npos (ht : 0 < t) : 0 < r.n t := by
  let f := fun x => r.K t*r.K x-r.U t*r.L x
  have hd (x : ℝ) : HasDerivAt f (r.K t*r.U x-r.U t*r.K x) x :=
    ((r.Kd x).const_mul _).sub ((r.Ld x).const_mul _)
  have hm : StrictMonoOn f (Icc 0 t) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun x _ => (hd x).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro x hx
    rw [(hd x).deriv]
    have hi := (div_lt_div_iff₀ (r.Kpos ht) (r.Kpos hx.1)).mp (r.ratio hx.1 ht hx.2)
    linarith only [hi]
  have he : 0 < f t := (show 0=f 0 by simp [f,r.start.1,r.start.2.1]).trans_lt
    (hm (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht)
  have hk := r.Kpos ht
  unfold n p
  field_simp
  unfold f at he
  linarith only [he]

theorem dp (ht : 0 < t) : HasDerivAt r.p (r.n t/r.K t) t := by
  have hh := r.Kpos ht
  apply ((r.Ld t).div (r.Kd t) hh.ne').congr_deriv
  unfold n p
  field_simp

theorem dn (ht : 0 < t) : HasDerivAt r.n (r.p t*exp (-t)/r.K t) t := by
  have hh := r.Kpos ht
  apply ((r.Kd t).sub ((r.dp ht).mul (r.Ud t))).congr_deriv
  rw [←r.wronskian,n]
  field_simp
  ring

theorem dE (ht : 0 < t) : HasDerivAt r.energy (r.p t*r.n t/r.K t) t := by
  apply (((r.dp ht).pow 2).div_const 2).congr_deriv
  ring

theorem dN (ht : 0 < t) : HasDerivAt r.finish (r.p t*r.n t/r.K t*exp (-t)) t := by
  apply (((r.dn ht).pow 2).div_const 2).congr_deriv
  ring

theorem Epos (ht : 0 < t) : 0 < r.p t*r.n t/r.K t := div_pos (mul_pos (r.ppos ht) (r.npos ht)) (r.Kpos ht)

theorem regular (ht : 0 < t) : r.graph.Regular t :=
  ⟨(((r.smoothp ht).pow 2).div_const 2).analyticAt,(((r.smoothn ht).pow 2).div_const 2).analyticAt,
    (r.dE ht).deriv.symm ▸ r.Epos ht,(r.dN ht).deriv.symm ▸ mul_pos (r.Epos ht) (exp_pos _)⟩

theorem duration (ht : 0 < t) : r.graph.duration t=t := by
  change -log (deriv r.finish t/deriv r.energy t)=t
  rw [(r.dN ht).deriv,(r.dE ht).deriv,mul_div_cancel_left₀ _ (r.Epos ht).ne',log_exp,neg_neg]

def X (t s : ℝ) := r.p t*r.K s-r.L s
def W (t s : ℝ) := r.p t*r.U s-r.K s
def drag (_ : ℝ) : ℝ := 1
def pull (μ x : ℝ) := -(1+μ*x)

theorem Xd (t s : ℝ) : HasDerivAt (r.X t) (r.W t s) s :=
  ((r.Kd s).const_mul _).sub (r.Ld s)

theorem Wd (t s : ℝ) : HasDerivAt (r.W t) (r.p t*r.V s-r.U s) s :=
  ((r.Ud s).const_mul _).sub (r.Kd s)

theorem acceleration (t s : ℝ) : r.p t*r.V s-r.U s=pull μ (r.X t s)-r.W t s := by
  unfold pull X W
  linear_combination r.p t*r.law s - r.force s

theorem launch (t : ℝ) : r.X t 0=0 ∧ r.W t 0=r.p t := by
  simp only [X,W,r.start.1,r.start.2.1,r.start.2.2,mul_zero,mul_one,sub_zero,and_self]

theorem back (ht : 0 < t) : r.X t t=0 ∧ r.W t t= -r.n t := by
  constructor
  · rw [X,p,div_mul_cancel₀ _ (r.Kpos ht).ne',sub_self]
  · unfold W n
    ring

structure Peak (t : ℝ) where
  c : ℝ
  mem : c ∈ Ioo 0 t
  zero : r.W t c=0

theorem peak (ht : 0 < t) : Nonempty (r.Peak t) := by
  have h₀ := (r.launch t).2.symm ▸ r.ppos ht
  have h₁ := (r.back ht).2.symm ▸ (neg_neg_of_pos (r.npos ht))
  obtain ⟨c,hc,he⟩ := intermediate_value_Icc' ht.le
    (show ContinuousOn (r.W t) (Icc 0 t) from fun x _ => (r.Wd t x).continuousAt.continuousWithinAt)
    ⟨h₁.le,h₀.le⟩
  exact ⟨⟨c,⟨hc.1.lt_of_ne (by rintro rfl; exact h₀.ne' he),
    hc.2.lt_of_ne (by rintro rfl; exact h₁.ne he)⟩,he⟩⟩

namespace Peak
variable {r} (d : r.Peak t)
include d

theorem time : 0 < t := d.mem.1.trans d.mem.2

theorem pos (hs : s ∈ Ico 0 d.c) : 0 < r.W t s := by
  rcases hs.1.eq_or_lt with rfl|h
  · rw [(r.launch t).2]
    exact r.ppos d.time
  have hh := (div_lt_div_iff₀ (r.Kpos d.mem.1) (r.Kpos h)).mp (r.ratio h d.mem.1 hs.2)
  have hv := mul_lt_mul_of_pos_left hh (r.ppos d.time)
  have he := congrArg (fun x => x*r.K s) d.zero
  apply pos_of_mul_pos_left _ (r.Kpos d.mem.1).le
  unfold W at he ⊢
  linarith only [he,hv]

theorem neg (hs : d.c < s) : r.W t s < 0 := by
  have h := d.mem.1.trans hs
  have hh := (div_lt_div_iff₀ (r.Kpos h) (r.Kpos d.mem.1)).mp (r.ratio d.mem.1 h hs)
  have hv := mul_lt_mul_of_pos_left hh (r.ppos d.time)
  have he := congrArg (fun x => x*r.K s) d.zero
  apply neg_of_mul_neg_left _ (r.Kpos d.mem.1).le
  unfold W at he ⊢
  linarith only [he,hv]

theorem stop : r.p t*r.V d.c-r.U d.c < 0 := by
  have hh := congrArg (fun x => x*r.U d.c) d.zero
  have hv := congrArg (fun x => x*r.p t) (r.wronskian d.c)
  apply neg_of_mul_neg_left _ (r.Kpos d.mem.1).le
  unfold W at hh
  linarith only [hh,hv,mul_pos (r.ppos d.time) (exp_pos (-d.c))]

def height := r.X t d.c

theorem rise : StrictMonoOn (r.X t) (Icc 0 d.c) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun x _ => (r.Xd t x).continuousAt.continuousWithinAt)
  rw [interior_Icc]
  exact fun _ hx => (r.Xd t _).deriv.symm ▸ d.pos (Ioo_subset_Ico_self hx)

theorem fall : StrictAntiOn (r.X t) (Icc d.c t) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun x _ => (r.Xd t x).continuousAt.continuousWithinAt)
  rw [interior_Icc]
  exact fun _ hx => (r.Xd t _).deriv.symm ▸ d.neg hx.1

theorem height_pos : 0 < d.height := (r.launch t).1.symm.trans_lt
  (d.rise (left_mem_Icc.mpr d.mem.1.le) (right_mem_Icc.mpr d.mem.1.le) d.mem.1)

end Peak

end Roots
end FourCycles.Slide.Linear
