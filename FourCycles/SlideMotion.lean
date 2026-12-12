module

public import FourCycles.Cubic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
# Duration and normalized responses as the launch varies

In §4.4 it is useful to compare flights of *different* sizes at
the same duration. These equations express variation with respect
to any increasing launch parameter. All three derivatives have
the same positive factor.
-/
namespace FourCycles.Slide
open Filter Response
open scoped Topology
noncomputable section

def e (t : ℝ) := Real.exp (-t/2)
def A (t z : ℝ) := 2*z*((1-z)/(1+z)-(e t)^2*(1+z)/(1-z))/(e t)
def B (t : ℝ) := 2*(1-(e t)^2)/(e t)

theorem e_pos (t : ℝ) : 0 < e t := Real.exp_pos _
theorem e_sq (t : ℝ) : e t ^ 2 = Real.exp (-t) := by rw [e,pow_two,← Real.exp_add]; congr 1; ring

theorem A_pos {t z : ℝ} (h₁ : 0 < z) (h₂ : z < 1) (he : e t*(1+z) < 1-z) :
    0 < A t z := by
  have hv := e_pos t
  have hw : 0 < 1+z := by linarith
  have hu : 0 < 1-z := by linarith
  have hh := mul_self_lt_mul_self (mul_pos hv hw).le he
  unfold A
  apply div_pos (mul_pos (by positivity) (sub_pos.mpr ?_)) hv
  apply (div_lt_div_iff₀ hu hw).mpr
  linarith only [hh]

def speed (x : ℝ) := Real.sqrt (2*x)
theorem speed_d {x : ℝ} (hx : 0 < x) : HasDerivAt speed (1/speed x) x := by
  apply (((hasDerivAt_id' x).const_mul 2).sqrt (by positivity)).congr_deriv
  dsimp [speed]
  ring

structure Path where
  t : ℝ → ℝ
  z : ℝ → ℝ
  u : ℝ → ℝ
  g : ℝ → ℝ
  f : ℝ → ℝ

def path (M τ : ℝ → ℝ) : Path :=
  let q := fun x => Q (τ x) (speed x) (speed (M x))
  ⟨τ,fun x => Response.z (speed x) (speed (M x)),
    fun x => T (q x) (deriv τ x),fun x => G (q x) (deriv τ x) (deriv (deriv τ) x),q⟩

structure Motion (v : Path) (x : ℝ) : Prop where
  pos : 0 < v.f x
  scale : DifferentiableAt ℝ v.f x
  bounds : 0 < v.z x ∧ v.z x < 1
  time : HasDerivAt v.t (v.f x*v.u x) x
  value : HasDerivAt v.z (v.f x*A (v.t x) (v.z x)) x
  first : HasDerivAt v.u (v.f x*(v.g x+B (v.t x)*v.u x)) x

variable {M τ : ℝ → ℝ} {x : ℝ}

private theorem speed_id {t p n : ℝ} (hn : 0 < n) (hp : n < p) :
    ((1/p-(e t)^2/n)*(p+n)-(p-n)*(1/p+(e t)^2/n))/(p+n)^2 =
      Q t p n * A t (Response.z p n) := by
  have he := e_pos t
  have hP := hn.trans hp
  have hD := sub_pos.mpr (mul_self_lt_mul_self hn.le hp)
  have hm : p^2-n^2 ≠ 0 := by nlinarith
  have hZ := z_bounds hn hp
  unfold A
  rw [show 1-Response.z p n = 2*n/(p+n) by unfold Response.z; field_simp; ring,
    show 1+Response.z p n = 2*p/(p+n) by unfold Response.z; field_simp; ring]
  unfold Response.z Q e
  field_simp; ring

theorem path_motion (hm : 0 < M x) (hx : M x < x) (hM : HasDerivAt M (Real.exp (-τ x)) x)
    (hd : DifferentiableAt ℝ τ x) (hdd : DifferentiableAt ℝ (deriv τ) x) :
    Motion (path M τ) x := by
  let p := speed x
  let n := speed (M x)
  let v := path M τ
  have hn : 0 < n := by unfold n speed; positivity
  have hp : n < p := Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hpn := hn.trans hp
  have hD : p^2-n^2 ≠ 0 := by nlinarith
  have he := e_pos (τ x)
  have hq : 0 < v.f x := Q_pos hn hp
  have pd : HasDerivAt speed (1/p) x := speed_d (hm.trans hx)
  have nd : HasDerivAt (speed ∘ M) ((e (τ x))^2/n) x := by
    apply ((speed_d hm).comp x hM).congr_deriv
    rw [e_sq]; unfold n; ring
  have qd : HasDerivAt v.f (-(deriv τ x/2+B (τ x)*v.f x)*v.f x) x := by
    have num := (hd.hasDerivAt.neg.div_const 2).exp
    have den := (pd.pow 2).sub (nd.pow 2)
    apply (num.div den hD).congr_deriv
    dsimp [B,e,v,path,Q,p,n] at hpn hn hD ⊢
    field_simp; ring
  change Motion v x
  refine ⟨hq,qd.differentiableAt,z_bounds hn hp,?_,?_,?_⟩
  · apply hd.hasDerivAt.congr_deriv
    change deriv τ x = v.f x*(deriv τ x/v.f x)
    field_simp
  · exact ((pd.sub nd).div (pd.add nd) (add_pos hpn hn).ne').congr_deriv (speed_id hn hp)
  · apply (hdd.hasDerivAt.div qd hq.ne').congr_deriv
    change _ = v.f x*((deriv (deriv τ) x+deriv τ x^2/2)/(v.f x)^2+
      B (τ x)*(deriv τ x/v.f x))
    field_simp; ring

end
end FourCycles.Slide
