module

public import FourCycles.ShotFlux

@[expose] public section

/-! # Energy coordinates on the two sides of a turn -/
namespace FourCycles.Slide
open Filter Set
open scoped Topology ContDiff
noncomputable section

variable {c : Perko.Chart} (s : Response.Side c) (k : ℝ)

def turning (a : ℝ) := turn c (s.y a)
def foot (a : ℝ) := outlet (oriented c.field k) (turning s) s.m a
def landing (a : ℝ) := (foot s k a).2.1
def time (a : ℝ) := (foot s k a).1
def velocity (a : ℝ) := s.weight s.m*(landing s k a+c.g/s.m)
def energy (a : ℝ) := (velocity s k a)^2/2

structure Returning (a : ℝ) : Prop where
  pos : 0 < a
  positive : 0 < s.m
  high : 0 < s.y a
  restoring : s.e*c.R (s.y a) < 0

variable {s k} {a : ℝ}

theorem Returning.turn_analytic (h : Returning s a) : AnalyticAt ℝ (turning s) a := by
  have hp := h.high.ne'
  unfold turning turn Response.Side.y at *
  fun_prop (disch := assumption)

theorem Returning.turn_rest (h : Returning s a) (hk : k^2=1) :
    ∀ᶠ x in 𝓝 a, ((oriented c.field k).eval (turning s x)).2=0 := by
  have hc : ContinuousAt s.y a := h.turn_analytic.continuousAt.snd
  filter_upwards [hc.eventually_const_lt h.high] with x hx
  rw [orient_eval hk]
  change k*(c.field.eval (turn c (s.y x))).2=0
  rw [Slide.turn_rest c hx,mul_zero]

theorem Returning.turn_acc (h : Returning s a) (hk : k^2=1) :
    0 < (s.m-(turning s a).2)*acc (oriented c.field k) (turning s a) := by
  rw [orient_acc hk,turning,Slide.turn_acc h.high]
  have he : s.m-(turn c (s.y a)).2= -(s.e*a) := by unfold turn Response.Side.y; ring
  rw [he]
  linarith only [mul_pos (neg_pos.mpr h.restoring) (mul_pos h.pos h.high)]

namespace sideShot
variable (q : sideShot s k a)
include q

theorem foot_eq : foot s k a = (q.d,q.z q.d) := q.terminal
theorem velocity_eq : velocity s k a=s.v (q.z q.d) := by
  unfold velocity landing
  rw [foot_eq q]
  simp only [Response.Side.v,q.endrow]

theorem smooth (h : Returning s a) (hk : k^2=1) :
    AnalyticAt ℝ (foot s k) a ∧ ∀ᶠ x in 𝓝 a, Nonempty (sideShot s k x) :=
  Shot.local_data q h.turn_analytic (h.turn_rest hk) (h.turn_acc hk)

theorem smooth_energy (h : Returning s a) (hk : k^2=1) : AnalyticAt ℝ (energy s k) a := by
  have he : AnalyticAt ℝ (landing s k) a := (smooth q h hk).1.contDiffAt.snd.fst.analyticAt
  unfold energy velocity
  fun_prop

theorem energy_d (h : Returning s a) (hk : k^2=1) :
    HasDerivAt (energy s k)
      (Real.exp (∫ t in 0..q.d, (oriented c.field k).trace (q.z t)) *
        (-(s.e*c.R (s.y a))*(s.weight s.m)^2/s.m)) a := by
  obtain ⟨hp,hq⟩ := smooth q h hk
  have he : landing s k a=(q.z q.d).1 := congrArg (fun p : ℝ × Plane => p.2.1) (foot_eq q)
  have hx := Shot.flux (w := turning s) (a := a) q h.turn_analytic hp hq
  have hd : HasDerivAt s.y s.e a := by
    simpa only [mul_one] using! ((hasDerivAt_id a).const_mul s.e).const_add s.m
  have hu : (deriv (turning s) a).2=s.e := by
    have hv : HasDerivAt s.y (deriv (turning s) a).2 a :=
      h.turn_analytic.differentiableAt.hasDerivAt.snd
    exact hv.unique hd
  have hr : Return.flux (oriented c.field k) (turning s) a = -s.e*k*c.R (s.y a) := by
    unfold Return.flux wedge
    rw [hu,(h.turn_rest hk).self_of_nhds,orient_eval hk]
    change _ * 0-s.e*(k*c.R (s.y a))=_
    ring
  change deriv (landing s k) a * ((oriented c.field k).eval (q.z q.d)).2 =
    _ * Return.flux _ (turning s) a at hx
  rw [hr,orient_eval hk] at hx
  change deriv (landing s k) a*(k*(c.field.eval (q.z q.d)).2)=_ at hx
  rw [rhs,q.endrow,←he] at hx
  have hl : DifferentiableAt ℝ (landing s k) a := hp.differentiableAt.snd.fst
  apply (((((hl.hasDerivAt.add_const (c.g/s.m)).const_mul (s.weight s.m)).pow 2).div_const 2)).congr_deriv
  dsimp
  have hm := h.positive.ne'
  have hn : k ≠ 0 := by intro h'; simp [h'] at hk
  field_simp
  apply mul_left_cancel₀ hn
  linear_combination s.weight s.m ^ 2 * hx

theorem energy_d_pos (h : Returning s a) (hk : k^2=1) :
    0 < deriv (energy s k) a := by
  rw [(energy_d q h hk).deriv]
  exact mul_pos (Real.exp_pos _) (div_pos
    (mul_pos (neg_pos.mpr h.restoring) (sq_pos_of_ne_zero (s.weight_ne s.m))) h.positive)

end sideShot
end
end FourCycles.Slide
