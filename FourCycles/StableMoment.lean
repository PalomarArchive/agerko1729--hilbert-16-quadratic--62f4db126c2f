module

public import FourCycles.StableDrive
public import FourCycles.WeakVariation

@[expose] public section

/-!
# Positive coefficient variations along a neutral orbit

A primitive for the variational forcing, normalized to vanish at
the damping root, has the same sign as the damping.
-/

open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace FourCycles.One.Stable.Drive
variable (g : Drive) (p : Params) {y : ℝ}

theorem coefficients : ContDiff ℝ ω (fun t => Flow.coefficients (g.shift p t).field) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [Flow.coefficients,shift,Params.field] <;> fun_prop

theorem field_shift (s t : ℝ) (z : Plane) :
    (g.shift p t).field.eval z = (g.shift p s).field.eval z + (t-s) • (g.eval z.2,0) := by
  simp [Params.field_eval,shift,eval]
  ring

theorem smooth : ContDiff ℝ ω g.eval := by unfold eval;fun_prop

def J (p : Params) (y : ℝ) := Real.exp ((1+2*p.q)*Real.log y)

private theorem dJ (hy : 0 < y) : HasDerivAt (J p) (J p y * ((1+2*p.q)/y)) y := by
  exact ((Real.hasDerivAt_log hy.ne').const_mul _).exp

def H (y : ℝ) := g.eval y / J p y

private theorem cH (hy : 0 < y) : ContinuousAt (g.H p) y :=
  g.smooth.continuous.continuousAt.div (dJ p hy).continuousAt (Real.exp_ne_zero _)

def primitive (y : ℝ) := J p y * ∫ s in p.A..y, g.H p s

theorem primitive_deriv (ha : 0 < p.A) (hy : 0 < y) :
    HasDerivAt (g.primitive p) (g.eval y+(1+2*p.q)/y*g.primitive p y) y := by
  have hc : ContinuousOn (g.H p) (uIcc p.A y) :=
    fun _ h => (g.cH p ((lt_min ha hy).trans_le h.1)).continuousWithinAt
  have hm := ContinuousAt.stronglyMeasurableAtFilter (μ := volume) isOpen_Ioi (fun s hs => g.cH p hs) y hy
  have hd := intervalIntegral.integral_hasDerivAt_right hc.intervalIntegrable hm (g.cH p hy)
  convert! (dJ p hy).mul hd using 1
  unfold primitive
  rw [show J p y * g.H p y = g.eval y by exact mul_div_cancel₀ _ (Real.exp_ne_zero _)]
  ring

theorem primitive_sign (ha : 0 < p.A) (hg : ∀ y > 0, 0 < g.eval y)
    (hy : 0 < y) (hn : y ≠ p.A) : 0 < p.h y * g.primitive p y := by
  have pos {u v : ℝ} (hu : 0 < u) (h : u < v) : 0 < ∫ s in u..v, g.H p s := by
    have hk {x : ℝ} (hx : u ≤ x) : 0 < g.H p x := div_pos (hg _ (hu.trans_le hx)) (Real.exp_pos _)
    exact intervalIntegral.integral_pos h (fun _ hx => (g.cH p (hu.trans_le hx.1)).continuousWithinAt)
      (fun _ hx => (hk hx.1.le).le) ⟨u,⟨le_rfl,h.le⟩,hk le_rfl⟩
  unfold primitive Params.h
  rcases lt_or_gt_of_ne hn with h|h
  · rw [intervalIntegral.integral_symm]
    exact mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (sub_neg.mpr h) (by linarith)) hy)
      (mul_neg_of_pos_of_neg (Real.exp_pos _) (neg_neg_of_pos (pos hy h)))
  exact mul_pos (div_pos (mul_pos (sub_pos.mpr h) (by linarith)) hy)
    (mul_pos (Real.exp_pos _) (pos ha h))

variable {p} (h : Variation.Trajectory p)

theorem primitiveI (ha : 0 < p.A ∧ 0 < p.q) (t : ℝ) (ht : t ∈ Icc 0 h.T) :
    HasDerivAt (fun s => h.w s * g.primitive p (h.y s))
      (h.w t * h.Q t * g.eval (h.y t) - h.w t * (p.h (h.y t) * g.primitive p (h.y t))) t := by
  have hv := (g.primitive_deriv p ha.1 (h.upper t ht)).comp t (h.y_rate t ht)
  convert! (h.weight t ht).mul hv using 1
  rw [h.trace_eq_general ha t ht]
  dsimp only [Function.comp_apply,Variation.Trajectory.y]
  ring



theorem horizontal_pos (ha : 0 < p.A ∧ 0 < p.q)
    (hg : ∀ y > 0, 0 < g.eval y) (hq : 0 < h.Q 0) (hn : h.w h.T = 1) :
    0 < ∫ t in 0..h.T, h.w t * h.Q t * g.eval (h.y t) := by
  let k := fun t => h.w t * (p.h (h.y t) * g.primitive p (h.y t))
  have hc : ContinuousOn k (Icc 0 h.T) := by
    intro t ht
    have hv := (h.y_rate t ht).continuousAt
    have hm := (g.primitive_deriv p ha.1 (h.upper t ht)).continuousAt.comp_of_eq hv rfl
    have hd : ContinuousAt (p.h ∘ h.y) t := by
      exact ((hv.sub continuousAt_const).mul (continuousAt_const.add hv)).div hv (h.upper t ht).ne'
    exact ((h.weight t ht).continuousAt.mul (hd.mul hm)).continuousWithinAt
  have hp : 0 < ∫ t in 0..h.T, k t := by
    have hk (t : ℝ) (ht : t ∈ Icc 0 h.T) (hn : h.y t ≠ p.A) : 0 < k t :=
      mul_pos (h.positive t ht) (g.primitive_sign p ha.1 hg (h.upper t ht) hn)
    refine intervalIntegral.integral_pos h.pos hc ?_ ?_
    · intro t ht
      by_cases he : h.y t = p.A
      · simp [k,he,Params.h]
      exact (hk _ (Ioc_subset_Icc_self ht) he).le
    · obtain ⟨s,hs,hne⟩ := h.off_of_rising hq
      exact ⟨s,hs,hk s hs hne⟩
  have hi : ContinuousOn (fun t => h.w t*h.Q t*g.eval (h.y t)) (Icc 0 h.T) := h.continuous_Q.mul
    (fun t ht => (g.smooth.continuous.continuousAt.comp (h.y_rate t ht).continuousAt).continuousWithinAt)
  rw [←uIcc_of_le h.pos.le] at hi hc
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => g.primitiveI h ha t (by rwa [uIcc_of_le h.pos.le] at ht))
    (hi.intervalIntegrable.sub hc.intervalIntegrable)
  rw [intervalIntegral.integral_sub hi.intervalIntegrable hc.intervalIntegrable] at he
  have hy : h.y h.T = h.y 0 := congrArg Prod.snd h.closed
  rw [hn,h.start,hy,sub_self] at he
  rw [sub_eq_zero.mp he]
  exact hp


end FourCycles.One.Stable.Drive
end
