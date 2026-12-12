module

public import FourCycles.ShiftedChart
public import FourCycles.ShotChart

@[expose] public section

/-! # Changing coordinates of a monotone shot -/

namespace FourCycles.Source.Shift
open Set Filter Saddle Response Perko Slide
open scoped Topology
noncomputable section
variable {p : Params} {s y : ℝ}

theorem forward_velocity (hs : 0 < s) (z : Plane) :
    (shift p s).field.eval (rescale s z) = s • rescale s ((Saddle.chart p).field.eval z) := by
  apply Prod.ext <;> dsimp [Field.eval,Chart.field,shift,Saddle.chart,Poly.eval,rescale] <;>
    generalize p.A/(1+2*p.q)=g <;> field_simp; ring

theorem zero_turn {c d : Chart} (he : c.g=d.g) (_hs : 0 < s) (y : ℝ) :
    rescale s (turn c y)=turn d (y/s) := by
  unfold rescale turn
  rw [he,div_div_eq_mul_div]
  dsimp only
  congr 1
  ring

theorem rescale_deriv (s : ℝ) (z : Plane) :
    HasFDerivAt (rescale s) (matrix s).linear z := by
  rw [← funext (apply_matrix s)]
  exact (matrix s).linear.hasFDerivAt

def scaledShot {F G : Field} {c d : Chart} (he : c.g=d.g) (hs : 0 < s)
    (hv : ∀ z, G.eval (rescale s z)=s • rescale s (F.eval z))
    (a : Shot F (turn c y) s) : Shot G (turn d (y/s)) 1 where
  z t := rescale s (a.z (s*t))
  d := a.d/s
  pos := div_pos a.pos hs
  ode t ht := by
    have hu : s*t ∈ Icc 0 a.d := ⟨mul_nonneg hs.le ht.1,by linarith only [(le_div_iff₀ hs).mp ht.2]⟩
    have ha := (rescale_deriv s (a.z (s*t))).comp_hasDerivAt (s*t) (a.ode _ hu)
    have hb := ha.scomp t ((hasDerivAt_id t).const_mul s)
    rw [mul_one] at hb
    rw [hv,← apply_matrix s (F.eval _)]
    exact hb
  start := by rw [mul_zero,a.start,zero_turn he hs]
  endrow := by rw [mul_div_cancel₀ _ hs.ne',rescale,a.endrow,div_self hs.ne']
  forward t ht := by
    have hu : s*t ∈ Ioc 0 a.d := ⟨mul_pos hs ht.1,by linarith only [(le_div_iff₀ hs).mp ht.2]⟩
    have ha := a.forward _ hu
    rw [hv]
    change 0 < (1-y/s)*(s*((F.eval (a.z (s*t))).2/s))
    rw [mul_div_cancel₀ _ hs.ne',show 1-y/s=(s-y)/s by field_simp,div_mul_eq_mul_div]
    exact div_pos ha hs

def rescaleShot {c d : Chart} (he : c.g=d.g) (hs : 0 < s)
    (hv : ∀ z, d.field.eval (rescale s z)=s • rescale s (c.field.eval z))
    (a : Shot c.field (turn c y) s) : Shot d.field (turn d (y/s)) 1 :=
  scaledShot he hs hv a

theorem end_shot {c d : Chart} (he : c.g=d.g) (hs : 0 < s)
    (hv : ∀ z, d.field.eval (rescale s z)=s • rescale s (c.field.eval z))
    (a : Shot c.field (turn c y) s) :
    (rescaleShot he hs hv a).z (rescaleShot he hs hv a).d=rescale s (a.z a.d) := by
  change rescale s (a.z (s*(a.d/s)))=_
  rw [mul_div_cancel₀ _ hs.ne']

def forwardShot (hs : 0 < s) (a : Shot (Saddle.chart p).field (turn (Saddle.chart p) y) s) :
    Shot (shift p s).field (turn (shift p s) (y/s)) 1 :=
  rescaleShot (c := Saddle.chart p) rfl hs (forward_velocity hs) a

def backShot (hs : 0 < s) (a : Shot (Saddle.chart p).back.field (turn (Saddle.chart p).back y) s) :
    Shot (shift p s).back.field (turn (shift p s).back (y/s)) 1 :=
  rescaleShot (c := (Saddle.chart p).back) rfl hs (back_velocity hs) a

theorem shots (hp : p.saddleRange) (hq : 0 < p.q) (hr : ∀ y ∈ Ioc 0 p.A, 0 < p.R y)
    (hs : s ∈ Icc 0 p.A) (hy : y ∈ Ioo 0 1) :
    Nonempty (Shot (shift p s).field (turn (shift p s) y) 1) ∧
    Nonempty (Shot (shift p s).back.field (turn (shift p s).back y) 1) := by
  have hlt : 1*y < 1*(1:ℝ) := by simpa only [one_mul] using hy.2
  have hsign (z : ℝ) (hz : z ∈ uIcc y 1) : 0 < z ∧ 0 < 1*(shift p s).R z := by
    rw [uIcc_of_le hy.2.le] at hz
    rw [one_mul]
    exact ⟨hy.1.trans_le hz.1,restoring_pos hp hq hr hs ⟨hy.1.trans_le hz.1,hz.2⟩⟩
  refine ⟨shot_exists hlt hsign,shot_exists hlt ?_⟩
  intro z hz
  rw [Chart.back_force]
  exact hsign z hz

end
end FourCycles.Source.Shift
