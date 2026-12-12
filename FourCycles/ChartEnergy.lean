module

public import FourCycles.EnergyTransit
public import FourCycles.RegularNests
public import FourCycles.ObliqueCharts

@[expose] public section

/-!
# Physical energy coordinates on the old and projected sections

The unit of speed may be chosen at each row. In the original saddle
chart it is the mechanical unit from the two physical excursions.
-/

open Set Filter
open scoped Topology ContDiff

namespace FourCycles

noncomputable section
open Return

/-- At the reference launch, integrate trace directly on the original
trajectory, including a signed backward passage. -/
theorem Return.EnergyArc.reference {F : Field} {l : EnergyLine F} {E H B a : ℝ}
    (v : EnergyArc l E H B) (L : Loop F) (ha : L.z a = l.side 1 E) :
    EnergyArc.loss v E = -(∫ t in a..B+a, F.trace (L.z t)) := by
  unfold EnergyArc.loss Transit.divergence
  rw [v.duration]
  congr 1
  have he : (∫ t in 0..B, F.trace (v.flow (E,t))) = ∫ t in 0..B, F.trace (L.z (t+a)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    exact congrArg F.trace (v.toWindow.agrees (z := fun t => L.z (t+a))
      (by simpa using ha) (L.ode.shift a) (ordConnected_Ioo.uIcc_subset v.zero v.stop ht))
  rw [he, intervalIntegral.integral_comp_add_right (fun s => F.trace (L.z s)), zero_add]

namespace Return.EnergyLine

/-- Energy section at ordinate `Y` in a chart with vertical component
`x y + g`. The signed speed increases by one when x increases by b. -/
def horizontal {F : Field} {Y g b : ℝ} (hY : Y ≠ 0) (hb : b ≠ 0)
    (hv : ∀ x, (F.eval (x,Y)).2 = x*Y+g) : EnergyLine F where
  origin := (-g/Y, Y)
  dir := (b, 0)
  k := b^2 * Y
  nonzero := mul_ne_zero (pow_ne_zero _ hb) hY
  linear u := by
    have he : (-g/Y, Y) + u • (b, 0) = (-g/Y + u*b, Y) := by ext <;> simp
    rw [he]
    unfold wedge
    rw [hv]
    dsimp
    field_simp
    ring

theorem horizontal_point {F : Field} {Y g b : ℝ} (hY : Y ≠ 0) (hb : b ≠ 0)
    (hv : ∀ x, (F.eval (x,Y)).2 = x*Y+g) (u : ℝ) :
    (horizontal hY hb hv).point u = (-g/Y + u*b, Y) := by
  ext <;> simp [point, horizontal]

end Return.EnergyLine

namespace Oblique

variable (p : Params) (r : ℝ) {Y b : ℝ}

def direction (b : ℝ) : Plane := (r * (b / c p r), b / c p r)

private theorem direction_lin (hc : c p r ≠ 0) (b : ℝ) :
    lin p r (direction p r b) = (b, 0) := by
  ext
  · simp only [lin, direction]
    field_simp
    unfold c Params.k
    ring
  · simp [lin, direction]

private theorem unchart_shift (x Y u b : ℝ) :
    unchart p r (x, Y) + u • direction p r b = unchart p r (x+u*b, Y) := by
  ext <;> dsimp [direction, unchart] <;> ring

/-- Pulling the energy section back to the original field preserves
the ratio of endpoint fluxes. The determinant affects both equally. -/
def energyLine (hr : p.k*r^2-r=p.C) (hc : c p r ≠ 0) (hY : Y ≠ 0)
    (hb : b ≠ 0) : EnergyLine p.field where
  origin := unchart p r (-G p r/Y, Y)
  dir := direction p r b
  k := b^2 * Y / |c p r|
  nonzero := div_ne_zero (mul_ne_zero (pow_ne_zero _ hb) hY) (abs_ne_zero.mpr hc)
  linear u := by
    rw [unchart_shift]
    let z := unchart p r (-G p r/Y + u*b, Y)
    have hd := lin_wedge p r (direction p r b) (p.field.eval z)
    have hv := vertical p r hr hc z
    rw [show chart p r z = (-G p r/Y + u*b, Y) from chart_unchart p r hc _] at hv
    rw [direction_lin p r hc] at hd
    have he : |c p r| * wedge (direction p r b) (p.field.eval z) = b^2 * Y * u := by
      rw [← hd]
      unfold wedge
      rw [hv]
      dsimp
      field_simp
      ring
    rw [div_mul_eq_mul_div, eq_div_iff (abs_ne_zero.mpr hc), mul_comm]
    exact he

theorem energyLine_point (hr : p.k*r^2-r=p.C) (hc : c p r ≠ 0) (hY : Y ≠ 0)
    (hb : b ≠ 0) (u : ℝ) :
    chart p r ((energyLine p r hr hc hY hb).point u) = (-G p r/Y + u*b, Y) := by
  change chart p r (unchart p r (-G p r/Y,Y) + u • direction p r b) = _
  rw [unchart_shift, chart_unchart p r hc]

end Oblique

namespace Saddle

/-- The outgoing speed is the negative of the physical velocity. -/
def energyLine (p : Params) (hp : p.saddleRange) : EnergyLine p.field :=
  EnergyLine.horizontal (g := p.A*p.t) (b := -p.A / S p p.A) hp.1.ne'
    (div_ne_zero (neg_ne_zero.mpr hp.1.ne') (S_pos p hp.1).ne') (by
      intro x
      rw [Params.field_eval]
      rfl)

namespace TwoArcs

variable {p : Params} {L : Loop p.field} (d : TwoArcs p L) (hp : p.saddleRange)

theorem section_point {t : ℝ} (hy : d.y t = p.A) :
    L.z t = (energyLine p hp).point (-d.v t) := by
  unfold energyLine
  rw [EnergyLine.horizontal_point, v, d.dy_eq, hy]
  have hA := hp.1.ne'
  have hS := (S_pos p hp.1).ne'
  apply Prod.ext
  · dsimp
    field_simp
    ring
  · exact hy

def launchEnergy := (d.paired hp).i.p.speed 0 ^ 2 / 2
def returnEnergy := (d.paired hp).i.n.speed 0 ^ 2 / 2

theorem launch_point : L.z (d.fallTime p.A) = (energyLine p hp).side 1 (d.launchEnergy hp) := by
  have hy := d.down.ordinate _ ⟨d.middle.1.le, d.middle.2.le⟩
  have hs := (d.inner hp).speed_zero d.down
  change (d.paired hp).i.p.speed 0 = (-1) * d.v (d.fallTime p.A) at hs
  rw [launchEnergy, EnergyLine.side_square _ _ (d.paired hp).i.p_pos.le, one_mul, hs, neg_one_mul]
  exact d.section_point hp hy

theorem return_point : L.z (d.riseTime p.A) = (energyLine p hp).side (-1) (d.returnEnergy hp) := by
  have hy := d.up.ordinate _ ⟨d.middle.1.le, d.middle.2.le⟩
  have hs := (d.inner hp).speed_zero d.up
  change (d.paired hp).i.n.speed 0 = 1 * d.v (d.riseTime p.A) at hs
  rw [returnEnergy, EnergyLine.side_square _ _ (d.paired hp).i.n_pos.le, hs, one_mul, neg_one_mul]
  exact d.section_point hp hy

/-- Time spent below the damping root along the forward orbit. -/
def below := d.riseTime p.A - d.fallTime p.A + L.T

theorem below_mem (hno : ∀ t ∈ Ioo 0 L.T, L.z t ≠ L.z 0) : d.below ∈ Ioo 0 L.T := by
  have h₁ : SurjOn d.y (Icc d.a d.b) (Icc d.lo d.hi) :=
    intermediate_value_Icc d.ab.le d.y_cont.continuousOn
  have h₂ : SurjOn d.y (Icc d.b d.c) (Icc d.lo d.hi) := by
    rw [← d.cy]
    exact intermediate_value_Icc' d.bc.le d.y_cont.continuousOn
  have hA : p.A ∈ Icc d.lo d.hi := ⟨d.middle.1.le, d.middle.2.le⟩
  have hL : d.riseTime p.A ∈ Icc d.a d.b := h₁.mapsTo_invFunOn hA
  have hR : d.fallTime p.A ∈ Icc d.b d.c := h₂.mapsTo_invFunOn hA
  have hy : d.y (d.riseTime p.A) = p.A := d.up.ordinate _ hA
  have hla : d.a < d.riseTime p.A := lt_of_le_of_ne hL.1 (fun he =>
    d.middle.1.ne ((congrArg d.y he).trans hy))
  have hlb : d.riseTime p.A < d.b := lt_of_le_of_ne hL.2 (fun he =>
    d.middle.2.ne (hy.symm.trans (congrArg d.y he)))
  unfold below
  constructor <;> linarith [d.period_eq hno, hR.1, hR.2]

/-- The old chart's physical return as two analytic energy maps. -/
theorem energy_pair {P : ℝ → ℝ} {r : ℝ} (hP : ReturnAt p.field (range L.z) P r)
    (hno : ∀ t ∈ Ioo 0 L.T, L.z t ≠ L.z 0) :
    Nonempty (EnergyPair (energyLine p hp) P r (d.launchEnergy hp) (d.returnEnergy hp) d.below L.T) := by
  have h₁ := (d.paired hp).i.p_pos
  have h₂ := (d.paired hp).i.n_pos
  apply Return.energy_pair L hP hno (d.below_mem hno)
    (by unfold launchEnergy; positivity) (by unfold returnEnergy; positivity)
    (d.launch_point hp)
  rw [show d.fallTime p.A + d.below = d.riseTime p.A + L.T by unfold below; ring, L.per]
  exact d.return_point hp

/-- Both trace durations coincide with the physical folded durations,
individually at the given launch. -/
theorem energy_durations {P : ℝ → ℝ} {r : ℝ}
    (hno : ∀ t ∈ Ioo 0 L.T, L.z t ≠ L.z 0)
    (s : EnergyPair (energyLine p hp) P r (d.launchEnergy hp) (d.returnEnergy hp) d.below L.T) :
    EnergyArc.loss s.i (d.launchEnergy hp) = (d.paired hp).i.duration ∧
    EnergyArc.loss s.o (d.launchEnergy hp) = (d.paired hp).e.duration := by
  let a := d.riseTime p.A
  let b := d.fallTime p.A
  have hi : EnergyArc.loss s.i (d.launchEnergy hp) = -(∫ t in b..a+L.T, d.trace t) := by
    rw [EnergyArc.reference s.i L (d.launch_point hp),
      show d.below + d.fallTime p.A = a + L.T by unfold below a; ring]
    rfl
  have ho : EnergyArc.loss s.o (d.launchEnergy hp) = ∫ t in a..b, d.trace t := by
    rw [EnergyArc.reference s.o L (d.launch_point hp),
      show d.below - L.T + d.fallTime p.A = a by unfold below a; ring,
      ← intervalIntegral.integral_symm]
    rfl
  have hA : p.A ∈ Icc d.lo d.hi := ⟨d.middle.1.le, d.middle.2.le⟩
  have hya : d.y a = p.A := d.up.ordinate _ hA
  have hyb : d.y b = p.A := d.down.ordinate _ hA
  have hint (x y : ℝ) : IntervalIntegrable d.trace MeasureTheory.volume x y :=
    d.trace_cont.intervalIntegrable x y
  have h₁ := intervalIntegral.integral_add_adjacent_intervals (hint d.a a) (hint a b)
  have h₂ := intervalIntegral.integral_add_adjacent_intervals (hint a b) (hint b (a+L.T))
  have hper : Function.Periodic d.trace L.T := fun t => congrArg p.field.trace (L.per t)
  have he : (d.paired hp).e.duration = ∫ t in a..b, d.trace t := by
    change ((d.outer hp).flight hp.2.2.2).duration = _
    rw [Wing.duration, show right p (d.outer hp).h = d.hi from right_inv p hp d.middle.2.le,
      d.fall_end.2, d.rise_end.2]
    change d.clock b - d.clock d.b + d.clock d.b - d.clock a = _
    unfold clock
    rw [hya, hyb]
    linarith only [h₁]
  have hgap : (d.paired hp).e.duration - (d.paired hp).i.duration = ∫ t in a..a+L.T, d.trace t := by
    rw [d.paired_duration hp, hper.intervalIntegral_add_eq a d.a,
      show d.a + L.T = d.c by linarith [d.period_eq hno]]
    rfl
  exact ⟨by linarith only [hi, he, hgap, h₂], ho.trans he.symm⟩

end TwoArcs
end Saddle
end
end FourCycles
