module

public import FourCycles.Transit
public import FourCycles.Transfer
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-!
# Energy passages associated with a periodic orbit

Along a radial section the transverse component of the field is affine.
Center the coordinate at its zero and take half the square of the signed
speed. The two half-sections then have the same constant transverse flux.
-/

open Set Filter
open scoped Topology ContDiff

namespace FourCycles.Return

noncomputable section

/-- The positive direction on the line points toward the launch. Its
length is the displacement corresponding to unit mechanical speed. -/
structure EnergyLine (F : Field) where
  origin : Plane
  dir : Plane
  k : ℝ
  nonzero : k ≠ 0
  linear : ∀ u : ℝ, wedge dir (F.eval (origin + u • dir)) = k * u

namespace EnergyLine

variable {F : Field} (l : EnergyLine F)

def point (u : ℝ) := l.origin + u • l.dir
def side (s E : ℝ) := l.point (s * Real.sqrt (2*E))

theorem side_square (s : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    l.side s (u^2/2) = l.point (s*u) := by
  rw [side, show 2 * (u^2/2) = u^2 by ring, Real.sqrt_sq hu]

theorem smooth (s : ℝ) {E : ℝ} (hE : 0 < E) :
    ContDiffAt ℝ ω (l.side s) E := by
  have h : ContDiffAt ℝ ω (fun x : ℝ => 2*x) E := contDiffAt_const.mul contDiffAt_id
  exact contDiffAt_const.add ((contDiffAt_const.mul (h.sqrt (by positivity))).smul contDiffAt_const)

theorem derivative (s : ℝ) {E : ℝ} (hE : 0 < E) :
    HasDerivAt (l.side s) ((s / Real.sqrt (2*E)) • l.dir) E := by
  have hd := (((hasDerivAt_id' E).const_mul 2).sqrt (by positivity)).const_mul s
  have he : s * (2 * 1 / (2 * Real.sqrt (2 * E))) = s / Real.sqrt (2*E) := by ring
  rw [he] at hd
  exact (hd.smul_const l.dir).const_add l.origin

theorem normalized {s E : ℝ} (hs : s^2 = 1) (hE : 0 < E) :
    flux F (l.side s) E = l.k := by
  have hw (a : ℝ) (u v : Plane) : wedge (a • u) v = a * wedge u v := by
    unfold wedge
    dsimp
    ring
  have hroot : Real.sqrt (2*E) ≠ 0 := by positivity
  unfold flux
  rw [(l.derivative s hE).deriv, hw, side, point, l.linear]
  field_simp
  rw [hs, one_mul]

end EnergyLine

variable {F : Field} {l : EnergyLine F} {E H T B : ℝ}

/-- Physical signed passages from the positive to the negative half of
an energy line. -/
abbrev EnergyArc (l : EnergyLine F) (E H B : ℝ) :=
  Transit F (l.side 1) (l.side (-1)) E H B ω

namespace EnergyArc

/-- Negative signed divergence. Equal endpoint ordinates cancel the
boundary term in the reduced clock. -/
def loss (v : EnergyArc l E H B) (x : ℝ) := -v.divergence x

theorem multiplier (v : EnergyArc l E H B) (hE : 0 < E) (hH : 0 < H) :
    deriv v.M =ᶠ[𝓝 E] fun x => Real.exp (-loss v x) := by
  simp only [loss, neg_neg]
  refine v.energy le_top ((l.smooth 1 hE).of_le le_top)
    ((l.smooth (-1) hH).of_le le_top) l.nonzero ?_ ?_
  · filter_upwards [eventually_gt_nhds hE] with x hx
    exact l.normalized (by norm_num) hx
  · filter_upwards [eventually_gt_nhds hH] with x hx
    exact l.normalized (by norm_num) hx

theorem increasing (v : EnergyArc l E H B) (hE : 0 < E) (hH : 0 < H) :
    0 < deriv v.M E := by
  rw [(multiplier v hE hH).eq_of_nhds]
  exact Real.exp_pos _

theorem smooth_loss (v : EnergyArc l E H B) (hE : 0 < E) (hH : 0 < H) :
    ContDiffAt ℝ ω (loss v) E := by
  have hd : ContDiffAt ℝ ω (deriv v.M) E := v.smooth_map.derivWithin le_top
  apply (hd.log (increasing v hE hH).ne').neg.congr_of_eventuallyEq
  filter_upwards [multiplier v hE hH] with x hx
  simp only [hx, Real.log_exp, neg_neg]

end EnergyArc

/-- The two actual trajectories and the coordinate of the given return.
The exterior trajectory is followed backwards. -/
structure EnergyPair (l : EnergyLine F) (P : ℝ → ℝ) (r E H B T : ℝ) where
  start : 0 < E
  finish : 0 < H
  time : B ∈ Ioo 0 T
  i : EnergyArc l E H B
  o : EnergyArc l E H (B-T)
  χ : ℝ → ℝ
  initial : χ r = E
  smooth : ContDiffAt ℝ 3 χ r
  regular : deriv χ r ≠ 0
  identity : i.M ∘ χ =ᶠ[𝓝 r] (o.M ∘ χ) ∘ P

variable {P : ℝ → ℝ} {r a : ℝ}

/-- Two distinct crossings in one minimal period produce an energy pair
for any regular return on the same orbit. -/
theorem energy_pair (L : Loop F) (hP : ReturnAt F (range L.z) P r)
    (hno : ∀ t ∈ Ioo 0 L.T, L.z t ≠ L.z 0) (hB : B ∈ Ioo 0 L.T)
    (hE : 0 < E) (hH : 0 < H)
    (ha : L.z a = l.side 1 E) (hb : L.z (a+B) = l.side (-1) H) :
    Nonempty (EnergyPair l P r E H B L.T) := by
  have hα : ∀ᶠ x in 𝓝 E, ContDiffAt ℝ ω (l.side 1) x :=
    (eventually_gt_nhds hE).mono fun _ hx => l.smooth 1 hx
  have hβ := l.smooth (-1) hH
  have hα' : flux F (l.side 1) E ≠ 0 := by rw [l.normalized (by norm_num) hE]; exact l.nonzero
  have hβ' : flux F (l.side (-1)) H ≠ 0 := by rw [l.normalized (by norm_num) hH]; exact l.nonzero
  let z := fun t => L.z (t+a)
  have hz : F.Solution z := L.ode.shift a
  have hz₀ : z 0 = l.side 1 E := by simpa only [z, zero_add] using ha
  have hzB : z B = l.side (-1) H := by unfold z; rw [add_comm, hb]
  have hzB' : z (B-L.T) = l.side (-1) H := by
    unfold z
    rw [← L.per (B-L.T+a), show B - L.T + a + L.T = a + B by ring, hb]
  obtain ⟨i⟩ := exists_transit hz hz₀ hzB (by simp) hα hβ hβ'
  obtain ⟨o⟩ := exists_transit hz hz₀ hzB' (by simp) hα hβ hβ'
  obtain ⟨χ, he, hc, hd, hid⟩ := transit_identity L hP hno hB ha
    (hα.self_of_nhds.of_le le_top) (hβ.of_le le_top) hα' hβ' i o
  exact ⟨⟨hE, hH, hB, i, o, χ, he, hc, hd, hid⟩⟩

theorem EnergyPair.third (s : EnergyPair l P r E H B T)
    (hP : ContDiffAt ℝ 3 P r) (hc : Contact P r) :
    EnergyArc.loss s.i E = EnergyArc.loss s.o E ∧
    deriv (EnergyArc.loss s.i) E = deriv (EnergyArc.loss s.o) E ∧
    iteratedDeriv 3 P r = (deriv s.χ r)^2 *
      (iteratedDeriv 2 (EnergyArc.loss s.o) E - iteratedDeriv 2 (EnergyArc.loss s.i) E) := by
  have hi := EnergyArc.smooth_loss s.i s.start s.finish
  have ho := EnergyArc.smooth_loss s.o s.start s.finish
  have hmi := EnergyArc.multiplier s.i s.start s.finish
  have hmo := EnergyArc.multiplier s.o s.start s.finish
  have hh := return_duration (MI := s.i.M) (MO := s.o.M)
    (ti := EnergyArc.loss s.i) (te := EnergyArc.loss s.o)
    (by rw [s.initial]; exact s.i.smooth_map.of_le le_top)
    (by rw [s.initial]; exact s.o.smooth_map.of_le le_top) s.smooth hP s.regular s.identity
    hc.fixed hc.tangent hc.flat (by rw [s.initial]; exact hi.of_le le_top)
    (by rw [s.initial]; exact ho.of_le le_top)
    (by rw [s.initial]; exact hmi) (by rw [s.initial]; exact hmo)
  simpa only [s.initial] using hh

end
end FourCycles.Return
