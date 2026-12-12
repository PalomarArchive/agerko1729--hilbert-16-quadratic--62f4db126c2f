module

public import FourCycles.Visits

@[expose] public section

/-!
# A physical return represented by energy passages in a second chart

The rising crossing is the launch in the oblique charts. Reversing
chart time interchanges the upper and lower passages in the return.
-/

open Set Filter
open scoped Topology ContDiff

namespace FourCycles

noncomputable section

namespace Conjugacy
variable {F G : Field} (e : Conjugacy F G) (L : Loop F)

/-- Change chart and time on the entire periodic trajectory. -/
def tour : Loop G where
  z := fun t => e.map (L.z (e.scale*t))
  ode := e.solution L.ode
  moves := by
    obtain ⟨s,t,h⟩ := L.moves
    refine ⟨s/e.scale,t/e.scale,?_⟩
    simpa only [mul_div_cancel₀ _ e.nz] using e.map.injective.ne h
  T := |L.T/e.scale|
  pos := abs_pos.mpr (div_ne_zero L.pos.ne' e.nz)
  per := by
    have hp : Function.Periodic (fun t => e.map (L.z (e.scale*t))) (L.T/e.scale) := by
      intro t
      simp only [mul_add, mul_div_cancel₀ _ e.nz, L.per _]
    rcases le_total 0 (L.T/e.scale) with h | h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_nonpos h]; exact hp.neg

theorem tour_period : |e.scale| * (e.tour L).T = L.T := by
  change |e.scale| * |L.T/e.scale| = L.T
  rw [← abs_mul, mul_div_cancel₀ _ e.nz, abs_of_pos L.pos]

theorem tour_primitive (hno : ∀ t ∈ Ioo 0 L.T, L.z t ≠ L.z 0) :
    ∀ t ∈ Ioo 0 (e.tour L).T, (e.tour L).z t ≠ (e.tour L).z 0 := by
  intro t ht he
  have h : L.z (e.scale*t) = L.z 0 := by simpa using e.map.injective he
  have hh : |e.scale*t| < L.T := by
    rw [abs_mul, abs_of_pos ht.1, ← e.tour_period L]
    exact mul_lt_mul_of_pos_left ht.2 (abs_pos.mpr e.nz)
  rcases lt_or_gt_of_ne (mul_ne_zero e.nz ht.1.ne') with hn | hp
  · rw [abs_of_neg hn] at hh
    exact hno (e.scale*t+L.T) ⟨by linarith, by linarith⟩ ((L.per _).trans h)
  · exact hno _ ⟨hp, (le_abs_self _).trans_lt hh⟩ h

theorem tour_range : range (e.tour L).z = e.map '' range L.z := by
  ext p
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨_, mem_range_self _,rfl⟩
  · rintro ⟨_,⟨s,rfl⟩,rfl⟩
    refine ⟨s/e.scale, ?_⟩
    change e.map (L.z (e.scale*(s/e.scale))) = _
    rw [mul_div_cancel₀ _ e.nz]

end Conjugacy

namespace Response
open Return
variable {F : Field} {c : Perko.Chart}

/-- Mechanical velocity units, with positive launch. -/
def upperSide (c : Perko.Chart) (m : ℝ) : Side c := ⟨m,1,one_ne_zero,1,by norm_num⟩
def lowerSide (c : Perko.Chart) (m : ℝ) : Side c := ⟨m,1,one_ne_zero,-1,by norm_num⟩

/-- Physical data prior to excluding the other damping root. -/
structure ChartPair (a : Conjugacy F c.field) (l : EnergyLine F) (m : ℝ) (L : Loop F) where
  rows : Visits (a.tour L)
  middle : m ∈ Ioo rows.l rows.h
  analytic : ContDiff ℝ ω a.map
  energies : (upperSide c m).normalized a l

namespace ChartPair
variable {a : Conjugacy F c.field} {l : EnergyLine F} {m : ℝ} {L : Loop F}
  (v : ChartPair a l m L)

def upper := v.rows.upper (upperSide c m) v.middle rfl
def lower := v.rows.lower (lowerSide c m) v.middle rfl
def launch := v.rows.u m
def land := v.rows.d m
def z (t : ℝ) := (a.tour L).z (t+v.launch)
def p := (upperSide c m).v ((a.tour L).z v.launch)
def n := -(upperSide c m).v ((a.tour L).z v.land)
def E := v.p^2/2
def H := v.n^2/2
def U := v.land - v.launch
def D := v.U - (a.tour L).T
def B := if 0 < a.scale then a.scale*v.U else a.scale*v.D

include v in
theorem pos : 0 < m := v.rows.low.trans v.middle.1
theorem rising : ((a.tour L).z v.launch).2 = m := v.rows.uy _ (Ioo_subset_Icc_self v.middle)
theorem falling : ((a.tour L).z v.land).2 = m := v.rows.dy _ (Ioo_subset_Icc_self v.middle)

theorem speeds : 0 < v.p ∧ 0 < v.n := by
  have hp : 0 < ((a.tour L).z v.launch).2 := v.rising.symm ▸ v.pos
  have hn : 0 < ((a.tour L).z v.land).2 := v.falling.symm ▸ v.pos
  refine ⟨((upperSide c m).sign hp).1.mpr ?_, neg_pos.mpr (((upperSide c m).sign hn).2.mpr ?_)⟩
  · simpa only [upperSide,one_mul,launch] using v.rows.uv _ v.middle
  · simpa only [upperSide,one_mul,land] using v.rows.dv _ v.middle

theorem energies_pos : 0 < v.E ∧ 0 < v.H :=
  ⟨div_pos (sq_pos_of_pos v.speeds.1) zero_lt_two, div_pos (sq_pos_of_pos v.speeds.2) zero_lt_two⟩

theorem time : v.U ∈ Ioo 0 (a.tour L).T := v.rows.times (upperSide c m) v.middle

theorem times :
    (0 < a.scale → v.B = a.scale*v.U ∧ v.B-L.T = a.scale*v.D) ∧
    (a.scale < 0 → v.B = a.scale*v.D ∧ v.B-L.T = a.scale*v.U) := by
  have he := a.tour_period L
  constructor
  · intro hp
    rw [abs_of_pos hp] at he
    rw [B, ite_eq_left hp, D, mul_sub, he]
    exact ⟨rfl,rfl⟩
  · intro hn
    rw [abs_of_neg hn, neg_mul] at he
    rw [B, ite_eq_right hn.not_gt, D]
    exact ⟨rfl, by linarith⟩

theorem inside : v.B ∈ Ioo 0 L.T := by
  have hn : v.D < 0 := sub_neg.mpr v.time.2
  rcases lt_or_gt_of_ne a.nz with h | h
  · obtain ⟨h₁,h₂⟩ := v.times.2 h
    exact ⟨h₁.symm ▸ mul_pos_of_neg_of_neg h hn, sub_neg.mp (h₂.symm ▸ mul_neg_of_neg_of_pos h v.time.1)⟩
  · obtain ⟨h₁,h₂⟩ := v.times.1 h
    exact ⟨h₁.symm ▸ mul_pos h v.time.1, sub_neg.mp (h₂.symm ▸ mul_neg_of_pos_of_neg h hn)⟩

include v in
theorem point {p : Plane} (hy : p.2 = m) : p = a.map (l.point ((upperSide c m).v p)) := by
  obtain ⟨hx,hv⟩ := v.energies ((upperSide c m).v p)
  change _ = m at hx
  have he : (a.map (l.point ((upperSide c m).v p))).2 = p.2 := hx.trans hy.symm
  generalize a.map (l.point ((upperSide c m).v p)) = q at he hv ⊢
  refine Prod.ext ?_ he.symm
  unfold Side.v at hv
  rw [he] at hv
  exact (add_right_cancel (mul_left_cancel₀ ((upperSide c m).weight_ne _) hv)).symm

theorem begin_visit : (a.tour L).z v.launch = a.map (l.side 1 v.E) := by
  rw [E, l.side_square _ v.speeds.1.le, one_mul]
  exact v.point v.rising

theorem end_visit : (a.tour L).z v.land = a.map (l.side (-1) v.H) := by
  rw [H, l.side_square _ v.speeds.2.le, neg_one_mul, n, neg_neg]
  exact v.point v.falling

theorem origin : v.z 0 = a.map (l.side 1 v.E) := by rw [z, zero_add, v.begin_visit]

theorem terminal : L.z (a.scale*v.launch + v.B) = l.side (-1) v.H := by
  have hd : L.z (a.scale*v.land) = l.side (-1) v.H := a.map.injective v.end_visit
  rcases lt_or_gt_of_ne a.nz with h | h
  · have he : a.scale * v.launch + v.B = a.scale*v.land + L.T := by
      have ht := (v.times.2 h).2
      unfold U at ht; linarith
    rw [he, L.per, hd]
  · rw [(v.times.1 h).1, U, ← mul_add, add_sub_cancel, hd]

theorem pair {P : ℝ → ℝ} {r : ℝ}
    (hP : ReturnAt F (range L.z) P r) (hno : ∀ t ∈ Ioo 0 L.T, L.z t ≠ L.z 0) :
    Nonempty (EnergyPair l P r v.E v.H v.B L.T) :=
  Return.energy_pair L hP hno v.inside v.energies_pos.1 v.energies_pos.2
    (a.map.injective v.begin_visit) v.terminal

theorem upper_times : v.upper.u 0 = v.launch ∧ v.upper.d 0 = v.land := by
  change v.rows.u (m+1*0) = _ ∧ v.rows.d (m+1*0) = _
  simp [launch,land]

theorem lower_times : v.lower.u 0 = v.launch ∧ v.lower.d 0 = v.land-(a.tour L).T := by
  change v.rows.u (m+(-1)*0) = _ ∧ v.rows.d (m+(-1)*0)-(a.tour L).T = _
  simp [launch,land]

/-- These signs can be supplied independently. The comparison data
for the unmarked side do not require excluding another zero on the
marked side. -/
def above : Prop := ∀ y ∈ Ioc m v.rows.h, c.damping y < 0

def below : Prop := ∀ y ∈ Ico v.rows.l m, 0 < c.damping y

def upperGeometry (ha : v.above) : (upperSide c m).Excursion v.z v.U := by
  have hd (x : ℝ) (hx : x ∈ Ioc 0 v.upper.h) : 0 < (upperSide c m).a x := by
    change x ∈ Ioc 0 (v.rows.h-m) at hx
    have hh : c.damping (m+x) < 0 := ha _ ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hp := add_pos v.pos hx.1
    simp only [Side.a, Side.y, upperSide, Side.weight, one_mul, neg_one_mul]
    exact div_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos (Real.exp_pos _)) hh) hp
  have h := v.upper.forward hd zero_lt_one
  rw [v.upper_times.1, v.upper_times.2] at h
  exact h

def lowerGeometry (ha : v.below) : (lowerSide c m).Excursion v.z v.D := by
  have hd (x : ℝ) (hx : x ∈ Ioc 0 v.lower.h) : 0 < (lowerSide c m).a x := by
    change x ∈ Ioc 0 (m-v.rows.l) at hx
    have hl : v.rows.l ≤ m-x := by linarith [hx.2]
    have hh := ha _ ⟨hl, sub_lt_self _ hx.1⟩
    simp only [Side.a, Side.y, lowerSide, Side.weight, one_mul, neg_neg, neg_one_mul, ← sub_eq_add_neg]
    exact div_pos (mul_pos (Real.exp_pos _) hh) (v.rows.low.trans_le hl)
  have h := v.lower.forward hd zero_lt_one
  rw [v.lower_times.1, v.lower_times.2, sub_right_comm] at h
  exact h

variable {T : ℝ}

def upperArc (u : EnergyArc l v.E v.H T) (ht : a.scale*v.U = T) (ha : v.above) :
    Cubic.Arc u.M v.E :=
  Side.passageArc (v.upperGeometry ha) a v.energies v.analytic u v.energies_pos.1 v.energies_pos.2
    ((a.tour L).ode.shift v.launch) v.origin ht

def lowerArc (u : EnergyArc l v.E v.H T) (ht : a.scale*v.D = T) (ha : v.below) :
    Cubic.Arc u.M v.E :=
  Side.passageArc (v.lowerGeometry ha) a v.energies v.analytic u v.energies_pos.1 v.energies_pos.2
    ((a.tour L).ode.shift v.launch) v.origin ht

end ChartPair
end Response
end
end FourCycles
