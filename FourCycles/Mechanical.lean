module

public import FourCycles.PerkoChart
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Damping on a periodic orbit (Lemma 2.5)

The ordinate avoids zero. We use its log absolute value as a position
coordinate and a weighted mechanical energy in physical time. Periodicity
forces a damping zero on the projection. Two different marks require zeros
in opposite half-planes.
-/

namespace FourCycles.Perko.Chart

noncomputable section

open Filter Set
open scoped Topology

def damping (c : Chart) (y : ℝ) : ℝ := c.d + c.B*y - (1 + 2*c.q)*c.g/y
def R (c : Chart) (y : ℝ) : ℝ := c.field.X.eval (-c.g/y, y)

def frame : Frame := ⟨(1, 0), (0, 1), by simp [wedge]⟩

@[simp] theorem height (z : Plane) : frame.y z = z.2 := by simp [frame, Frame.y, wedge]

variable {c : Chart} (L : Loop c.field)

abbrev y (s : ℝ) := (L.z s).2
abbrev v (s : ℝ) := (L.z s).1 + c.g / y L s
abbrev u (s : ℝ) := Real.log (y L s)

theorem y_ne_zero (s : ℝ) : y L s ≠ 0 := by
  have ht : c.field.T frame.v = 0 := by simp [field, Field.T, frame, Field.quad, Poly.quad, Poly.eval]
  have he (r : ℝ) : frame.slope c.field r = r := by
    simp [Frame.slope, Frame.point, field, frame, Field.rotation, Poly.tangent, Poly.dx]
  simpa [he] using frame.slope_ne ht L s

private theorem strict_sign {f : ℝ → ℝ} (hc : Continuous f) (h : ∀ s, f s ≠ 0) :
    (∀ s, 0 < f s) ∨ (∀ s, f s < 0) := by
  by_contra! hn
  obtain ⟨⟨l, hl⟩, ⟨r, hr⟩⟩ := hn
  obtain ⟨t, ht⟩ := intermediate_value_univ l r hc ⟨hl, hr⟩
  exact h t ht

theorem half_plane : (∀ s, 0 < y L s) ∨ (∀ s, y L s < 0) :=
  strict_sign L.continuous.snd (y_ne_zero L)

theorem y_velocity (s : ℝ) : HasDerivAt (y L) (y L s * v L s) s := by
  have he : HasDerivAt (y L) (c.field.eval (L.z s)).2 s := (L.ode s).snd
  refine he.congr_deriv ?_
  have hn := y_ne_zero L s
  unfold y at hn
  dsimp [field, Field.eval, Poly.eval, v, y]
  field_simp
  ring

theorem u_velocity (s : ℝ) : HasDerivAt (u L) (v L s) s := by
  refine ((y_velocity L s).log (y_ne_zero L s)).congr_deriv ?_
  exact mul_div_cancel_left₀ _ (y_ne_zero L s)

theorem v_velocity (s : ℝ) :
    HasDerivAt (v L) (c.q * (v L s)^2 + c.damping (y L s) * v L s + c.R (y L s)) s := by
  have he : HasDerivAt (fun t => (L.z t).1) (c.field.eval (L.z s)).1 s := (L.ode s).fst
  have hn := y_ne_zero L s
  refine (he.add ((hasDerivAt_const _ c.g).div (y_velocity L s) hn)).congr_deriv ?_
  unfold y at hn
  dsimp [v, y, damping, R, Field.eval, field, Poly.eval]
  field_simp
  ring

/-- In the positive half-plane this is the mechanical velocity of (2.3). -/
def scaled (s : ℝ) : ℝ := Real.exp (-c.q * u L s) * v L s

theorem scaled_velocity (s : ℝ) :
    HasDerivAt (scaled L) (c.damping (y L s) * scaled L s +
      Real.exp (-c.q * u L s) * c.R (y L s)) s := by
  refine (((u_velocity L s).const_mul (-c.q)).exp.mul (v_velocity L s)).congr_deriv ?_
  dsimp [scaled]
  ring

theorem trace_eq (s : ℝ) :
    c.field.trace (L.z s) = c.damping (y L s) + (1 + 2*c.q) * deriv (u L) s := by
  rw [(u_velocity L s).deriv]
  dsimp [Field.trace, Poly.dx, Poly.dy, field, damping, v, y]
  ring

private theorem periodic_deriv_zero {f : ℝ → ℝ} (hp : Function.Periodic f L.T)
    (h : Monotone f ∨ Antitone f) (s : ℝ) : deriv f s = 0 := by
  have he (t : ℝ) : f t = f s := by
    obtain ⟨u, hu, he⟩ := hp.exists_mem_Ioc L.pos t s
    rw [he]
    rcases h with h | h
    · exact le_antisymm ((h hu.2).trans_eq (hp s)) (h hu.1.le)
    · exact le_antisymm (h hu.1.le) ((hp s).symm.trans_le (h hu.2))
  exact (show IsLocalMin f s from Eventually.of_forall fun t => (he t).ge).deriv_eq_zero

/-- A Lyapunov function whose rate of change is damping times squared speed. -/
theorem periodic_energy : ∃ E : ℝ → ℝ, Function.Periodic E L.T ∧
    ∀ s, HasDerivAt E (c.damping (y L s) * (scaled L s)^2) s := by
  obtain ⟨e, hn, he⟩ : ∃ e : ℝ, e ≠ 0 ∧ ∀ t, e * Real.exp (u L t) = y L t := by
    rcases half_plane L with h | h
    · exact ⟨1, one_ne_zero, fun s => by rw [one_mul, u, Real.exp_log (h s)]⟩
    · refine ⟨-1, by norm_num, fun s => ?_⟩
      rw [u, ← Real.log_neg_eq_log, Real.exp_log (neg_pos.mpr (h s))]
      ring
  let G := fun x => Real.exp (-c.q*x)^2 * c.R (e * Real.exp x)
  have hg : Continuous G := by
    dsimp [G, R, Poly.eval]
    fun_prop (disch := exact fun x => mul_ne_zero hn (Real.exp_ne_zero x))
  let H := fun x => ∫ t in 0..x, G t
  let E := fun s => (scaled L s)^2 / 2 - H (u L s)
  refine ⟨E, (fun t => by unfold E scaled u v y; rw [L.per]), fun s => ?_⟩
  have hh := (hg.integral_hasStrictDerivAt 0 (u L s)).hasDerivAt.comp s (u_velocity L s)
  refine ((((scaled_velocity L s).pow 2).div_const 2).sub hh).congr_deriv ?_
  dsimp only [G, scaled]
  rw [he]
  ring

/-- A periodic orbit requires a damping zero on the projection. -/
theorem damping_zero : ∃ s, c.damping (y L s) = 0 := by
  by_contra! h
  obtain ⟨E, hp, hd⟩ := periodic_energy L
  have hc : Continuous (fun s => c.damping (y L s)) := by
    have hy : Continuous (y L) := L.continuous.snd
    unfold damping
    fun_prop (disch := exact y_ne_zero L)
  have hm : Monotone E ∨ Antitone E := by
    rcases strict_sign hc h with h | h
    · left
      exact monotone_of_deriv_nonneg (fun s => (hd s).differentiableAt)
        (fun s => (hd s).deriv.symm ▸ mul_nonneg (h s).le (sq_nonneg _))
    · right
      exact antitone_of_deriv_nonpos (fun s => (hd s).differentiableAt)
        (fun s => (hd s).deriv.symm ▸ mul_nonpos_of_nonpos_of_nonneg (h s).le (sq_nonneg _))
  have hz (s : ℝ) : deriv (y L) s = 0 := by
    have he := periodic_deriv_zero L hp hm s
    rw [(hd s).deriv, mul_eq_zero, sq_eq_zero_iff] at he
    have hv := (mul_eq_zero.mp (he.resolve_left (h s))).resolve_left (Real.exp_ne_zero _)
    rw [(y_velocity L s).deriv, hv, mul_zero]
  apply frame.nonconstant L (y L 0)
  intro s
  rw [height]
  exact is_const_of_deriv_eq_zero (fun t => (y_velocity L t).differentiableAt) hz s 0

/-- Each occupied nest has a damping root on its own side of the wall. -/
theorem mark_root {a : Plane} (h : a ∈ c.field.marks) :
    ∃ r : ℝ, 0 < r*a.2 ∧ c.B*r^2 + c.d*r - (1 + 2*c.q)*c.g = 0 := by
  obtain ⟨Γ, ⟨⟨z, hz, hm, ⟨T, hT, hp⟩, rfl⟩, _⟩, _, hs⟩ := h
  let L : Loop c.field := ⟨z, hz, hm, T, hT, hp⟩
  obtain ⟨s, he⟩ := damping_zero L
  have ht := frame.surrounds_level (L := L) hs
  simp only [height] at ht
  obtain ⟨⟨l, hl⟩, ⟨r, hr⟩⟩ := ht
  refine ⟨y L s, ?_, ?_⟩
  · rcases half_plane L with h | h
    · exact mul_pos (h s) ((h l).trans hl)
    · exact mul_pos_of_neg_of_neg (h s) (hr.trans (h r))
  · unfold damping at he
    have hn := y_ne_zero L s
    field_simp at he
    linarith only [he]

theorem two_marks_roots {a b : Plane} (h₁ : a ∈ c.field.marks) (h₂ : b ∈ c.field.marks)
    (hne : a ≠ b) (hq : -1/2 < c.q) (hB : c.B ≠ 0) : 0 < c.B * c.g := by
  have good {p : Plane} (h : p ∈ c.field.marks) : p ∈ c.field.good := by
    obtain ⟨Γ, hΓ, hp, hs⟩ := h
    obtain ⟨w, hw, _, he⟩ := disk_marks c.field Γ hΓ
    rwa [he p hp hs]
  have hor := good_opposite (good h₁) (good h₂) hne
  simp [field, Poly.dx] at hor
  obtain ⟨r, hr, he⟩ := mark_root h₁
  obtain ⟨s, hs, hf⟩ := mark_root h₂
  have hneg : r*s < 0 := neg_of_mul_pos_left
    (by rw [mul_mul_mul_comm]; exact mul_pos hr hs) hor.le
  have hne : r - s ≠ 0 := sub_ne_zero.mpr (fun h => by rw [h] at hneg; nlinarith only [hneg])
  have hsum : c.B*(r+s) + c.d = 0 := by
    apply (mul_eq_zero.mp (show (r-s)*(c.B*(r+s) + c.d) = 0 by
      linear_combination he - hf)).resolve_left hne
  have hprod : (1 + 2*c.q)*(c.B*c.g) = -(c.B^2*(r*s)) := by
    linear_combination c.B*r*hsum - c.B*he
  apply pos_of_mul_pos_right (a := 1 + 2*c.q) _ (by linarith)
  rw [hprod]
  exact neg_pos.mpr (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hB) hneg)

end
end FourCycles.Perko.Chart
