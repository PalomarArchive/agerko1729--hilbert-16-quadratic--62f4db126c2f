module

public import FourCycles.Perko
public import FourCycles.Pole

@[expose] public section

/-!
# Escape in physical time (the auxiliary Perko bound)

A real radial direction with nonzero velocity gives an unbounded
trajectory on a finite forward interval. We solve directly at the pole
in physical time using the bounded correction constructed in `Pole`.
-/

namespace FourCycles.Perko

noncomputable section

open Set Filter
open scoped Topology

namespace Pole

theorem quadratic_scale (F : Field) (r : ℝ) (z : Plane) :
    F.quad.eval (r • z) = r^2 • F.quad.eval z := by
  apply Prod.ext <;> dsimp [Field.quad, Field.eval, Poly.quad, Poly.eval] <;> ring

theorem direction {F : Field} (h : ¬VanishesAtInfinity F) : Nonempty (Data F) := by
  unfold VanishesAtInfinity at h
  push Not at h
  obtain ⟨v, hv, hn⟩ := h
  have hn' : v ≠ 0 := fun he => hn (by simp [he, Field.eval, Field.quad, Poly.eval, Poly.quad])
  obtain ⟨B, rfl⟩ := Frame.exists_frame v hn'
  let c := B.x (F.quad.eval B.v)
  have he : F.quad.eval B.v = c • B.v := by
    change B.y (F.quad.eval B.v) = 0 at hv
    calc
      _ = B.point c 0 := by rw [← hv, B.point_xy]
      _ = _ := by ext <;> simp [Frame.point]
  have hc : c ≠ 0 := fun h => hn (by rw [he, h, zero_smul])
  let v := c⁻¹ • B.v
  have hq : F.quad.eval v = v := by
    unfold v
    rw [quadratic_scale, he, smul_smul, pow_two, mul_assoc, inv_mul_cancel₀ hc, mul_one]
  obtain ⟨D, hD⟩ := Frame.exists_frame v (smul_ne_zero (inv_ne_zero hc) B.nonzero)
  exact chooseData D (by rw [hD]; exact hq)

variable {F : Field} (D : Data F)

def rest (ε t : ℝ) := ε^D.n - t

def clock (ε t : ℝ) := Real.log ε - Real.log (rest D ε t) / D.n

def small (ε t : ℝ) := ε * Real.exp (-clock D ε t)

theorem npos : 0 < (D.n : ℝ) := by rcases D.power with h | h <;> norm_num [h]

theorem clock_nonneg {ε t : ℝ} (ht : t ∈ Ico 0 (ε^D.n)) : 0 ≤ clock D ε t := by
  have hr : 0 < rest D ε t := sub_pos.mpr ht.2
  have hl := Real.log_le_log hr (show rest D ε t ≤ ε^D.n from sub_le_self _ ht.1)
  rw [Real.log_pow] at hl
  unfold clock
  exact sub_nonneg.mpr ((div_le_iff₀ (npos D)).mpr (by linarith))

theorem small_eq {ε t : ℝ} (hε : 0 < ε) :
    small D ε t = Real.exp (Real.log (rest D ε t) / D.n) := by
  unfold small clock
  rw [neg_sub, Real.exp_sub, Real.exp_log hε, mul_div_cancel₀ _ hε.ne']

theorem small_pow {ε t : ℝ} (hε : 0 < ε) (ht : t < ε^D.n) :
    small D ε t ^ D.n = rest D ε t := by
  rw [small_eq D hε, ← Real.exp_nat_mul, mul_div_cancel₀ _ (npos D).ne']
  exact Real.exp_log (sub_pos.mpr ht)

theorem clock_deriv {ε t : ℝ} (ht : t < ε^D.n) :
    HasDerivAt (clock D ε) (1 / ((D.n : ℝ) * rest D ε t)) t := by
  have hr : HasDerivAt (rest D ε) (-1) t := (hasDerivAt_id t).const_sub (ε^D.n)
  refine (((hr.log (sub_pos.mpr ht).ne').div_const (D.n : ℝ)).const_sub
    (Real.log ε)).congr_deriv ?_
  ring

theorem small_deriv {ε t : ℝ} (ht : t < ε^D.n) :
    HasDerivAt (small D ε) (-small D ε t / ((D.n : ℝ) * rest D ε t)) t := by
  refine ((clock_deriv D ht).neg.exp.const_mul ε).congr_deriv ?_
  dsimp only [small, Pi.neg_apply]
  ring

def trajectory (ε : ℝ) (w : Curve) (t : ℝ) : Plane :=
  (rest D ε t)⁻¹ • (D.B.v + small D ε t • atTime w (clock D ε t))

private theorem velocity (r : ℝ) (hr : r ≠ 0) (w : Plane) :
    let n := (D.n : ℝ)
    let u := D.B.v + r • w
    let dw := rhs D r w - (n - 1) • w + n • (jac F D.B.v).apply w
    (r^D.n)⁻¹ • (r • ((1/(n*r^D.n)) • dw) + (-r/(n*r^D.n)) • w) +
      (1/(r^D.n)^2) • u = F.eval ((r^D.n)⁻¹ • u) := by
  dsimp only
  have hs (s : ℝ) (z : Plane) : (lin F).apply (s • z) = s • (lin F).apply z :=
    (lin F).linear.map_smul s z
  rw [expansion, quadratic_scale, hs, quadratic, D.unit]
  unfold rhs
  rcases D.power with h | h <;> rw [h] <;> apply Prod.ext <;> dsimp <;> field_simp <;> ring

theorem trajectory_ode (ε : ℝ) (w : Curve) (hp : 0 < ε)
    (hw : ∀ s, 0 ≤ s → HasDerivAt (atTime w) (rhs D (ε*Real.exp (-s)) (atTime w s) -
      ((D.n : ℝ) - 1) • atTime w s + (D.n : ℝ) • (jac F D.B.v).apply (atTime w s)) s) :
    SolutionOn F (Ico 0 (ε^D.n)) (trajectory D ε w) := by
  intro t ht
  have hu := (hw (clock D ε t) (clock_nonneg D ht)).scomp t (clock_deriv D ht.2)
  have hy := ((small_deriv D ht.2).smul hu).const_add D.B.v
  have hs : HasDerivAt (rest D ε) (-1) t := (hasDerivAt_id t).const_sub (ε^D.n)
  have hs' := hs.inv (sub_pos.mpr ht.2).ne'
  refine (hs'.smul hy).congr_deriv ?_
  have hd : small D ε t ≠ 0 := (mul_pos hp (Real.exp_pos _)).ne'
  have hv := velocity D (small D ε t) hd (atTime w (clock D ε t))
  rw [small_pow D hp ht.2] at hv
  simpa only [trajectory, small, Function.comp_apply, Pi.inv_apply, neg_neg] using! hv

theorem trajectory_unbounded (ε : ℝ) (w : Curve) (hp : 0 < ε) :
    ¬ Bornology.IsBounded (trajectory D ε w '' Ico 0 (ε^D.n)) := by
  intro hb
  obtain ⟨M, hm⟩ := isBounded_iff_forall_norm_le.mp hb
  have hw (s : ℝ) : ‖atTime w s‖ ≤ ‖w‖ :=
    max_le_max (w.1.norm_coe_le_norm s) (w.2.norm_coe_le_norm s)
  have hn : D.n ≠ 0 := by rcases D.power with h | h <;> simp [h]
  have hc : Continuous (fun r : ℝ => r^D.n * M + r * ‖w‖) := by fun_prop
  have hsmall : ∀ᶠ r in 𝓝 (0 : ℝ), r^D.n * M + r * ‖w‖ < ‖D.B.v‖ :=
    hc.continuousAt.eventually_lt continuousAt_const (by simpa [hn] using norm_pos_iff.mpr D.B.nonzero)
  obtain ⟨r, hr, hlt⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioo 0 ε from Ioo_mem_nhdsGT hp).and
    (hsmall.filter_mono nhdsWithin_le_nhds)).exists
  let t := ε^D.n - r^D.n
  have ht : t ∈ Ico 0 (ε^D.n) :=
    ⟨sub_nonneg.mpr (pow_le_pow_left₀ hr.1.le hr.2.le _), sub_lt_self _ (pow_pos hr.1 _)⟩
  have hr' : rest D ε t = r^D.n := by simp [rest, t]
  have he : small D ε t = r := by
    rw [small_eq D hp, hr', Real.log_pow, mul_div_cancel_left₀ _ (npos D).ne', Real.exp_log hr.1]
  have hid : D.B.v = r^D.n • trajectory D ε w t - r • atTime w (clock D ε t) := by
    rw [trajectory, hr', he, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hr.1.ne'), one_smul,
      add_sub_cancel_right]
  apply hlt.not_ge
  calc
    ‖D.B.v‖ = ‖r^D.n • trajectory D ε w t - r • atTime w (clock D ε t)‖ := congrArg norm hid
    _ ≤ ‖r^D.n • trajectory D ε w t‖ + ‖r • atTime w (clock D ε t)‖ := norm_sub_le _ _
    _ ≤ r^D.n * M + r * ‖w‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (pow_pos hr.1 _).le, Real.norm_of_nonneg hr.1.le]
      exact add_le_add (mul_le_mul_of_nonneg_left (hm _ ⟨t, ht, rfl⟩) (pow_pos hr.1 _).le)
        (mul_le_mul_of_nonneg_left (hw _) hr.1.le)

end Pole

/-- A nonzero homogeneous velocity in a real radial direction forces escape. -/
theorem forward_escape : Escape := by
  intro F hf
  obtain ⟨D⟩ := Pole.direction hf
  obtain ⟨ε, w, hp, hw⟩ := Pole.correction D
  exact ⟨ε ^ D.n, pow_pos hp _, Pole.trajectory D ε w,
    Pole.trajectory_ode D ε w hp hw, Pole.trajectory_unbounded D ε w hp⟩

theorem at_infinity {F : Field} (hf : ForwardBounded F) : VanishesAtInfinity F :=
  necessary forward_escape hf

/-- The auxiliary Perko bound with retention and the two restricted counts still as hypotheses. -/
theorem perko_bound_of_counts (retain : RetentionThree) (counts : RestrictedCounts) :
    PerkoBound :=
  bound_of_inputs forward_escape retain counts

end
end FourCycles.Perko
