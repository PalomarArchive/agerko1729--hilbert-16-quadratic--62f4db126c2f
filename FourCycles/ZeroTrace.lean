module

public import FourCycles.Blowup
public import FourCycles.AnalyticRay
public import FourCycles.NestAnnulus

@[expose] public section

/-! # Linear comparison at a zero-trace equilibrium -/

namespace FourCycles.Confinement
open Set Filter
open Retention (jac)
open scoped Topology ContDiff
noncomputable section

def freq (F : Field) (a : Plane) := Real.sqrt (F.det a)
def turnTime (F : Field) (a : Plane) := 2 * Real.pi / freq F a

def spin (F : Field) (a u : Plane) (t : ℝ) :=
  Real.cos (freq F a*t) • u + (Real.sin (freq F a*t) / freq F a) • jac F a u

structure ZeroTrace (F : Field) (a : Plane) : Prop where
  trace : F.trace a = 0
  det : 0 < F.det a

namespace ZeroTrace
variable {F : Field} {a : Plane} (h : ZeroTrace F a)
include h

theorem wpos : 0 < freq F a := Real.sqrt_pos.2 h.det
theorem Tpos : 0 < turnTime F a := div_pos (by positivity) h.wpos
theorem wT : freq F a * turnTime F a = 2 * Real.pi :=
  mul_div_cancel₀ _ h.wpos.ne'
theorem wsq : freq F a ^ 2 = F.det a := Real.sq_sqrt h.det.le
theorem ynz : F.Y.dx a ≠ 0 := by
  intro hh
  have ht := h.trace
  have hd := h.det
  unfold Field.trace at ht
  unfold Field.det at hd
  rw [hh,show F.Y.dy a = - F.X.dx a by linarith] at hd
  nlinarith only [hd,sq_nonneg (F.X.dx a)]

theorem jacJac (u : Plane) : jac F a (jac F a u) = -freq F a ^ 2 • u := by
  have ht := h.trace
  unfold Field.trace at ht
  rw [h.wsq]
  ext <;> simp [jac,Field.det,show F.Y.dy a = - F.X.dx a by linarith] <;> ring

theorem ode (u : Plane) : (zoom F a 0).Solution (spin F a u) := by
  intro t
  have hd := (hasDerivAt_id t).const_mul (freq F a)
  have hz := (hd.cos.smul_const u).fun_add ((hd.sin.div_const (freq F a)).smul_const (jac F a u))
  have hj (x y : ℝ) (v : Plane) :
      jac F a (x • u + y • v) = x • jac F a u + y • jac F a v := by
    ext <;> simp [jac] <;> ring
  rw [zoom_zero,spin,hj,h.jacJac,smul_smul,add_comm]
  convert! hz using 1
  simp only [id_eq,mul_one,mul_div_cancel_right₀ _ h.wpos.ne']
  congr 2
  field_simp

omit h in
@[simp] theorem start (u : Plane) : spin F a u 0 = u := by simp [spin]

theorem stop (u : Plane) : spin F a u (turnTime F a) = u := by
  simp [spin,h.wT]

theorem half (u : Plane) : spin F a u (turnTime F a/2) = -u := by
  rw [spin,← mul_div_assoc,h.wT,show 2*Real.pi/2 = Real.pi by ring]
  simp

theorem quarter (u : Plane) :
    spin F a u (turnTime F a/4) = (1/freq F a) • jac F a u := by
  rw [spin,← mul_div_assoc,h.wT,show 2*Real.pi/4 = Real.pi/2 by ring]
  simp

theorem opposite (u : Plane) (t : ℝ) :
    spin F a u (t+turnTime F a/2) = -spin F a u t := by
  simp only [spin,mul_add,← mul_div_assoc,h.wT,show 2*Real.pi/2 = Real.pi by ring,
    Real.sin_add_pi,Real.cos_add_pi,neg_div,neg_smul,neg_add_rev]
  exact add_comm _ _

theorem bipolar {u : Plane} (hu : u ≠ 0) :
    ∃ t ∈ Icc 0 (turnTime F a), ∃ s ∈ Icc 0 (turnTime F a),
      (spin F a u t).2 < 0 ∧ 0 < (spin F a u s).2 := by
  have hT := h.Tpos
  have hex : ∃ t ∈ Icc 0 (turnTime F a/2), (spin F a u t).2 ≠ 0 := by
    by_cases hh : u.2 = 0
    · have hx : u.1 ≠ 0 := fun h' => hu (Prod.ext h' hh)
      refine ⟨turnTime F a/4,⟨by linarith,by linarith⟩,?_⟩
      simp [h.quarter,jac,hh,h.wpos.ne',h.ynz,hx]
    · exact ⟨0,⟨le_rfl,by linarith⟩,by simpa⟩
  obtain ⟨t,ht,hn⟩ := hex
  have h₁ : t ∈ Icc 0 (turnTime F a) := ⟨ht.1,by linarith [ht.2]⟩
  have h₂ : t + turnTime F a/2 ∈ Icc 0 (turnTime F a) :=
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  rcases lt_or_gt_of_ne hn with hs|hs
  · exact ⟨t,h₁,_,h₂,hs,by simpa [h.opposite]⟩
  · exact ⟨_,h₂,t,h₁,by simpa [h.opposite],hs⟩

theorem first (t : ℝ) (ht : t ∈ Ioo 0 (turnTime F a)) :
    spin F a (1,0) t ∉ Rotation.ray := by
  rintro ⟨hx,hy⟩
  have hs : Real.sin (freq F a*t) = 0 := by
    simpa [spin,jac,h.ynz,h.wpos.ne'] using hy
  have hl := mul_pos h.wpos ht.1
  have hu := mul_lt_mul_of_pos_left ht.2 h.wpos
  rw [h.wT] at hu
  have hm := (Real.sin_eq_zero_iff_of_lt_of_lt (x := freq F a*t-Real.pi)
    (by linarith) (by linarith)).mp (by simp [Real.sin_sub,hs])
  rw [spin,sub_eq_zero.mp hm] at hx
  norm_num at hx

theorem sectionFlow :
    Nonempty (Flow.SectionFlow (Flow.coefficients (zoom F a 0)) (spin F a (1,0))
      (turnTime F a) Rotation.ray) := by
  have hy : ((zoom F a 0).eval (1,0)).2 ≠ 0 := by simpa [zoom_zero,jac] using h.ynz
  exact Rotation.ray_section_flow h.Tpos zero_lt_one zero_lt_one (by simp [zoom_zero,jac])
    (start _) (h.stop _) (fun t _ => h.ode _ t) h.first hy hy

end ZeroTrace


end
end FourCycles.Confinement
