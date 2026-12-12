module

public import FourCycles.JacobiLowerFit

@[expose] public section

/-!
# Lower discriminant on the ascending branch up to the reference

We apply the homogeneous six-sign certificate to the analytic
slope. At the reference value the modification inequality takes over.
-/

noncomputable section
namespace FourCycles.Jacobi
open Set

namespace Inner.Chart
variable {t : Chart ℝ} {a : Angular} {z : ℝ}

structure Model (t : Chart ℝ) (c : Angular) (Z : ℝ) : Prop extends
    t.Fit Z (c.tq Z) (c.τ Z) (c.poleWeight Z) where
  side : c.σ=1
  pt : c.Point Z

namespace Model
variable (w : t.Model a z)
include w

theorem ne : t.n=z+a.σ := by rw [n,w.pos,w.side,add_comm]
theorem je : t.J=t.D*a.j := by
  rw [w.J,Angular.tq,Angular.distance]
  have hp := w.pt.hp
  field_simp
  ring

theorem de : t.d=t.D*a.depth z := by
  linarith only [w.delta,congrArg (fun y => t.D*y) w.pt.depth_eq]

theorem re : t.R=t.D*a.R (a.distance z) := by
  apply mul_right_cancel₀ (add_pos zero_lt_one w.pt.weight).ne'
  rw [w.R,mul_assoc t.D (a.R _),w.pt.weight_eq,Angular.tq]
  have hp := w.pt.hp
  field_simp

theorem he : t.h=t.D*a.H := by
  rw [h,w.ne,w.je,w.de,w.re,a.formula z]
  ring

theorem pe : t.p=t.D*a.P := by rw [p,w.he,a.h,w.side]; ring
theorem ee : t.e=t.D*(a.H-2*a.j) := by rw [e,w.he,w.je]; ring
theorem Ue : t.U=t.a*a.j/z := by
  have hp := w.pt.hp
  rw [U,w.ratio,Angular.tq,Angular.distance]
  field_simp
  ring

theorem Oe : t.O=t.C*a.H₀ z := by
  have hn := w.pt.hN
  rw [O,C,w.he,w.ne,Angular.H₀,Angular.D,w.side] at *
  field_simp

theorem Ce : t.D*t.n*t.a=t.C/a.tq z := by
  have hq := w.pt.q.1
  rw [C,w.ratio]
  field_simp

theorem Ge : t.G=t.C*a.G₀ z := by
  have hu : t.W=3*(1+a.poleWeight z)/a.τ z := (eq_div_iff w.pt.t.1.ne').mpr w.W
  rw [G,Angular.G₀,w.weight,hu,C,w.ratio]
  have hq := w.pt.q.1
  field_simp

theorem He : t.H=t.C*a.H₁ z := by rw [H,w.Oe,w.Ce,w.pt.rate_eq]; ring

theorem Hpe : t.Hp=t.C^2*a.H₂ z := by
  have hn := w.pt.hN
  have hq := w.pt.q.1
  rw [Hp,w.Oe,w.Ce,w.pt.rate₁_eq,C,w.ne,w.pos]
  field_simp

theorem Le : t.ell=t.C*a.L₀ z := by rw [ell,w.L,C,Angular.L₀]; ring

theorem go : t.g ≤ t.C*a.f z := by
  rw [g,w.Ge,w.He,w.pt.profile,mul_add]
  exact add_le_add_left (mul_le_mul_of_nonneg_left w.pt.G₂_ge w.toBounds.C.le) _

theorem curvature (hc : 0 < a.c' z) :
    t.F (t.C*a.f z) ≤ 3*t.B*(t.C*a.f z)^2*(a.SlopeShape z+1-t.α) := by
  have hb := w.toBounds.B
  have he := w.pt.shape hc
  have hu : t.B*t.α=t.A := mul_div_cancel₀ _ hb.ne'
  have hp := mul_le_mul_of_nonneg_left w.pt.G₃_le (mul_nonneg hb.le (sq_nonneg t.C))
  have hv := congrArg (fun x => 3*t.B*t.C^2*x) he
  rw [F,w.He,w.Hpe,w.Le,←hu,w.pt.profile]
  rw [w.pt.profile] at hv
  linarith only [hp,hv]

def Kref (a : Angular) (z : ℝ) := (z+a.σ)*z^2/a.H*((z+a.σ)/a.tq z+a.depth z)
def Yref (a : Angular) (z : ℝ) := -a.Y₀ (a.wZ z)-(z+a.σ)*z^2/a.H*a.B₀*a.R (a.distance z)

theorem Kpositive : 0 < Kref a z :=
  mul_pos (div_pos (mul_pos w.pt.hN (sq_pos_of_pos w.pt.hp)) a.hPos)
    (add_pos (div_pos w.pt.hN w.pt.q.1) w.pt.depth)

theorem Ke : t.K=(5*t.B*t.C*t.b*t.h*t.D/z^2)*(t.α*t.g/t.C*Kref a z/5-z^2*a.depth z) := by
  have h := w.toBounds
  have hb := h.B
  have hc := h.C
  have hz := w.pt.hp
  have hq := w.pt.q.1
  have hh := a.hPos
  rw [K,Kref,α,w.ratio,w.he,w.ne,w.de]
  field_simp

theorem increase : z^2*a.depth z < t.α*a.f z*Kref a z/5 := by
  have h := w.toBounds
  have he := h.K
  rw [w.Ke] at he
  have hv := h.B
  have hc := h.C
  have hb := h.b
  have ht := h.H
  have hd := h.D
  have hz := w.pt.hp
  have hk := sub_pos.mp (pos_of_mul_pos_right he (by positivity))
  have hu : t.α*t.g/t.C ≤ t.α*a.f z :=
    (div_le_iff₀ hc).mpr (by linarith only [mul_le_mul_of_nonneg_left w.go h.α.1.le])
  exact hk.trans_le (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu w.Kpositive.le) (by norm_num))

theorem Ye : t.Y=(a.P^2*t.h*t.D*t.U^2)*Yref a z := by
  have hz := w.pt.hp
  have hh := a.hPos
  have hj := a.jPos
  have hp := a.pPos
  rw [Y,w.he,w.je,w.ee,w.re,w.Ue,w.ratio,w.ne,Yref,Angular.Y₀,a.N_wZ,Angular.wZ,
    Angular.B₀,Angular.tq,Angular.distance]
  field_simp
  rw [a.h,a.mEq,w.side]
  ring

theorem base_score :
    t.N+t.M*(t.C*a.f z-t.g) =
    t.scale*(gamma a.P-6/25-a.B₀*z^2*a.depth z+t.α*a.f z*Yref a z/5) := by
  have hb := w.toBounds.B
  have hp := a.pPos
  have hj := a.jPos
  have hz := w.pt.hp
  rw [N,M,w.Ye,scale,w.ee,w.pe,w.de,w.he,w.Ue,α,gamma,Angular.B₀]
  field_simp
  rw [a.h,w.side]
  ring

theorem cost (hf : 0 < a.f z) :
    t.N+t.M*(t.C*a.f z-t.g) < t.scale*(a.lam z-6/25+t.α*a.f z*a.force z/5) := by
  have ha := w.toBounds.α.1
  have hY : Yref a z+a.β*Kref a z < a.force z := w.pt.ref_force
  have h₁ := mul_lt_mul_of_pos_left hY (mul_pos ha hf)
  have h₂ := mul_lt_mul_of_pos_left w.increase w.pt.reg.beta_pos
  rw [w.base_score,mul_lt_mul_iff_of_pos_left w.toBounds.scale,Angular.lam]
  unfold Angular.β at h₁ h₂
  linarith only [h₁,h₂]

theorem discriminant (hc : 0 < a.c' z) : a.Discriminant z := by
  have hp : 0 < a.f z := div_pos (mul_pos w.pt.hp hc) w.pt.rise
  exact ⟨t.α,w.toBounds.α.2,w.toBounds.complete (mul_pos w.toBounds.C hp) w.go (w.cost hp) (w.curvature hc)⟩

end Model
end Inner.Chart
theorem Bottom.lower_test {a : Angular} {p : DoubleParams} (b : Bottom a p) (hs : a.σ=1)
    {z : ℝ} (hz : b.z < z) (hh : a.lam z < gamma a.P) : a.Discriminant z := by
  let r : a.Point z := ⟨b.reg,b.high.trans hz,(b.above hz).2.2,hh⟩
  obtain ⟨t,ht⟩ := Inner.fit r.hp r.q r.t r.weight r.clip
  exact (show t.Model a z from ⟨ht,hs,r⟩).discriminant (b.c'pos hz)

namespace Stage
variable {a : Angular} {p : DoubleParams} {B E d : ℝ} {Mi Me ti te : ℝ → ℝ}
  (u : Stage p a (-1) B Mi ti E (te E) d) (e : Stage p a 1 a.cap Me te E (te E) d)

theorem lower_flight (g : a.Regular) (hm : Mi E = Me E) (ho : Motion.Changes u.v.v e.v.v)
    (he : e.Restoring) (ht : 1/4 < u.v.v.slope u.v.v.h) (hs : a.σ=1) :
    Nonempty (FlightComparison (iteratedDeriv 3 (Me-Mi) E)) := by
  apply u.valley_certificate e g hm ho he ht (fun h => by linarith only [hs,h])
  intro b hb
  have hv : gamma a.P ≤ 1/4 := sub_le_self _ (by positivity)
  rw [←u.leg.turn_slope,u.turn] at ht
  apply b.tests g hb (e.turn_below g) (hv.trans_lt ht) (fun _ => -1)
    continuousOn_const (fun _ _ _ _ _ => le_rfl)
  · intro z hz hh
    norm_num at hh
  · exact fun _ h hh _ => (b.bottom g).lower_test hs h hh
  · intro z hz hh hl
    norm_num at hl

theorem lower_sign (g : a.Regular) (hm : Mi E = Me E) (ho : Motion.Changes u.v.v e.v.v)
    (he : e.Restoring) (ht : 1/4 < u.v.v.slope u.v.v.h) (hs : a.σ=1) :
    iteratedDeriv 3 (Me-Mi) E < 0 := by
  obtain ⟨t⟩ := u.lower_flight e g hm ho he ht hs
  exact t.sign

end Stage

end FourCycles.Jacobi
