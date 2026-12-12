module

public import FourCycles.FocusFrame
public import FourCycles.FocusSigns

@[expose] public section

/-! # Weak-focus rows, Lemma 5.9

The identity between the first Lyapunov obstruction and θ/β−f(p)
determines the cubic sign. On its zero locus a further polynomial
is strictly negative. This gives the fifth and seventh order signs.
-/

namespace FourCycles.Focus
open Confinement
noncomputable section
namespace Weak
variable {p : Params} (h : Weak p)
include h

theorem oneA : 0 < 1+p.A := by linarith [h.pos]

theorem wsq_of_coeff :
    w p ^ 2 = -p.t^2+p.A*(p.t-2*p.C*p.A-(p.C+(1+p.q)*p.t^2)*(1-p.A)+p.β) := by
  rw [h.wsq,xr,p.interpolate_e h.pos h.den.ne',h.zero]
  ring

theorem d4_algebra :
    8*(w p)^3 * d4 (modes p) = p.A*(1+p.A)^2*p.k*(p.θ - p.β*p.f p.p) := by
  calc
    _ = (((2*p.q-1)*p.t+p.A)+2*p.t) * ((p.q-1)*p.t^2+p.A*p.t+p.C*p.A^2) +
        (((2*p.q-1)*p.t+p.A)*p.q-p.t) * w p ^ 2 := by
      rw [mul_comm 8, mul_assoc, d4_eq]
      simp only [modes]
      field_simp [h.wp.ne']
      ring
    _ = _ := by
      rw [h.wsq_of_coeff]
      unfold Params.t Params.θ Params.f Params.p
      field_simp [h.den.ne',h.oneA.ne',h.kp.ne']
      unfold Params.k
      ring

theorem row1 : ∃ s > (0:ℝ), d4 (modes p) = s*(p.θ/p.β - p.f p.p) := by
  refine ⟨p.A*(1+p.A)^2*p.k*p.β/(8*w p^3),?_,?_⟩
  · exact div_pos (mul_pos (mul_pos (mul_pos h.pos (sq_pos_of_pos h.oneA)) h.kp) h.beta)
      (mul_pos (by norm_num) (pow_pos h.wp _))
  · field_simp [h.wp.ne',h.beta.ne']
    linarith only [h.d4_algebra]

theorem d4_iff : d4 (modes p) = 0 ↔ p.θ / p.β = p.f p.p := by
  obtain ⟨s,hs,he⟩ := h.row1
  rw [he,mul_eq_zero,or_iff_right hs.ne',sub_eq_zero]

theorem P_algebra (h4 : d4 (modes p) = 0) :
    w p ^ 2 * P (modes p) = -(1+2*p.q)^2 * p.A^2 * p.β / (1+p.A) := by
  have hC : p.C = p.f p.p * p.β - p.q*(1+p.q)/(p.k*(1+2*p.q)^2) := by
    have hh := (div_eq_iff h.beta.ne').mp (h.d4_iff.mp h4)
    unfold Params.θ at hh
    linarith only [hh]
  calc
    _ = ((2*p.q-1)*p.t+p.A)^2*(p.q+1)+2*((2*p.q-1)*p.t+p.A)*p.t - 4*p.t^2*p.q +
        (4*p.q^3-3*p.q-1)*w p ^ 2 := by
      simp only [P,modes]
      field_simp [h.wp.ne']
      ring
    _ = _ := by
      rw [h.wsq_of_coeff,hC]
      unfold Params.t Params.f Params.p
      field_simp [h.den.ne',h.oneA.ne',h.kp.ne']
      unfold Params.k
      ring

theorem P_neg (h4 : d4 (modes p) = 0) : P (modes p) < 0 := by
  have hh : w p ^ 2 * P (modes p) < 0 := by
    rw [h.P_algebra h4]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos h.den)) (sq_pos_of_pos h.pos)) h.beta)
      h.oneA
  exact neg_of_mul_neg_right hh (sq_nonneg _)

theorem epos : 0 < (modes p).e := div_pos h.tp h.wp

theorem bpos : 0 < (modes p).b+2*(modes p).e := by
  have he : (modes p).b+2*(modes p).e = (1+p.A)/w p := by
    simp only [modes]
    field_simp [h.wp.ne']
    linarith only [h.tlin]
  rw [he]
  exact div_pos h.oneA h.wp

theorem bsub : (modes p).b-3*(modes p).e =
    5*(1+p.A)*(modes p).e*(p.p-p.pStar) := by
  simp only [modes,Params.p,Params.pStar,Params.k,Params.t]
  field_simp [h.oneA.ne',h.den.ne',h.wp.ne']
  ring

theorem row2 (h4 : d4 (modes p) = 0) :
    ∃ s > (0:ℝ), d6 (modes p) = s*(p.pStar - p.p) := by
  let a := modes p
  have he : 0 < a.e := h.epos
  have hh : 0 < a.b+2*a.e := h.bpos
  have hP : 0 < -P a := neg_pos.mpr (h.P_neg h4)
  have hA := h.oneA
  refine ⟨a.e^2*5*(1+p.A)*(-P a)/(48*(a.b+2*a.e)),by positivity,?_⟩
  rw [div_mul_eq_mul_div,eq_div_iff (by positivity)]
  have h₆ := d6_eq (modes p) h4
  rw [h.bsub] at h₆
  unfold a
  linarith only [h₆]

theorem d6_iff (h4 : d4 (modes p) = 0) : d6 (modes p) = 0 ↔ p.p = p.pStar := by
  obtain ⟨s,hs,he⟩ := h.row2 h4
  rw [he,mul_eq_zero,or_iff_right hs.ne',sub_eq_zero,eq_comm]

theorem row3 (h4 : d4 (modes p) = 0) (h6 : d6 (modes p) = 0) :
    ∃ s > (0:ℝ), d8 (modes p) = s*(3*p.k - 2) := by
  let a := modes p
  have he : 0 < a.e := h.epos
  have hq : 0 < 2 - a.q := by change 0 < 2 - p.q; linarith [h.hi]
  have hP : 0 < -P a := neg_pos.mpr (h.P_neg h4)
  have hb : a.b = 3*a.e := sub_eq_zero.mp (by rw [h.bsub,(h.d6_iff h4).mp h6]; ring)
  have hc : a.c = (1-3*a.q)/5 := by
    have hi := d4_eq a
    rw [h4,hb] at hi
    have hz : a.e * (5*a.c+3*a.q-1) = 0 := by linarith only [hi]
    linarith only [(mul_eq_zero.mp hz).resolve_left he.ne']
  refine ⟨a.e*(2-a.q)*(-P a)/1600,by positivity,?_⟩
  change d8 a = _ * (3*(1-a.q)-2)
  linarith only [d8_eq a hb hc]

end Weak


end
end FourCycles.Focus
