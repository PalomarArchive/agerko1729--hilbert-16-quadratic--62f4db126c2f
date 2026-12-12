module

public import FourCycles.ObliqueAngular

@[expose] public section

/-!
# The oblique angular wall, at the primary nullcline

The wall inequality is the rotation of the field derivative
in the old horizontal direction. In the original chart it
is precisely the ordinate. It transfers through both affine
changes and the positive chord joining the two crossings.
-/

noncomputable section
namespace FourCycles

open Set

namespace DoubleParams
variable (p : DoubleParams)

def rotation (r : ℝ) (z : Plane) :=
  (1-(2*p.q-1)*r)*z.1+(r^2+r-2*p.C)*z.2-(1+p.K)*r-p.e

theorem linear_coefficient (h : p.regular) :
    p.e = (1+p.K)*((p.q-(1+2*p.q))/(1+2*p.q)^2-p.C)-p.U-p.V := by
  have hp := h.2.2.2.2
  have hm := sub_pos.mpr h.1
  have hk := (zero_lt_one.trans h.1)
  rw [U,V,p.R_eq one_ne_zero,p.R_eq hk.ne']
  simp only [chart]
  have hp' : 1+p.q*2 ≠ 0 := by rwa [mul_comm]
  field_simp [hp,hp']; ring
end DoubleParams

namespace Jacobi.Frame
open Angular
variable {p : DoubleParams} {a : Angular} (f : Frame a p)
include f

theorem quadratic : p.C = a.C := by
  rw [f.C,a.energy,Angular.C,Angular.Q,Angular.r]
  have := a.hPos
  field_simp; ring

theorem span : 1+p.K = a.scale*(1+a.j/a.m) := by
  have hm := a.mPos
  have hj := a.jPos
  rcases a.sign with h|h
  · rw [(f.lower h).1,Angular.scale,ite_eq_left h]
    field_simp; ring
  rw [(f.upper h).1,Angular.scale,ite_eq_right (by linarith),one_mul]

theorem natural : p.e = a.scale*a.e := by
  have hm := a.mPos
  have hj := a.jPos
  have hr : p.U+p.V = a.scale*((a.B+a.V)/a.m) := by
    rcases a.sign with h|h
    · rw [(f.lower h).2.1,(f.lower h).2.2,Angular.scale,ite_eq_left h]
      field_simp; ring
    rw [(f.upper h).2.1,(f.upper h).2.2,Angular.scale,ite_eq_right (by linarith)]
    field_simp
  rw [p.linear_coefficient f.regular,sub_sub,hr,f.span,f.denominator,mul_pow,a.unit,one_mul,f.q,f.quadratic,Angular.e]
  ring

theorem primary : -p.chart.g/a.middle = -a.σ*a.scale/a.P := by
  change -(p.K/(1+2*p.q))/(a.scale*a.j/a.m) = _
  rw [f.denominator]
  have hm := a.mPos
  have hj := a.jPos
  have hp := a.pPos
  rcases a.sign with h|h
  · rw [(f.lower h).1,Angular.scale,ite_eq_left h,h]
    field_simp
  rw [(f.upper h).1,Angular.scale,ite_eq_right (by linarith),h]
  field_simp

theorem wall_eq :
    p.rotation (-a.σ*a.r) (-p.chart.g/a.middle,a.middle) = a.scale*a.wall := by
  rw [f.primary,DoubleParams.rotation,f.natural,f.span,f.q,f.quadratic]
  unfold Angular.middle Angular.wall Angular.C
  rcases a.sign with h|h <;> rw [h] <;> ring
end Jacobi.Frame

namespace Oblique
variable {p : Params} {r y : ℝ} (w : (raw p r).BothRoots)

theorem rotation_eq (z : Plane) :
    w.params.rotation (σ p r*p.q/mixed p r) (w.change.map (chart p r z)) =
      |c p r| * z.2/(mixed p r^2*w.r) := by
  have hb : mixed p r ≠ 0 := w.B_ne
  have hm := w.hr
  have h : 1+w.params.K = -offset p r/(mixed p r*w.r) := by
    have he : offset p r = -mixed p r*(w.r+w.s) := w.sum
    change 1+w.s/w.r = _
    rw [he]; field_simp
  rw [DoubleParams.rotation,h,←σ_c]
  change (1-(2*Q p r-1)*(σ p r*p.q/mixed p r))* (w.matrix.apply (chart p r z)+0).1+
    ((σ p r*p.q/mixed p r)^2+σ p r*p.q/mixed p r-2*(p.q*(p.q*Q p r-1)/mixed p r^2))*
      (w.matrix.apply (chart p r z)+0).2-(-offset p r/(mixed p r*w.r))*(σ p r*p.q/mixed p r)-
        (raw p r).e/(mixed p r^2*w.r) = _
  simp only [add_zero,Perko.Chart.BothRoots.matrix,Perko.Mat.apply,raw,shift,chart,lin]
  field_simp
  unfold offset mixed c Params.k
  unfold σ
  split <;> ring

theorem rotation_pos (hc : c p r ≠ 0) {z : Plane} (hy : 0 < z.2) :
    0 < w.params.rotation (σ p r*p.q/mixed p r) (w.change.map (chart p r z)) := by
  rw [rotation_eq]
  exact div_pos (mul_pos (abs_pos.mpr hc) hy) (mul_pos (sq_pos_of_ne_zero w.B_ne) w.hr)

end Oblique


namespace Response.Visits

variable {p : DoubleParams} {c : Perko.Chart} {L : Loop c.field}

theorem wall (v : Visits L) {ε r m : ℝ} (hm : m ∈ Ioo v.l v.h)
    (he : ε*c.g = p.chart.g)
    (h : ∀ t, 0 < p.rotation r (ε*(L.z t).1,(L.z t).2)) :
    0 < p.rotation r (-p.chart.g/m,m) := by
  have hp := v.low.trans hm.1
  let Z := -c.g/m
  have hZ : ε*Z = -p.chart.g/m := by rw [←he]; unfold Z; ring
  rw [←hZ]
  let A := (1-(2*p.q-1)*r)*ε
  let B := (r^2+r-2*p.C)*m-(1+p.K)*r-p.e
  have hh (x : ℝ) : p.rotation r (ε*x,m) = A*x+B := by unfold A B DoubleParams.rotation; ring
  rw [hh]
  have hf (x : ℝ) (hy : (L.z x).2 = m) : (c.field.eval (L.z x)).2 = ((L.z x).1-Z)*m := by
    simp only [Field.eval,Perko.Chart.field,Poly.eval,hy,Z]
    field_simp; ring
  rcases le_total 0 A with ha|ha
  · have hy := v.dy _ (Ioo_subset_Icc_self hm)
    have hi := v.dv _ hm
    rw [hf _ hy] at hi
    have hu : (L.z (v.d m)).1 ≤ Z := by nlinarith only [hi,hp]
    have hl := h (v.d m)
    rw [hy,hh] at hl
    linarith only [mul_le_mul_of_nonneg_left hu ha,hl]
  have hy := v.uy _ (Ioo_subset_Icc_self hm)
  have hi := v.uv _ hm
  rw [hf _ hy] at hi
  have hu : Z ≤ (L.z (v.u m)).1 := by nlinarith only [hi,hp]
  have hl := h (v.u m)
  rw [hy,hh] at hl
  linarith only [mul_le_mul_of_nonpos_left hu ha,hl]

end Response.Visits

namespace Oblique
variable {p : Params} {r y : ℝ}

theorem Upper.wall (u : Upper) (hb : 0 < u.b) {L : Loop u.p.field} (v : u.Pair hb L)
    (hy : ∀ t, 0 < (L.z t).2) : 0 < (u.angular hb).wall := by
  let a := u.angular hb
  have h : -a.σ*a.r = σ u.p u.r*u.p.q/mixed u.p u.r := by
    change -(-1)*(-((1+u.a)*u.p.q/u.B)/(u.a+1)) = _
    rw [u.mixed_eq]
    have hp : 0 < u.a+1 := by linarith [u.a_gt]
    field_simp [σ_ne,u.B_pos.ne']; ring
  apply (mul_pos_iff_of_pos_left a.scale_pos).mp
  rw [←(u.frame hb).wall_eq,u.middle hb,h]
  apply v.rows.wall (ε := 1) v.middle (one_mul _)
  intro t
  let z := L.z ((u.change hb).scale*t)
  rw [one_mul,Prod.mk.eta]
  change 0 < (u.params hb).rotation _ ((u.change hb).map z)
  rw [u.change_apply]
  exact rotation_pos (u.roots hb) u.hc (hy _)

theorem Lower.wall (u : Lower) (hb : 0 < u.b) {L : Loop u.p.field} (v : u.Pair hb L)
    (hy : ∀ t, 0 < (L.z t).2) : 0 < (u.angular hb).wall := by
  let a := u.angular hb
  have h : -a.σ*a.r = σ u.p u.r*u.p.q/mixed u.p u.r := by
    change -1*(-((u.a-1)*u.p.q/u.B)/(u.a-1)) = _
    rw [u.mixed_eq,u.sigma_eq,one_mul]
    have hp : 0 < u.a-1 := by linarith [u.a_gt]
    field_simp
  apply (mul_pos_iff_of_pos_left a.scale_pos).mp
  rw [←(u.frame hb).wall_eq,u.middle hb,h]
  apply v.rows.wall (ε := -1) v.middle (by simp [Perko.Chart.back])
  intro t
  let z := L.z ((u.oriented hb).scale*t)
  let w := (u.change hb).map z
  change 0 < (u.params hb).rotation _ (-1*((u.params hb).chart.backChange.map w).1,
    ((u.params hb).chart.backChange.map w).2)
  rw [Perko.Chart.back_apply]
  simp only [neg_one_mul,neg_neg,Prod.mk.eta]
  unfold w
  rw [u.change_apply]
  exact rotation_pos (u.roots hb) u.hc.ne' (hy _)
end Oblique
end FourCycles
