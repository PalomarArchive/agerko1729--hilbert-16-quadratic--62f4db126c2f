module

public import FourCycles.FocusModes
public import FourCycles.LocalCycles

@[expose] public section

/-! # Oscillator coordinates at the upper zero-trace mark -/

namespace FourCycles.Focus
open Confinement
noncomputable section

def mark (p : Params) : Plane := (-p.t,p.A)
def w (p : Params) := freq p.field (mark p)
def modes (p : Params) : Modes :=
  ⟨p.q, ((2*p.q-1)*p.t+p.A)/w p, ((p.q-1)*p.t^2+p.A*p.t+p.C*p.A^2)/(w p)^2,
    p.t/w p⟩

def toFrame (p : Params) (z : Plane) : Plane := (z.1-(p.t/p.A)*z.2,(w p/p.A)*z.2)

structure Weak (p : Params) : Prop where
  lo : -(1/2) < p.q
  hi : p.q < 1
  pos : 0 < p.A
  zero : p.α = 0
  beta : 0 < p.β
  det : 0 < p.field.det (mark p)

namespace Weak
variable {p : Params} (h : Weak p)
include h

theorem den : 0 < 1 + 2*p.q := by linarith [h.lo]
theorem tp : 0 < p.t := inv_pos.mpr h.den
theorem kp : 0 < p.k := sub_pos.mpr h.hi
theorem tlin : 1 - 2*p.q*p.t = p.t := by linarith only [p.t_mul h.den.ne']
theorem xl : p.field.X.dx (mark p) = p.t := by
  simp only [Params.field,Poly.dx,mark]
  linarith only [h.tlin]

omit h in
@[simp] theorem yl : p.field.Y.dx (mark p) = p.A := by simp [Params.field,Poly.dx,mark]
omit h in
@[simp] theorem yr : p.field.Y.dy (mark p) = -p.t := by simp [Params.field,Poly.dy,mark]
omit h in
theorem xr : p.field.X.dy (mark p) = -p.t+2*p.C*p.A+p.e := by simp [Params.field,Poly.dy,mark]

theorem eval : p.field.eval (mark p) = 0 := by
  have he : p.xNull p.A = -p.t := by
    rw [Params.xNull_eq]
    field_simp [h.pos.ne']
  have hR : p.R p.A = 0 := by
    have hh := h.zero
    unfold Params.α at hh
    exact neg_eq_zero.mp ((div_eq_zero_iff.mp hh).resolve_right (by linarith [h.pos]))
  rw [mark,← he,p.field_nullcline h.pos.ne',hR]
  rfl

theorem zt : ZeroTrace p.field (mark p) := ⟨by simp [Field.trace,h.xl],h.det⟩
theorem wp : 0 < w p := h.zt.wpos
theorem wsq : w p ^ 2 = -p.t^2-p.A*p.field.X.dy (mark p) := by
  unfold w
  rw [h.zt.wsq,Field.det,h.xl,yl,yr]
  ring

theorem velocity (z : Plane) (r : ℝ) :
    toFrame p ((zoom p.field (mark p) r).eval z) =
      w p • (rot (toFrame p z) + (r/w p) • quad (modes p) (toFrame p z)) := by
  have he : p.field.X.dy (mark p) = -(w p^2+p.t^2)/p.A :=
    (eq_div_iff h.pos.ne').mpr (by linarith only [h.wsq])
  simp only [zoom,Field.eval,Poly.eval,dilatePoly,h.xl,yl,yr,he]
  ext <;> simp [toFrame,rot,quad,modes,Params.field] <;> field_simp [h.wp.ne',h.pos.ne'] <;> ring

theorem circle (t : ℝ) : sq (toFrame p (spin p.field (mark p) (1,0) t)) = 1 := by
  have he : toFrame p (spin p.field (mark p) (1,0) t) =
      (Real.cos (w p*t),Real.sin (w p*t)) := by
    ext <;> simp [spin,Retention.jac,h.xl,toFrame,show freq p.field (mark p) = w p from rfl]
      <;> field_simp [h.pos.ne',h.wp.ne']
    ring
  rw [he]
  exact Real.cos_sq_add_sin_sq _

def certificate {n : ℕ} {c : Coeff} {d : ℝ}
    (J : Jet (modes p) n c d) (hd : d ≠ 0) : LyapOrder p.field (mark p) (n-2) where
  E r z := J.E (r/w p) (toFrame p z)
  K u := J.K (u.1/w p,u.2)
  C u := w p / w p^(n-2) * (d*sq (toFrame p u.2)^(n/2) +
    (u.1/w p)*dir n c (toFrame p u.2) (quad (modes p) (toFrame p u.2)))
  c := w p / w p^(n-2) * d
  nz := mul_ne_zero (div_ne_zero h.wp.ne' (pow_ne_zero _ h.wp.ne')) hd
  pos := by simp [J.k0]
  contC := by unfold dir sq quad toFrame; fun_prop
  contK := J.contK.comp ((continuous_fst.div_const _).prodMk continuous_snd)
  ends r x := by simpa [toFrame] using J.ends (r/w p) x
  ref t := by simp [h.circle]
  rate r t z hz := by
    have hx : HasDerivAt (fun s => (z s).1) ((zoom p.field (mark p) r).eval (z t)).1 t := hz.fst
    have hy : HasDerivAt (fun s => (z s).2) ((zoom p.field (mark p) r).eval (z t)).2 t := hz.snd
    have hr : HasDerivAt (fun s => toFrame p (z s))
        (toFrame p ((zoom p.field (mark p) r).eval (z t))) t :=
      (hx.fun_sub (hy.const_mul (p.t/p.A))).prodMk (hy.const_mul (w p/p.A))
    rw [h.velocity] at hr
    convert! J.rate (w p) (r/w p) hr using 1
    rw [div_pow]
    ring

end Weak


end
end FourCycles.Focus
