module

public import FourCycles.ZoomChart

@[expose] public section

/-!
# Transverse shots in saddle coordinates

At the stationary parameter the linear saddle realizes both
legs. Away from it each leg maps back to a physical shot.
The squares of the two terminal velocities acquire the same
factor, independent of the turning ordinate.
-/
namespace FourCycles.Slide.SaddleEnd
open Set
noncomputable section

variable {c : Perko.Chart} {J r A B k l x m : ℝ}

abbrev Data (c : Perko.Chart) (J r k x : ℝ) :=
  Shot (oriented (zoom c J r) k) (initial c J r (1-x)) 1

def flux (c : Perko.Chart) (J r k x : ℝ) :=
  let z := (terminal (oriented (zoom c J r) k) (initial c J r (1-x)) 1).2
  ((zoom c J r).eval z).2^2/2

theorem flux_eq (p : Data c J r k x) : flux c J r k x=((zoom c J r).eval (p.z p.d)).2^2/2 := by
  unfold flux
  rw [p.terminal]

def from_linear (hJ : 0 < J) (ha : A= -c.damping J) (hb : B=J*deriv c.R J)
    (hk : k^2=1) (hl : l= -k) (p : sideShot (LinearSaddle.side A B) l x) : Data c J 0 k x where
  z := image c J ∘ p.z
  d := p.d
  pos := p.pos
  ode t ht := image_ode hJ ha hb hk hl (p.ode t ht)
  start := by
    rw [Function.comp_apply,p.start,LinearSaddle.row]
    simp [image,initial,turn,LinearSaddle.chart]
  endrow := p.endrow
  forward t ht := by
    have hl' : l^2=1 := by rw [hl,neg_sq,hk]
    have h := p.forward t ht
    rw [orient_eval hl',LinearSaddle.eval] at h
    change 0 < (1-(LinearSaddle.side A B).y x)*(l*((p.z t).1*(p.z t).2)) at h
    rw [orient_eval hk]
    change 0 < (1-(1-x))*(k*((zoom c J 0).eval (image c J (p.z t))).2)
    rw [image_velocity hJ]
    simpa only [LinearSaddle.row,hl,neg_mul,mul_neg] using h

theorem linear_flux (hJ : 0 < J) (ha : A= -c.damping J) (hb : B=J*deriv c.R J)
    (hk : k^2=1) (hl : l= -k) (p : sideShot (LinearSaddle.side A B) l x) :
    flux c J 0 k x=energy (LinearSaddle.side A B) l x := by
  rw [flux_eq (from_linear hJ ha hb hk hl p),energy,sideShot.velocity_eq p]
  change ((zoom c J 0).eval (image c J (p.z p.d))).2^2/2=_
  have he : (p.z p.d).2=1 := p.endrow
  rw [image_velocity hJ,Response.Side.v,he,LinearSaddle.weight A B zero_lt_one]
  change _=(1*((p.z p.d).1+0/1))^2/2
  ring

abbrev original (c : Perko.Chart) (m : ℝ) := Response.upperSide c m

theorem lift_y : J+(m-J)*(1-x)=(original c m).y ((J-m)*x) := by
  change _=m+1*((J-m)*x)
  ring

def to_original (hJ : 0 < J) (hz : c.R J=0) (hk : k^2=1) (hm : m ≠ J)
    (hy : J+(m-J)*(1-x) ≠ 0) (p : Data c J (m-J) k x) :
    sideShot (original c m) k ((J-m)*x) where
  z := lift c J (m-J) ∘ p.z
  d := p.d
  pos := p.pos
  ode t ht := lift_ode hJ hz hk (p.ode t ht)
  start := by rw [Function.comp_apply,p.start,physical_turn hJ hy,lift_y (c := c)]
  endrow := by change J+(m-J)*(p.z p.d).2=m; rw [p.endrow]; ring
  forward t ht := by
    have h := p.forward t ht
    rw [orient_eval hk] at h
    change 0 < (1-(1-x))*(k*((zoom c J (m-J)).eval (p.z t)).2) at h
    rw [orient_eval hk,Function.comp_apply,physical hJ hz]
    change 0 < (m-(original c m).y ((J-m)*x))*(k*((m-J)*((zoom c J (m-J)).eval (p.z t)).2))
    rw [←lift_y]
    have hi := mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hm)) h
    linarith only [hi]

def factor (c : Perko.Chart) (J m : ℝ) := (m-J)*(original c m).weight m/m

theorem factor_ne (hm : 0 < m) (he : m ≠ J) : factor c J m ≠ 0 :=
  div_ne_zero (mul_ne_zero (sub_ne_zero.mpr he) ((original c m).weight_ne m)) hm.ne'

theorem physical_flux (hJ : 0 < J) (hz : c.R J=0) (hk : k^2=1) (hm : 0 < m) (he : m ≠ J)
    (hy : J+(m-J)*(1-x) ≠ 0) (p : Data c J (m-J) k x) :
    energy (original c m) k ((J-m)*x)=(factor c J m)^2*flux c J (m-J) k x := by
  let q := to_original hJ hz hk he hy p
  have hu := congrArg Prod.snd (physical (r := m-J) hJ hz (p.z p.d))
  change (c.field.eval (q.z q.d)).2=(m-J)*((zoom c J (m-J)).eval (p.z p.d)).2 at hu
  have hv : (q.z q.d).2=m := q.endrow
  rw [rhs,hv] at hu
  have hf : velocity (original c m) k ((J-m)*x)=
      factor c J m*((zoom c J (m-J)).eval (p.z p.d)).2 := by
    rw [sideShot.velocity_eq q,Response.Side.v,hv]
    unfold factor
    field_simp
    linear_combination (original c m).weight m*hu
  rw [energy,hf,flux_eq p]
  ring

end
end FourCycles.Slide.SaddleEnd
