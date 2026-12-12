module

public import FourCycles.ShotIdentity
public import FourCycles.ShotChart

@[expose] public section

/-! # The signed direction of a monotone shot -/
namespace FourCycles.Slide
open Set
noncomputable section

def oriented (F : Field) (k : ℝ) := if k=1 then F else F.reverse
theorem pm {k : ℝ} (hk : k^2=1) : k=1 ∨ k= -1 := by
  have h : (k-1)*(k+1)=0 := by nlinarith only [hk]
  rcases mul_eq_zero.mp h with h | h
  · left; linarith
  right; linarith

variable {k : ℝ} {F : Field} {u : Plane} {a m : ℝ} {c : Perko.Chart}

@[simp] theorem forward_field : oriented F 1=F := by simp [oriented]
@[simp] theorem reverse_field : oriented F (-1)=F.reverse := by norm_num [oriented]

theorem orient_eval (h : k^2=1) (u : Plane) :
    (oriented F k).eval u=k • F.eval u := by
  rcases pm h with rfl | rfl <;> simp

theorem orient_acc (h : k^2=1) (u : Plane) :
    acc (oriented F k) u = acc F u := by
  rcases pm h with rfl | rfl
  · rw [forward_field]
  rw [reverse_field]
  dsimp only [acc,Field.reverse,Poly.negative,Poly.dx,Poly.dy,Poly.eval]
  ring

theorem turn_acc (h : 0 < a) : acc c.field (turn c a)=c.R a*a := by
  have hv := turn_rest c h
  change c.field.Y.eval (turn c a)=0 at hv
  unfold acc
  rw [hv,mul_zero,add_zero]
  have he : c.field.Y.dx (turn c a) = a := by simp [Perko.Chart.field,Poly.dx,turn]
  rw [he,mul_comm]; rfl

theorem oriented_shot (h : k^2=1) {σ : ℝ} (hr : σ*a < σ*m)
    (hh : ∀ y ∈ uIcc a m, 0 < y ∧ 0 < σ*c.R y) :
    Nonempty (Shot (oriented c.field k) (turn c a) m) := by
  rcases pm h with rfl | rfl
  · rw [forward_field]; exact shot_exists hr hh
  rw [reverse_field]; exact reverse_exists hr hh

abbrev sideShot (s : Response.Side c) (k h : ℝ) :=
  Shot (oriented c.field k) (turn c (s.y h)) s.m

namespace sideShot
variable {s : Response.Side c} {h : ℝ} (q : sideShot s k h)

theorem direction (hh : 0 < h) : -s.e*s.y h < -s.e*s.m := by
  rw [Response.Side.y,show -s.e*(s.m+s.e*h) = -s.e*s.m-h by linear_combination -h*s.unit]
  exact sub_lt_self _ hh

theorem row (hh : 0 < h) {t : ℝ} (ht : t ∈ Icc 0 q.d) :
    (q.z t).2 ∈ uIcc (s.y h) s.m := by
  have hv := direction (s := s) hh
  have hi := (Shot.travel q hv).monotoneOn
  have h₁ := hi ⟨le_rfl,q.pos.le⟩ ht ht.1
  have h₂ := hi ht ⟨q.pos.le,le_rfl⟩ ht.2
  simp only [Function.comp_apply,Y,q.start,q.endrow,turn] at h₁ h₂
  exact between hv ⟨h₁,h₂⟩

theorem sign (hh : 0 < h) (hk : k^2=1) (hs : s.k=1) {t : ℝ} (ht : t ∈ Ioc 0 q.d)
    (hy : 0 < (q.z t).2) : 0 < -s.e*k*s.v (q.z t) := by
  have hv := q.forward t ht
  rw [orient_eval hk] at hv
  change 0 < (s.m-s.y h)*(k*(c.field.eval (q.z t)).2) at hv
  change 0 < (s.m-(s.m+s.e*h))*(k*(c.field.eval (q.z t)).2) at hv
  have hw : 0 < -s.e*k*(c.field.eval (q.z t)).2 :=
    pos_of_mul_pos_left (by linarith only [hv] : 0 < (-s.e*k*(c.field.eval (q.z t)).2)*h) hh.le
  have hv' : s.v (q.z t) = mult c (q.z t).2*(c.field.eval (q.z t)).2 := by
    rw [rhs]
    unfold Response.Side.v mult Response.Side.weight
    rw [hs]
    simp only [side,Response.upperSide,one_mul]
    field_simp
  rw [hv']
  linarith only [mul_pos (mult_pos c hy) hw]

end sideShot
end
end FourCycles.Slide
