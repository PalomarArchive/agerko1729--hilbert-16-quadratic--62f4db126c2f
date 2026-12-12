module

public import FourCycles.StableRange

@[expose] public section

/-! # Cleared comparison of the left force and its two derivatives -/

namespace FourCycles.One.Stable.Cert.Minor
open FourCycles.Packing Poly Set
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

def form (m a D L R X Y : Poly 5) :=
  let q := X-a*Y
  let w := Y+X
  let r := q*w
  let N := R*(X-m*Y)*Y*q^2+L*(X+m*a*Y)*Y*w^2-m*D*r^2
  let U := D*r+R*Y*q+L*Y*w
  let K := R*(X-Y-2*m*Y)*q^3+L*(a*Y+X+2*m*a*Y)*w^3
  let J := 2*r-X*(q+w)
  3*N^2-(m+1)*U*(X*Y*K-J*N)

def check : Poly 5 :=
  let m := 2+var 0
  let c := var 1
  let B := var 2
  let P := var 3
  let v := var 4
  let a := m*(1+c)^2
  let D := (1+a)*(a-m)
  let L := P*c*a*(a-m)
  let R := m*(1+a)^3+(a-m)*(P+B)*(1+a)+P*c*(a-m)
  form m a D L R (2*v) (1+v)-c*v

theorem checked : Test 92 check := by decide +kernel

noncomputable section

def value (m a D L R X Y : ℝ) :=
  let q := X-a*Y
  let w := Y+X
  let r := q*w
  let N := R*(X-m*Y)*Y*q^2+L*(X+m*a*Y)*Y*w^2-m*D*r^2
  let U := D*r+R*Y*q+L*Y*w
  let K := R*(X-Y-2*m*Y)*q^3+L*(a*Y+X+2*m*a*Y)*w^3
  let J := 2*r-X*(q+w)
  3*N^2-(m+1)*U*(X*Y*K-J*N)

def den (a m : ℝ) := (1+a)*(a-m)
def left (a m P c : ℝ) := P*c*a*(a-m)
def right (a m B P c : ℝ) := m*(1+a)^3+(a-m)*(P+B)*(1+a)+P*c*(a-m)
variable {m a c B P t : ℝ}

private theorem scaled (m a D L R t Z : ℝ) :
    value m a D L R (t*Z) Z = Z^8*value m a D L R t 1 := by
  unfold value
  ring

theorem positive (hm : 2 ≤ m) (hc : 0 < c) (hB : 0 ≤ B) (hP : 0 ≤ P)
    (ha : a = m*(1+c)^2) (ht : t ∈ Ioo 0 2) :
    0 < value m a (den a m) (left a m P c) (right a m B P c) t 1 := by
  let v := t/(2-t)
  have hv := sub_pos.mpr ht.2
  have hv' : 0 < v := div_pos ht.1 hv
  have he : 2*v = t*(1+v) := by unfold v;field_simp;ring
  have hh := sound checked (x := ![m-2,c,B,P,v])
    (by intro i;fin_cases i <;> simp [hm,hc.le,hB,hP,hv'.le])
  unfold check at hh
  rw [eval_sub,sub_nonneg,eval_mul,eval_var,eval_var] at hh
  have hz := (mul_pos hc hv').trans_le hh
  have hf : 0 < value m a (den a m) (left a m P c) (right a m B P c) (2*v) (1+v) := by
    rw [ha]
    simpa [form,value,den,left,right] using hz
  rw [he,scaled] at hf
  exact pos_of_mul_pos_right hf (by positivity)

end
end FourCycles.One.Stable.Cert.Minor
