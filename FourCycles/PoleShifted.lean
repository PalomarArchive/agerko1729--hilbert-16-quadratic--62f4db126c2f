module

public import FourCycles.PoleReference

@[expose] public section

/-!
# Curvature at the shifted reference

The direct test covers the range b≤3(2a−1)/22.
The exterior cap restricts the position to z≥ab/(a+1+b).
Both inequalities may be closed in the polynomial test.
-/

namespace FourCycles.PoleBasis.Projected

open Set

section
variable {α : Type} [Add α] [Sub α] [Mul α] [Pow α ℕ] [∀ n : ℕ, OfNat α n]

def offset (A N D w : α) : Point α :=
  let Y := A*(1+w)*D
  let U := Y+3*(D+N)
  ⟨3*D*U,A*D*U,3*N*U,3*N*Y⟩

def above (A N D : α) := (A-6)*(3+A)*(D+N)^2

def below (A N D : α) := 9*(A*D-3*N)*((A-3)*D-6*N)

def shiftTest (i : Form) (u v w : α) :=
  let A := 10+u
  let N := 2*A-3
  let D := 22*(1+v)
  let x := offset A N D w
  polynomial x (jet i x) (above A N D) (below A N D)

end

def shiftProbe (i : Form) : Packed :=
  shiftTest i (.var 0) (.var 1) (.var 2) - 1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2500000 in
theorem shift_good (i : Form) : Packing.Poly.Test 450 (shiftProbe i) := by
  cases i <;> decide +kernel

noncomputable section

variable {a b z u v w : ℝ}

theorem shift_pos (i : Form) (hu : 0≤u) (hv : 0≤v) (hw : 0≤w) : 0<shiftTest i u v w := by
  let x : Fin 3 → ℝ := ![u,v,w]
  have hg (j : Fin 3) : 0≤x j := by fin_cases j <;> simp [x,hu,hv,hw]
  have h := Packing.Poly.sound (shift_good i) hg
  have he (A N D W : Packed) :
      (offset A N D W).eval x=offset (A.eval x) (N.eval x) (D.eval x) (W.eval x) := by
    simp [Point.eval,offset]
  have hy : (shiftProbe i).eval x=shiftTest i u v w-1 := by
    simp [shiftProbe,shiftTest,eval_poly,he,above,below,x]
  rw [hy] at h
  linarith

def ratio (a b : ℝ) := (a-2)*(1+a)*(1+b)^2/(9*(a-b)*(a-1-2*b))

theorem shifted (i : Form) (ha : 10/3≤a) (hb : 0<b) (hm : b≤3*(2*a-1)/22)
    (hz : a*b/(a+1+b)≤z) (he : z<b) : Test i a b z (ratio a b) := by
  have ht : 5*b<2*a-1 := by linarith
  have hp : 0<a := by linarith
  have hk : 0<z := (show 0<a*b/(a+1+b) by positivity).trans_le hz
  let u := 3*a-10
  let v := 3*(2*a-1)/(22*b)-1
  let w := (1+b)*z/(a*(b-z))-1
  have hu : 0≤u := by unfold u; linarith
  have hv : 0≤v := sub_nonneg.mpr ((le_div_iff₀ (by positivity)).mpr (by linarith))
  have hw : 0≤w := sub_nonneg.mpr ((le_div_iff₀ (mul_pos hp (sub_pos.mpr he))).mpr
    (by nlinarith only [(div_le_iff₀ (by positivity : 0<a+1+b)).mp hz]))
  let D := 22*(1+v)
  have hD : 0<D := by unfold D; positivity
  have hA : 10+u=3*a := by unfold u; ring
  have hN : 2*(3*a)-3=b*D := by unfold D v; field_simp; ring
  let Y := 3*a*(1+w)*D
  let U := Y+3*(D+b*D)
  have hU : 0<U := by unfold U Y; positivity
  have hrel : z*U=b*Y := by
    unfold U Y w
    have := sub_pos.mpr he
    field_simp
    ring
  have hpoint : offset (3*a) (b*D) D w = point a b z (3*D*U) := by
    change Point.mk _ (3*a*D*U) (3*(b*D)*U) (3*(b*D)*Y) = Point.mk _ _ _ _
    congr 1
    · ring
    · ring
    · linear_combination -3*D*hrel
  have hfac : 0<a-1-2*b := by linarith
  have hfac' : 0<a-b := by linarith
  have hbelow : below (3*a) (b*D) D = 9*D^2*(9*(a-b)*(a-1-2*b)) := by unfold below; ring
  have hratio : ratio a b = above (3*a) (b*D) D/below (3*a) (b*D) D := by
    rw [hbelow]
    unfold ratio above
    field_simp
    ring
  have hg := shift_pos i hu hv hw
  simp only [shiftTest,hA,hN] at hg
  change 0<polynomial (offset (3*a) (b*D) D w) (jet i (offset (3*a) (b*D) D w))
    (above (3*a) (b*D) D) (below (3*a) (b*D) D) at hg
  rw [hpoint] at hg
  rw [hratio]
  exact certify i hk he ht (by positivity) (by rw [hbelow]; positivity) hg

theorem mix_shifted (c : Mix) (hc : c.valid) (ha : 10/3≤c.a)
    (hm : c.b≤3*(2*c.a-1)/22) (hz : c.a*c.b/(c.a+1+c.b)≤z) (he : z<c.b) :
    Good (H c.a c.b z) (c.value z-ratio c.a c.b*c.value 0) (c.first z) (c.second z) :=
  mix c hc (fun i => shifted i ha hc.1 hm hz he)
end
end FourCycles.PoleBasis.Projected
