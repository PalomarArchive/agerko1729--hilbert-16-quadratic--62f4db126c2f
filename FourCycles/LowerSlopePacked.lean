module

public import FourCycles.FiveTriangles

@[expose] public section

/-!
# Slope comparison for two negative residues (§7.3)

The bounded triangle uses the affine coordinates (2b,a+b)
of the five-triangle decomposition. For the unbounded region
we use six rectangles, splitting at 1/3, 2/3 and 2.
-/

noncomputable section
namespace FourCycles.LowSlopes
open Packing
set_option maxRecDepth 4096

section
variable {R : Type} [Add R] [Sub R] [Mul R] [Pow R ℕ]
  [OfNat R 1] [OfNat R 2] [OfNat R 3] [OfNat R 4]

def raw (h v t z c j k : R) :=
  let d := (1+v)*c+h*(c-t)
  (t*(c+h*z)+z*d)*((2*c-3*t)^2*d+(c+h*t)*j)-4*d*c*(z-t)*k

def small (h v t z c : R) := raw h v t z c ((2*c-3*z)^2) ((z-t)*(c+h*(2*c-t-z)))
def large (h v t z c : R) := raw h v t z c (c*z) ((c-t)*(c+h*(c-t)))

def V (j : Fin 3) (x y : R) := if j = 2 then x else x+y
def W (j : Fin 3) (x y : R) := if j = 2 then 3*x+y else if j = 1 then x+3*y else x
end

private theorem cone {v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) :
    ∃ (j : Fin 3) (x y : ℝ), 0 ≤ x ∧ 0 ≤ y ∧ V j x y = v ∧ W j x y = w := by
  rcases le_total w v with h | h
  · exact ⟨0,w,v-w,hw,sub_nonneg.mpr h,by simp [V],by simp [W]⟩
  rcases le_total w (3*v) with h' | h'
  · refine ⟨1,(3*v-w)/2,(w-v)/2,by positivity,by positivity,?_,?_⟩ <;> simp [V,W] <;> ring
  exact ⟨2,v,w-3*v,hv,sub_nonneg.mpr h',by simp [V],by simp [W]⟩

private def test (i : Fin 5) (j : Fin 3) :=
  let u := Poly.var (0:Fin 5)
  let v := V j (Poly.var 1) (Poly.var 2)
  let w := W j (Poly.var 1) (Poly.var 2)
  let a := Triangles.A i u v w
  let b := Triangles.B i u v w
  small (Poly.var 3) (Poly.var 4) (2*b) (a+b) (6*(u+v+w))

private theorem checked (i : Fin 5) (j : Fin 3) : Poly.Test 52 (test i j) := by
  fin_cases i <;> fin_cases j <;> decide +kernel

@[simp] private theorem eval_V {k : ℕ} (x : Fin k → ℝ) (i : Fin 3) (v w : Poly k) :
    Poly.eval x (V i v w) = V i (Poly.eval x v) (Poly.eval x w) := by
  fin_cases i <;> simp [V]

@[simp] private theorem eval_W {k : ℕ} (x : Fin k → ℝ) (i : Fin 3) (v w : Poly k) :
    Poly.eval x (W i v w) = W i (Poly.eval x v) (Poly.eval x w) := by
  fin_cases i <;> simp [W]

theorem bounded {h d t z : ℝ} (hh : 0 ≤ h) (hd : 0 ≤ d) (ht : 0 ≤ t)
    (htz : t ≤ z) (hz : z ≤ 1) : 0 ≤ small h d t z 1 := by
  obtain ⟨i,u,v,w,hu,hv,hw,hc,ha,hb⟩ := Triangles.cover (a := z-t/2) (b := t/2)
    (by linarith) (by linarith) (by linarith)
  obtain ⟨j,x,y,hx,hy,hv',hw'⟩ := cone hv hw
  have hp : ∀ k : Fin 5, 0 ≤ ![u,x,y,h,d] k := by intro k; fin_cases k <;> simp <;> assumption
  have he : 0 ≤ small h d (2*(6*(t/2))) (6*(z-t/2)+6*(t/2)) 6 := by
    simpa [test,small,raw,hv',hw',ha,hb,hc] using Poly.sound (checked i j) hp
  rw [show small h d (2*(6*(t/2))) (6*(z-t/2)+6*(t/2)) 6 =
      6^5*small h d t z 1 by unfold small raw; ring] at he
  exact nonneg_of_mul_nonneg_right he (by norm_num)

section
variable {R : Type} [Add R] [Mul R] [OfNat R 1] [OfNat R 2] [OfNat R 3]

def T (j : Fin 3) (x y : R) :=
  if j = 0 then y else if j = 1 then x+2*y else 2*x+3*y
def Z (b : Bool) (t : R) := if b then 1+2*t else 2+t
def D (b : Bool) (t : R) := if b then 1+t else 1
end

private def test2 (i : Fin 3) (b : Bool) :=
  let x := Poly.var (0:Fin 5)
  let y := Poly.var 1
  let w := Poly.var 2
  large (Poly.var 3) (Poly.var 4) (T i x y * D b w) (3*(x+y)*Z b w) (3*(x+y)*D b w)

private theorem checked2 (i : Fin 3) (b : Bool) : Poly.Test 45 (test2 i b) := by
  fin_cases i <;> cases b <;> decide +kernel

@[simp] private theorem eval_T {k : ℕ} (x : Fin k → ℝ) (i : Fin 3) (v w : Poly k) :
    Poly.eval x (T i v w) = T i (Poly.eval x v) (Poly.eval x w) := by
  fin_cases i <;> simp [T]

@[simp] private theorem eval_Z {k : ℕ} (x : Fin k → ℝ) (b : Bool) (u : Poly k) :
    Poly.eval x (Z b u) = Z b (Poly.eval x u) := by
  cases b <;> simp [Z]

@[simp] private theorem eval_D {k : ℕ} (x : Fin k → ℝ) (b : Bool) (u : Poly k) :
    Poly.eval x (D b u) = D b (Poly.eval x u) := by
  cases b <;> simp [D]

theorem unbounded {h d t z : ℝ} (hh : 0 ≤ h) (hd : 0 ≤ d) (ht : 0 ≤ t)
    (ht' : t ≤ 1) (hz : 1 ≤ z) : 0 ≤ large h d t z 1 := by
  obtain ⟨i,x,y,hx,hy,hxy,hT⟩ : ∃ (i : Fin 3) (x y : ℝ), 0 ≤ x ∧ 0 ≤ y ∧
      x+y=1 ∧ T i x y=3*t := by
    rcases le_total (3*t) 1 with h | h
    · exact ⟨0,1-3*t,3*t,by linarith,by linarith,by ring,by simp [T]⟩
    rcases le_total (3*t) 2 with h' | h'
    · exact ⟨1,2-3*t,3*t-1,by linarith,by linarith,by ring,by simp [T]; ring⟩
    exact ⟨2,3-3*t,3*t-2,by linarith,by linarith,by ring,by simp [T]; ring⟩
  obtain ⟨b,w,hw,hD,hZ⟩ : ∃ (b : Bool) (w : ℝ), 0 ≤ w ∧ 0 < D b w ∧ Z b w=D b w*z := by
    rcases lt_or_ge z 2 with hj | hj
    · let w := (z-1)/(2-z)
      have hw : 0 ≤ w := by unfold w; positivity
      refine ⟨true,w,hw,by simp [D]; positivity,?_⟩
      simp only [D,Z,if_true]
      unfold w
      field_simp [(sub_pos.mpr hj).ne']
      ring
    exact ⟨false,z-2,by linarith,by simp [D],by simp [Z,D]⟩
  have hp : ∀ k : Fin 5, 0 ≤ ![x,y,w,h,d] k := by intro k; fin_cases k <;> simp <;> assumption
  have he : 0 ≤ large h d (3*t*D b w) (3*(D b w*z)) (3*D b w) := by
    simpa [test2,large,raw,hxy,hT,hZ] using Poly.sound (checked2 i b) hp
  rw [show large h d (3*t*D b w) (3*(D b w*z)) (3*D b w) =
      (3*D b w)^5*large h d t z 1 by unfold large raw; ring] at he
  exact nonneg_of_mul_nonneg_right he (by positivity)

theorem slope_order {h t z x y : ℝ} (hh : 0 < h) (ht : 0 < t) (ht' : t < 1) (htz : t < z)
    (hx : 0 < x) (hy : 0 < y)
    (hrel : t*(1+h*z)*x+z*(1+h*t)*y = z-t)
    (hbound : (1+h*(1-t))*x ≤ (1+h*t)*y) :
    if z ≤ 1 then 4*(z-t)*(1+h*(2-t-z)) ≤ (2-3*t)^2/x+(2-3*z)^2/y
    else 4*(1-t)*(1+h*(1-t)) ≤ (2-3*t)^2/x+z/y := by
  let p := 1+h*t
  have hp : 0 < p := by unfold p; positivity
  let d := p*y/x-(1+h*(1-t))
  have hd : 0 ≤ d := sub_nonneg.mpr ((le_div_iff₀ hx).mpr hbound)
  have main (j k : ℝ) (hw : 0 ≤ raw h d t z 1 j k) : 4*k ≤ (2-3*t)^2/x+j/y := by
    have he : raw h d t z 1 j k = p*y/x*(z-t)*((2-3*t)^2/x+j/y-4*k) := by
      unfold raw
      rw [show (1+d)*1+h*(1-t) = p*y/x by unfold d; ring]
      have hs : t*(1+h*z)+z*(p*y/x) = (z-t)/x := by
        unfold p; field_simp; linarith only [hrel]
      dsimp only
      rw [hs]
      unfold p
      field_simp
    rw [he] at hw
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hw (by positivity))
  split_ifs with hz
  · have he := bounded hh.le hd ht.le htz.le hz
    simpa only [small,mul_one,mul_assoc] using main _ _ he
  have he := unbounded hh.le hd ht.le ht'.le (le_of_not_ge hz)
  simpa only [large,mul_one,one_mul,mul_assoc] using main _ _ he

end FourCycles.LowSlopes
