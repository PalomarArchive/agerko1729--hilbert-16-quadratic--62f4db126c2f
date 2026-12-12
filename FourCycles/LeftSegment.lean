module

public import FourCycles.LeftBatch

@[expose] public section

/-! # The four strip rows of §7.2 -/

namespace FourCycles.Source
open Packing
noncomputable section

structure Segment where
  band : Band
  first : Bool
  sharp : Bool

namespace Segment

def J (b : Segment) (m : ℝ) := if b.first then m else (7*m-4)/5
def Amax (m : ℝ) := 2*(1+2*m)/(3+m)
def emax (b : Segment) (m : ℝ) := if b.sharp then 4*(2-m) else 1
def level (m A : ℝ) := (A-m)/(m*(1+A)^2)
def startNum (b : Segment) (m A r : ℝ) :=
  if b.first then r*level m A else level m A*(1+A*r)+A*(r-1)/100
def startDen (b : Segment) (m A r : ℝ) :=
  if b.first then 1+level m A else 1+A+level m A*(1+A*r)-A^2*(r-1)/100
def start (b : Segment) (m A r : ℝ) := b.startNum m A r/b.startDen m A r
def width (b : Segment) (m : ℝ) :=
  if b.band.last then 2*(2-m) else (if b.first then 1 else 2)/(1+2*m)^2

def point (b : Segment) (upper : Bool) (s x y : ℝ) : Point ℝ :=
  let M := b.band.M s
  let N := b.band.N s
  let a := if b.first then M*(3*N+M)+2*N*(N+2*M)*x else (7*M-4*N)*(3*N+M)+10*N*(N+2*M)*x
  let u := if b.first then N*(3*N+M)*(1+x) else 5*N*(3*N+M)*(1+x)
  let U := if b.sharp then N*(1+y) else 1+y
  let V := if b.sharp then 4*(2*N-M)*y else y
  let r := U+V
  let d := N*a-M*u
  let j := M*(a+u)^2
  let h := 100*u^2*d*(u*U+a*r)
  let e := if b.first then r*d*u else h+a*u*j*V
  let f := if b.first then U*(d*u+j) else 100*u*(a+u)*U*j+h-a^2*j*V
  let w := if b.band.last then 2*(2*N-M) else if b.first then N^2 else 2*N^2
  let t := if b.band.last then N else (N+2*M)^2
  ⟨M,N,a,u,r,U,if upper then t*e+w*f else e,if upper then t*f else f⟩

def grid (b : Segment) (upper : Bool) : Point (Poly 4) :=
  let s := Poly.var 0
  let x := Poly.var 1
  let y := Poly.var 2
  let M := Poly.const b.band.hi+Poly.const b.band.lo*s
  let N := Poly.const b.band.base*(1+s)
  let a := if b.first then M*(3*N+M)+2*N*(N+2*M)*x else (7*M-4*N)*(3*N+M)+10*N*(N+2*M)*x
  let u := if b.first then N*(3*N+M)*(1+x) else 5*N*(3*N+M)*(1+x)
  let U := if b.sharp then N*(1+y) else 1+y
  let V := if b.sharp then 4*(2*N-M)*y else y
  let r := U+V
  let d := N*a-M*u
  let j := M*(a+u)^2
  let h := 100*u^2*d*(u*U+a*r)
  let e := if b.first then r*d*u else h+a*u*j*V
  let f := if b.first then U*(d*u+j) else 100*u*(a+u)*U*j+h-a^2*j*V
  let w := if b.band.last then 2*(2*N-M) else if b.first then N^2 else 2*N^2
  let t := if b.band.last then N else (N+2*M)^2
  ⟨M,N,a,u,r,U,if upper then t*e+w*f else e,if upper then t*f else f⟩

theorem grid_eval (b : Segment) (i : Bool) (u : Fin 4 → ℝ) :
    (grid b i).map (Poly.eval u)=point b i (u 0) (u 1) (u 2) := by
  simp only [Point.map,grid,point,Band.M,Band.N,eval_ite,Poly.eval_add,Poly.eval_sub,Poly.eval_mul,
    Poly.eval_pow,Poly.eval_ofNat,Poly.eval_one,Poly.eval_var,Poly.eval_const]

def certificate (b : Segment) (w : ℕ) : Prop :=
  ∀ i : Bool, Poly.Test w ((b.grid i).check b.band.last b.band.last)

theorem point_ok {b : Segment} {w : ℕ} (hc : b.certificate w)
    {s x y : ℝ} (hs : 0 ≤ s) (hs' : b.band.last=true → 0 < s) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (i : Bool) : (b.point i s x y).ok := by
  intro z hz
  have he := Point.sound (hc i) ![s,x,y,z] (vector_nonneg hs hx hy hz) hs'
  rw [grid_eval] at he
  exact he

set_option maxHeartbeats 2000000
set_option maxRecDepth 32768

def row1 : Segment := ⟨⟨0,3,2,false⟩,true,false⟩
theorem check1 : row1.certificate 255 := by unfold certificate; decide +kernel

def row2 : Segment := ⟨⟨30,37,20,false⟩,false,false⟩
theorem check2 : row2.certificate 479 := by unfold certificate; decide +kernel

def row3 : Segment := ⟨⟨37,39,20,false⟩,false,true⟩
theorem check3 : row3.certificate 479 := by unfold certificate; decide +kernel

def row4 : Segment := ⟨⟨39,40,20,true⟩,false,true⟩
theorem check4 : row4.certificate 479 := by unfold certificate; decide +kernel

end Segment

end
end FourCycles.Source
