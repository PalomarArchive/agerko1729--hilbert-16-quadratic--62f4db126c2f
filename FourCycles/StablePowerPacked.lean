module

public import FourCycles.StableRange

@[expose] public section

/-! # Signs for inverse powers of the regular slopes in the small-ratio chart -/

namespace FourCycles.One.Stable.Power
open FourCycles.Packing Poly
set_option maxHeartbeats 8000000
set_option maxRecDepth 65536

def test (M D H W A L B F C K T Z : Poly 4) (first : Bool) :=
  let a := T*L-A*Z
  let b := T*F-B*Z
  let c := T*K-C*Z
  let d := T+Z
  let P := a*b*c*d
  let i := T*L*b*c*d
  let k := T*F*a*c*d
  let e := T*K*a*b*d
  let l := T*a*b*c
  let J := 2*P-3*l+k+e-i
  let N := -3*l*(P-l)+k*(P-k)+e*(P-e)-i*(P-i)
  if first then J else H*J^2-W*((M+2*D)*P-(M+D)*(l+i))*J-W*(M+D)*N

def row (hi first left : Bool) (s j u v : Poly 4) :=
  let M := 2*s
  let D := 1+s
  let E := 2*M+D
  let G := M+3*D
  let F := D*G*(1+j)
  let B := if hi then E*(2*D+G*j) else M*G+2*D*E*j
  let C := if hi then E*(3*D+G*j) else (M+D)*G+3*j*D*E
  let K := if hi then D*(2*D-M+G*j) else D*(2*D-M)*j
  let A := if hi then 2*E else B
  let L := (if hi then G else F)*(1+u)
  let W := if hi then 8*F else 1
  let H := if hi then M*(W-E*(M+D)*j) else M
  let T := if left then A*v else if hi then B*K+C*F*v else C*(2*K+(3*K+C)*v)
  let Z := if left then L*(1+v) else if hi then (1+v)*K*F else (1+v)*K*(3*K+C)
  let r := test M D H W A L B F C K T Z first
  if left then -r else r

def witness (hi first left : Bool) (j v : Poly 4) :=
  if left then if hi then 1 else if first then j^2 else j^4
  else if hi then v^5 else j^2*v^7

def entry (hi first left : Bool) :=
  row hi first left (var 0) (var 1) (var 2) (var 3)-witness hi first left (var 1) (var 3)

theorem first_check (hi : Bool) : Test 175 (entry hi true true) := by
  cases hi <;> decide +kernel

theorem curve_check (hi left : Bool) : Test 175 (entry hi false left) := by
  cases hi <;> cases left <;> decide +kernel

noncomputable section

def testR (M D H W A L B F C K T Z : ℝ) (first : Bool) :=
  let a := T*L-A*Z
  let b := T*F-B*Z
  let c := T*K-C*Z
  let d := T+Z
  let P := a*b*c*d
  let i := T*L*b*c*d
  let k := T*F*a*c*d
  let e := T*K*a*b*d
  let l := T*a*b*c
  let J := 2*P-3*l+k+e-i
  let N := -3*l*(P-l)+k*(P-k)+e*(P-e)-i*(P-i)
  if first then J else H*J^2-W*((M+2*D)*P-(M+D)*(l+i))*J-W*(M+D)*N

def rowR (hi first left : Bool) (s j u v : ℝ) :=
  let M := 2*s
  let D := 1+s
  let E := 2*M+D
  let G := M+3*D
  let F := D*G*(1+j)
  let B := if hi then E*(2*D+G*j) else M*G+2*D*E*j
  let C := if hi then E*(3*D+G*j) else (M+D)*G+3*j*D*E
  let K := if hi then D*(2*D-M+G*j) else D*(2*D-M)*j
  let A := if hi then 2*E else B
  let L := (if hi then G else F)*(1+u)
  let W := if hi then 8*F else 1
  let H := if hi then M*(W-E*(M+D)*j) else M
  let T := if left then A*v else if hi then B*K+C*F*v else C*(2*K+(3*K+C)*v)
  let Z := if left then L*(1+v) else if hi then (1+v)*K*F else (1+v)*K*(3*K+C)
  let r := testR M D H W A L B F C K T Z first
  if left then -r else r

theorem positive (hi first left : Bool) {s j u v : ℝ} (hs : 0 ≤ s) (hj : 0 ≤ j)
    (hu : 0 ≤ u) (hv : 0 < v) (hj' : hi = false → 0 < j) (hf : first = true → left = true) :
    0 < rowR hi first left s j u v := by
  have hcheck : Test 175 (entry hi first left) := by
    cases first
    · exact curve_check hi left
    rw [hf rfl]
    exact first_check hi
  let x := ![s,j,u,v]
  have h := sound hcheck (x := x) (by intro i;fin_cases i <;> simp [x,hs,hj,hu,hv.le])
  rw [entry,eval_sub,sub_nonneg] at h
  have hw : 0 < eval x (witness hi first left (var 1) (var 3)) := by
    cases hi
    · have := hj' rfl
      cases first <;> cases left <;> simp [witness,x] <;> positivity
    cases left <;> simp [witness,x];positivity
  have he := hw.trans_le h
  cases hi <;> cases first <;> cases left <;> simpa [row,test,rowR,testR,x] using he

end
end FourCycles.One.Stable.Power
