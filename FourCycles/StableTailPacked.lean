module

public import FourCycles.StableRange

@[expose] public section

/-! # Column certificates for the displaced-line comparison, §9 -/

namespace FourCycles.One.Stable.Cert.Tail
open FourCycles.Packing Poly
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

inductive Wing where
  | near | uniform | shape | outer
  deriving DecidableEq

def profile (hi : Bool) (w : Wing) : Data P :=
  let s := var 0
  let u := var 1
  let v := var 2
  let M := if hi then 14+15*s else 9+10*s
  let D := if hi then 7*(1+s) else 5*(1+s)
  let J := if hi then M else 2*D
  let A := J+D*u
  let T := match w with
    | .near => 2+10*v
    | .outer => A+D*v
    | _ => 2*v
  let Z := if w = .outer then D else 5*(1+v)
  let W := match w with
    | .near => J
    | .uniform => 50*J+7*D
    | .shape => 4*J*A+D^2*u
    | .outer => 4*T+15*Z*u
  let G := match w with
    | .near => 2*D
    | .uniform => 100*D
    | .shape => 8*A*D
    | .outer => 4*T
  ⟨M,D,A,D,T,Z,(M+2*D)*W,D*G,0,1⟩

def mult : Wing → P
  | .uniform => (1+2*var 2)^64*(1+var 1)^8
  | .shape => (1+2*var 2)^24*(1+var 1)^3
  | _ => 1

def witness : Wing → P
  | .near => var 1^2
  | _ => var 1^2*var 2^3

theorem checkedF (hi : Bool) (w : Wing) :
    Poly.Test 240 (mult w*rawF (profile hi w)-witness w) := by
  cases hi <;> cases w <;> decide +kernel

theorem checkedB (hi : Bool) (w : Wing) :
    Poly.Test 240 (mult w*rawB (profile hi w)-witness w) := by
  cases hi <;> cases w <;> decide +kernel

theorem checkedP (hi : Bool) (w : Wing) :
    Poly.Test 240 (mult w*rawP (profile hi w)-witness w) := by
  cases hi <;> cases w <;> decide +kernel

end FourCycles.One.Stable.Cert.Tail
