module

public import FourCycles.PolePolynomial

@[expose] public section

/-!
# Exterior curvature measured from the value at zero

The position interval is split at ab/(a+2(1+b)). A
positive monomial independent of the split variable
witnesses strictness also on the common boundary.
-/

namespace FourCycles.PoleBasis.Projected

open Set

abbrev Packed := Packing.Poly 3

def outer {α : Type} [Add α] [Mul α] [∀ n : ℕ, OfNat α n]
    (left : Bool) (b u v : α) : Point α :=
  let W := 1+5*b+u
  let Y := if left then W else W*(1+v)
  let R := if left then 4*(1+b)*(1+v) else 4*(1+b)
  let U := Y+R
  ⟨2*U,W*U,2*b*U,2*b*Y⟩

def probe (i : Form) (left : Bool) : Packed :=
  let x := outer left (.var 0) (.var 1) (.var 2)
  polynomial x (jet i x) 1 1 - (.var 0 : Packed)^6

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
theorem probe_good (i : Form) (left : Bool) : Packing.Poly.Test 140 (probe i left) := by
  cases i <;> cases left <;> decide +kernel

noncomputable section

variable {a b z u v : ℝ}

theorem outer_test (i : Form) (left : Bool) (hb : 0<b) (hu : 0≤u) (hv : 0≤v) :
    let x := outer left b u v
    0 < polynomial x (jet i x) 1 1 := by
  let w : Fin 3 → ℝ := ![b,u,v]
  have hg (j : Fin 3) : 0≤w j := by fin_cases j <;> simp [w,hb.le,hu,hv]
  have h := Packing.Poly.sound (probe_good i left) hg
  have he : (outer left (.var 0) (.var 1) (.var 2) : Point Packed).eval w=outer left b u v := by
    cases left <;> simp [Point.eval,outer,w]
  simp only [probe,Packing.Poly.eval_sub,eval_poly,he,Packing.Poly.eval_pow,
    Packing.Poly.eval_var,Packing.Poly.eval_one] at h
  exact (pow_pos hb 6).trans_le (sub_nonneg.mp h)


theorem centered (i : Form) (hz : 0<z) (he : z<b) (ha : 5*b<2*a-1) : Test i a b z 1 := by
  have hb := hz.trans he
  have hp : 0<a := by linarith
  let u := 2*a-1-5*b
  have hu : 0≤u := by unfold u; linarith
  have hw : 1+5*b+u=2*a := by unfold u; ring
  let y := a*(b-z)
  let r := 2*(1+b)*z
  have hy : 0<y := mul_pos hp (sub_pos.mpr he)
  have hr : 0<r := by unfold r; positivity
  have run (left : Bool) (v Y R : ℝ) (hv : 0≤v) (hY : 0<Y) (hR : 0<R)
      (h : outer left b u v=⟨2*(Y+R),2*a*(Y+R),2*b*(Y+R),2*b*Y⟩)
      (hrel : (Y+R)*z=b*Y) : Test i a b z 1 := by
    have hq : outer left b u v=point a b z (2*(Y+R)) := by
      rw [h]
      unfold point
      congr 1 <;> nlinarith only [hrel]
    have hd := outer_test i left hb hu hv
    rw [hq] at hd
    simpa only [div_one] using certify i hz he ha (by positivity) zero_lt_one hd
  rcases le_total r y with h|h
  · refine run true (y/r-1) (2*a) (4*(1+b)*(y/r))
      (sub_nonneg.mpr ((le_div_iff₀ hr).mpr (by simpa using h))) (by positivity) (by positivity) ?_ ?_
    · simp [outer,hw]
    · field_simp
      unfold y r
      ring
  · refine run false (r/y-1) (2*a*(r/y)) (4*(1+b))
      (sub_nonneg.mpr ((le_div_iff₀ hy).mpr (by simpa using h))) (by positivity) (by positivity) ?_ ?_
    · simp [outer,hw]
    · field_simp
      unfold y r
      ring

theorem mix_centered (c : Mix) (hc : c.valid) (hz : 0<z) (he : z<c.b) :
    Good (H c.a c.b z) (c.value z-c.value 0) (c.first z) (c.second z) := by
  simpa using mix c hc (fun i => centered i hz he hc.2.1)
end
end FourCycles.PoleBasis.Projected
