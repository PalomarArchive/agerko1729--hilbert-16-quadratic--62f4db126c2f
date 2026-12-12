module

public import FourCycles.NegativeWave

@[expose] public section

/-!
# A quartic test for the opposite-side comparison (Lemma 10.7)

Two intervening roots suffice. The values at zero and minus one
control the remaining quadratic factor through partial fractions.
-/
noncomputable section
open Set
namespace FourCycles.Saddle

structure SourceQuartic where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ

namespace SourceQuartic
variable (N : SourceQuartic)

def eval (x : ℝ) := N.a*x^4+N.b*x^3+N.c*x^2+N.d*x+N.e
def ratio (x : ℝ) := N.eval x/(x*(1+x)^2)

theorem divide {u v : ℝ} (hu : N.eval u = 0) (hv : N.eval v = 0) (huv : u < v) :
    ∃ b c : ℝ, ∀ t, N.eval t = (u-t)*(v-t)*(N.a*t^2+b*t+c) := by
  let b := N.b+(u+v)*N.a
  let c := N.c+(u+v)*b-N.a*u*v
  let d := N.d+(u+v)*c-u*v*b
  let e := N.e-u*v*c
  have h (t : ℝ) : N.eval t = (u-t)*(v-t)*(N.a*t^2+b*t+c)+d*t+e := by
    unfold eval d e c b
    ring
  have h₁ := h u
  have h₂ := h v
  rw [hu,sub_self,zero_mul,zero_mul,zero_add] at h₁
  rw [hv,sub_self,mul_zero,zero_mul,zero_add] at h₂
  have hd : d = 0 := (mul_eq_zero.mp (show d*(v-u)=0 by linarith only [h₁,h₂])).resolve_right
    (sub_pos.mpr huv).ne'
  have he : e = 0 := by rw [hd] at h₁;linarith only [h₁]
  exact ⟨b,c,fun t => by rw [h,hd,he,zero_mul,add_zero,add_zero]⟩

theorem increases {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z)
    (h₀ : N.eval 0 < 0) (h₁ : 0 < N.eval (-1)) (hl : N.eval x < 0)
    (hm : 0 < N.eval y) (hr : N.eval z < 0) : ∃ a, 0 < a ∧ HasDerivAt N.ratio a x := by
  have hc : Continuous N.eval := by unfold eval;fun_prop
  obtain ⟨u,hu,eu⟩ := intermediate_value_Icc hxy.le hc.continuousOn ⟨hl.le,hm.le⟩
  obtain ⟨v,hv,ev⟩ := intermediate_value_Icc' hyz.le hc.continuousOn ⟨hr.le,hm.le⟩
  have hx' := hu.1.lt_of_ne (fun h => hl.ne (h.symm ▸ eu))
  have hu' := hu.2.lt_of_ne (fun h => hm.ne' (h ▸ eu))
  have huv := hu'.trans_le hv.1
  have hv' := hx'.trans huv
  obtain ⟨b,c,h⟩ := N.divide eu ev huv
  have hu₀ := hx.trans hx'
  have hv₀ := hx.trans hv'
  have hneg : c < 0 := by
    rw [h] at h₀
    exact neg_of_mul_neg_right (show u*v*c < 0 by linarith only [h₀]) (mul_pos hu₀ hv₀).le
  have hpos : 0 < N.a-b+c := by
    rw [h] at h₁
    exact pos_of_mul_pos_right (show 0 < (u+1)*(v+1)*(N.a-b+c) by linarith only [h₁]) (by positivity)
  let A := fun t : ℝ => (u-t)/(1+t)
  let B := fun t : ℝ => N.a+c/t-(N.a-b+c)/(1+t)
  let C := fun t : ℝ => v-t
  have he {t : ℝ} (ht : 0 < t) : N.ratio t = A t*C t*B t := by
    unfold ratio A B C
    rw [h]
    field_simp
    ring
  have hA : 0 < A x := div_pos (sub_pos.mpr hx') (by positivity)
  have hC : 0 < C x := sub_pos.mpr hv'
  have hB : B x < 0 := by
    have hh : N.ratio x < 0 := div_neg_of_neg_of_pos hl (by positivity)
    rw [he hx] at hh
    exact neg_of_mul_neg_right hh (mul_pos hA hC).le
  let a := -(1+u)/(1+x)^2
  let d := -c/x^2+(N.a-b+c)/(1+x)^2
  have ha : a < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
  have hd : 0 < d := add_pos (div_pos (neg_pos.mpr hneg) (sq_pos_of_pos hx)) (div_pos hpos (by positivity))
  have hi := hasDerivAt_id x
  have eA : HasDerivAt A a x := by
    convert! (hi.const_sub u).div (hi.const_add 1) (show 1+x ≠ 0 by positivity) using 1
    dsimp [a];ring
  have eB : HasDerivAt B d x := by
    convert! (((hasDerivAt_const x c).div hi hx.ne').const_add N.a).sub
      ((hasDerivAt_const x (N.a-b+c)).div (hi.const_add 1) (show 1+x ≠ 0 by positivity)) using 1
    dsimp [d];ring
  have eC : HasDerivAt C (-1) x := hi.const_sub v
  have he' := ((eA.mul eC).mul eB).congr_of_eventuallyEq ((eventually_gt_nhds hx).mono (fun _ ht => he ht))
  refine ⟨_,?_,he'⟩
  exact add_pos (mul_pos_of_neg_of_neg
    (add_neg (mul_neg_of_neg_of_pos ha hC) (mul_neg_of_pos_of_neg hA neg_one_lt_zero)) hB) (mul_pos (mul_pos hA hC) hd)

end SourceQuartic
end FourCycles.Saddle
