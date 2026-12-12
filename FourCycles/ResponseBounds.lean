module

public import FourCycles.Cooperation

@[expose] public section

/-!
# Bounds for forward comparison through a regular turn

We use differences in X and a. The upper bounds for the derivative
in a and the derivative with respect to X are uniform as z → 0
when zσ is bounded and σ is bounded below.
-/

namespace FourCycles.Response.Order

open Real Set
noncomputable section

theorem Mz_bound {z a K : ℝ} (hz : z ∈ Ioo (0:ℝ) 1)
    (hK : 1 ≤ K) (hv : |z*V z a| ≤ K) : Mz z a ≤ (32*K^2)*Xz z := by
  have h := hz.1
  have h₁ : 0 < 1-z^2 := by nlinarith [hz.2]
  have hu := zu_bounds hz
  have hp : 0 ≤ z^2*u z := by
    rw [pow_two,mul_assoc]; exact (mul_pos h hu.1).le
  have hq : z^2*u z ≤ 1/4 := by
    nlinarith [mul_le_mul_of_nonneg_left hu.2.le h.le,hz.2]
  obtain ⟨hl,hr⟩ := abs_le.mp hv
  have hg := mul_nonneg (show 0 ≤ 1+12*z^2*u z+(1-z^2)/3 by linarith)
    (show 0 ≤ z*V z a+K by linarith)
  have hj := mul_nonneg (show 0 ≤ 5-(1+12*z^2*u z+(1-z^2)/3) by nlinarith)
    (show 0 ≤ K by linarith)
  have hm := mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ K+z*V z a by linarith)
  have hn : z*Mz z a = 6*(z*V z a)^2-(1+12*z^2*u z+(1-z^2)/3)*(z*V z a)+
      2*z^2*u z-2*(1-z^2)*(z*u z)^2+(1-z^2)/12 := by
    unfold Mz; field_simp
  have hb : z*Mz z a ≤ 16*K^2 := by
    rw [hn]
    nlinarith only [hm,hg,hj,hq,hK,mul_nonneg h₁.le (sq_nonneg (z*u z)),sq_nonneg z,
      sq_nonneg (K-1)]
  unfold Xz
  rw [mul_one_div]
  apply (le_div_iff₀ (by positivity)).mpr
  have hd := Mz_pos hz a
  linarith only [hb, show 0 ≤ z^3*Mz z a by positivity]

theorem M_diff_X {p q a K : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1)
    (h : p ≤ q) (hK : 1 ≤ K) (hv : |q*V q a| ≤ K) :
    M q a-M p a ≤ (32*(K+1)^2)*(X q-X p) := by
  let C := 32*(K+1)^2
  have hd (y : ℝ) (hy : y ∈ Icc p q) :
      HasDerivAt (fun z => C*X z-M z a) (C*Xz y-Mz y a) y := by
    have hh : y ∈ Ioo (0:ℝ) 1 := ⟨hp.1.trans_le hy.1,hy.2.trans_lt hq.2⟩
    exact ((Xd hh).const_mul C).sub (Md hh a)
  have hg : MonotoneOn (fun z => C*X z-M z a) (Icc p q) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (interior_subset hy)).differentiableAt.differentiableWithinAt)
    intro y hy'
    have hy := interior_subset hy'
    have hh : y ∈ Ioo (0:ℝ) 1 := ⟨hp.1.trans_le hy.1,hy.2.trans_lt hq.2⟩
    rw [(hd y hy).deriv,sub_nonneg]
    apply Mz_bound hh (by linarith : 1 ≤ K+1)
    have hyj := j_bounds hh
    have hqj := j_bounds hq
    have he : |V y a| ≤ |V q a|+1 := by
      rw [show V y a = V q a + (j q-j y) by unfold V; ring]
      have ht : |j q-j y| ≤ 1 := abs_le.mpr
        ⟨by linarith [hyj.2,hqj.1],by linarith [hyj.1,hqj.2]⟩
      linarith [abs_add_le (V q a) (j q-j y)]
    rw [abs_mul,abs_of_pos hq.1] at hv
    rw [abs_mul,abs_of_pos hh.1]
    linarith [mul_le_mul_of_nonneg_left he hh.1.le,
      mul_le_mul_of_nonneg_right hy.2 (abs_nonneg (V q a)),hh.2]
  have ht := hg (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
  dsimp [C] at ht
  linarith

theorem M_diff_a {p a b K : ℝ} (hp : p ∈ Ioo (0:ℝ) 1)
    (h : a ≤ b) (hK : 0 ≤ K) (hv : -K ≤ V p b) :
    M p b-M p a ≤ (8*K+1)*(b-a) := by
  have ht : 0 < 1-p^2 := by nlinarith [hp.1,hp.2]
  have he : M p b-M p a =
      (-(1+3*p^2)*(V p b+V p a)+p-2*p*u p*(1-p^2))*(b-a) := by
    unfold M F V; ring
  rw [he]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr h)
  have hw : 0 ≤ V p a+V p b+2*K := by unfold V at *; linarith
  linarith only [hp.2,mul_nonneg (by positivity : 0 ≤ 1+3*p^2) hw,
    mul_nonneg hK ht.le,mul_nonneg (zu_bounds hp).1.le ht.le]

theorem M_comparison {p q a b K : ℝ}
    (hp : p ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1) (hK : 1 ≤ K)
    (hvb : -K ≤ V q b) (hb : |q*V q b| ≤ K) (hd : a ≤ b) (hX : a-b ≤ X p-X q) :
    (32*(K+1)^2+8*(K+1)+1)*(a-b) ≤ M p a-M q b := by
  have hw : -(K+1) ≤ V p b := by
    unfold V at hvb ⊢
    linarith [(j_bounds hp).2,(j_bounds hq).1]
  have h₁ := M_diff_a hp hd (show 0 ≤ K+1 by linarith) hw
  have h₂ : 32*(K+1)^2*(a-b) ≤ M p b-M q b := by
    rcases le_total p q with ht | ht
    · have hu := M_diff_X hp hq ht hK hb
      linarith only [hu,mul_le_mul_of_nonneg_left hX (by positivity : 0 ≤ 32*(K+1)^2)]
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hd)).trans
      (sub_nonneg.mpr ((Mmono b).monotoneOn hq hp ht))
  linarith only [h₁,h₂]

end
end FourCycles.Response.Order
