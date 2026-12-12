module

public import FourCycles.SharpShift

@[expose] public section

/-!
# The divided secant on the narrow strip (§7.2)

The root divided by the radius is compared directly in the
quadratic equation at the same logarithmic separation.
-/

namespace FourCycles.SinhPair
open Real Set FourCycles.One FourCycles.Saddle
noncomputable section
variable {m A x y : ℝ}

theorem R_bound (hm : 1 ≤ m) (hx : 0 < x) : m ≤ R m x := by
  have hm' : 0 < m := by linarith
  have hf : StrictMonoOn U (Ioi 0) := by
    apply rises
    intro t ht
    have h : 0 < L t := by
      rw [L,sub_pos,div_lt_iff₀ ht,mul_comm]
      exact one_lt_G ht
    exact ⟨_,mul_pos (U_pos ht) h,Ud ht⟩
  have hh := hf.monotoneOn hx (mul_pos hm' hx) (le_mul_of_one_le_left hx.le hm)
  rw [U,U,div_le_div_iff₀ hx (mul_pos hm' hx)] at hh
  rw [R,le_div_iff₀ (sinh_pos_iff.mpr hx)]
  apply le_of_mul_le_mul_right _ hx
  linarith only [hh]

theorem root_lower (h : Root m A x y) (hm : 1 ≤ m) (hA : A ≤ m)
    {z : ℝ} (hz : R m x ≤ z) (he : R m x*z^2 = c m m z+b m m x) :
    A/m*R m x ≤ y := by
  let M := R m x
  let N := R (m+2) x/(m+2)
  have hv := h.m_pos
  have ha := h.A_pos
  have hy := h.y_pos
  have ht : m ≤ M := R_bound hm h.x_pos
  have hM := hv.trans_le ht
  have hN : 0 < N := div_pos (R_pos (by positivity) h.x_pos) (by positivity)
  have hroot : M*y^2 = m*(A-1)*y+m*A*N := by
    unfold M N
    rw [h.quadratic]
    unfold b c; ring
  have hcmp : M*z^2 = m*(m-1)*z+m^2*N := by
    unfold M N
    rw [he]
    unfold b c; ring
  have hz' := hM.trans_le hz
  have hbig : 0 ≤ M*(z+M)-m*(m-1) := by
    linarith only [mul_pos hM hz',pow_le_pow_left₀ hv.le ht 2,hv]
  have h₁ : M^3 ≤ m*(m-1)*M+m^2*N := by
    linarith only [hcmp,mul_nonneg hbig (sub_nonneg.mpr hz)]
  have h₂ : A*M^3 ≤ m^2*(A-1)*M+m^3*N := by
    linarith only [mul_le_mul_of_nonneg_left h₁ hv.le,
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hA) hM.le) (sub_nonneg.mpr (pow_le_pow_left₀ hv.le ht 2))]
  let Y := A/m*M
  have hY : 0 < Y := by unfold Y; positivity
  have hh : M*Y^2 ≤ m*(A-1)*Y+m*A*N := by
    unfold Y; field_simp
    linarith only [h₂]
  have hpos : 0 < M*(y+Y)-m*(A-1) := by
    apply pos_of_mul_pos_left _ hy.le
    linarith only [hroot,mul_pos (mul_pos hv ha) hN,mul_pos (mul_pos hM hy) hY]
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ hpos
  linarith only [hh,hroot]

variable {p : Params} {l n : ℝ}

theorem root_of_pair (hp : p.saddleRange) (hq : 1/3 < p.q) (hk : 0 < p.k) (h : Pair p l n) :
    Root (index p) p.A (X p l n) (Y l n) := by
  have hq' : 0 < p.q := by linarith
  have hm' : index p < 2 := by rw [index,div_lt_iff₀ hq',Params.k]; linarith
  exact ⟨X_pos hq' h.pos (h.lower.trans h.upper),exp_pos _,div_pos hk hq',hm',hp.1,
    quadratic hq' hk h.pos (h.lower.trans h.upper) h.equal⟩

theorem ξ_large (hp : p.saddleRange) (hq : 1/3 < p.q) (hk : 0 < p.k)
    (ha : index p ≤ p.A) (h : Pair p l n) : 1 ≤ ξ p l n := by
  have hq' : 0 < p.q := by linarith
  have hh := high_pair hp hk hq ha h
  rw [(divided hq' hk h).1] at hh
  have hl := h.pos
  have hn := h.high
  rw [div_lt_iff₀ (by positivity)] at hh
  linarith only [hh]

theorem ξ_small (hp : p.saddleRange) (hq : 1/3 < p.q) (hk : 0 < p.k)
    (hm : 1 ≤ index p) (ha : p.A ≤ index p) (h : Pair p l n) :
    p.A/index p ≤ ξ p l n ∧ p.A ≤ Y l n := by
  have hq' : 0 < p.q := by linarith
  have hm' : 0 < index p := div_pos hk hq'
  have ht := root_of_pair hp hq hk h
  have hM := R_pos hm' ht.x_pos
  obtain ⟨u,hu,h',_⟩ := h.enlarge hp hq' hk ha
  have hu' := zero_lt_one.trans_le hu
  have hv := root_of_pair (move_range hp hm') hq hk h'
  have hξ := ξ_large (move_range hp hm') hq hk le_rfl h'
  have hx : X (move p (index p)) (u*l) (u*n) = X p l n := by
    unfold X
    rw [log_mul hu'.ne' h.high.ne',log_mul hu'.ne' h.pos.ne']
    change p.q*_ = _; ring
  unfold ξ at hξ
  rw [hx] at hv hξ
  have hg : R (index p) (X p l n) ≤ Y (u*l) (u*n) := (one_le_div hM).mp hξ
  have hlow := root_lower ht hm ha hg hv.quadratic
  refine ⟨(le_div_iff₀ hM).mpr hlow,?_⟩
  have hh := mul_le_mul_of_nonneg_left (R_bound hm ht.x_pos) (div_pos hp.1 hm').le
  rw [div_mul_cancel₀ _ hm'.ne'] at hh
  exact hh.trans hlow

theorem n_large (hp : p.saddleRange) (hq : 1/3 < p.q) (hk : 0 < p.k)
    (hm : 1 ≤ index p) (ha : p.A ≤ 2) (h : Pair p l n)
    (he : T p l n ≤ 1/100) : 150 < n := by
  have hq' : 0 < p.q := by linarith
  have ht := root_of_pair hp hq hk h
  have hξ : p.A/2 ≤ ξ p l n := by
    rcases le_total p.A (index p) with hu|hu
    · exact (div_le_div_of_nonneg_left hp.1.le ht.m_pos ht.m_lt.le).trans (ξ_small hp hq hk hm hu h).1
    linarith only [ha,ξ_large hp hq hk hu h]
  rw [(divided hq' hk h).2,div_le_iff₀ (mul_pos (sub_pos.mpr h.lower) (sub_pos.mpr h.upper))] at he
  apply lt_of_mul_lt_mul_left _ hp.1.le
  linarith only [he,hξ,mul_pos h.pos (sub_pos.mpr h.upper),sq_nonneg p.A]

theorem low_level (hp : p.saddleRange) (hq : 1/3 < p.q) (hk : 0 < p.k)
    (hm : 1 ≤ index p) (ha : p.A ≤ index p) (h : Pair p l n) :
    level p ≤ -D p l n := by
  have hq' : 0 < p.q := by linarith
  have hM : 0 < index p := div_pos hk hq'
  have hA := hp.1
  have hl := h.pos
  have hn := h.high
  obtain ⟨hu,hv⟩ := ξ_small hp hq hk hm ha h
  have hln : p.A^2 ≤ l*n := by rw [y_square hl hn]; exact pow_le_pow_left₀ hA.le hv 2
  have hsum : 2*p.A ≤ l+n := by nlinarith only [hln,hA,hl,hn,sq_nonneg (l-n)]
  have hprod : (1+p.A)^2 ≤ (1+l)*(1+n) := by linarith only [hsum,hln]
  rw [div_le_iff₀ hM] at hu
  rw [level_eq hp hq' hk,(divided hq' hk h).1,← neg_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg (1+p.A)),
    mul_le_mul_of_nonpos_left hprod (sub_nonpos.mpr ha)]

theorem level_le (hp : p.saddleRange) (hq : 1/3 < p.q) (hk : 0 < p.k)
    (hm : 1 ≤ index p) (h : Pair p l n) (hd : 0 ≤ deriv (DStar p) (height p l)) :
    level p ≤ -D p l n := by
  rcases le_total p.A (index p) with hu|hu
  · exact low_level hp hq hk hm hu h
  exact (lt_of_not_ge (fun hv => hd.not_gt (secant_decreases hp hk h (high_pair hp hk hq hu h)
    (.inr hv)))).le

end
end FourCycles.SinhPair
