module

public import FourCycles.SourceHolder

@[expose] public section

/-! # The force slope still falls up to (3-2q)/(2q) when A ≤ 1 -/

namespace FourCycles.Saddle.SourceChecks
open FourCycles.Packing Poly Set

def nearData {R : Type} [Add R] [Mul R] [Sub R]
    [OfNat R 1] [OfNat R 2] [OfNat R 3] [OfNat R 4] (h i j : R) : Inputs R :=
  let B := 3*(1+h)
  ⟨1,B,1,1+i,3*B-2+4*j,2*(1+j)⟩

def nearP : Inputs (Poly 3) := nearData (.var 0) (.var 1) (.var 2)

set_option maxHeartbeats 1000000 in
theorem near_check (r : Row) : Poly.Test 82 (-(nearP.H (nearP.params .smallL r))) := by
  cases r <;> decide +kernel

noncomputable section

theorem real_near (x : Fin 3 → ℝ) : nearP.real x = nearData (x 0) (x 1) (x 2) := by
  simp [nearP,nearData,Inputs.real]

theorem near_sign {q a y : ℝ} (hq : q ∈ Ioo 0 (1/3)) (ha : a ∈ Ioc 0 1)
    (hy : 2 < y) (hbound : 2*q*y ≤ 3-2*q) (r : Row) :
    (inputs q a y).H ((inputs q a y).params .smallL r) ≤ 0 := by
  have hp := hq.1
  have hh' := ha.1
  let h := 1/(3*q)-1
  let i := 1/a-1
  let j := (3-2*q-2*q*y)/(2*q*(y-2))
  have hh : 0 < h := sub_pos.mpr ((lt_div_iff₀ (by positivity)).mpr (by linarith [hq.2]))
  have hi : 0 ≤ i := sub_nonneg.mpr ((le_div_iff₀ hh').mpr (by linarith [ha.2]))
  have hj : 0 ≤ j := div_nonneg (sub_nonneg.mpr hbound) (by positivity)
  let d := nearData h i j
  have hs : Spec d q a y := by
    unfold d nearData
    refine ⟨by dsimp;positivity,by dsimp;positivity,by dsimp;positivity,?_,?_,?_⟩
    · dsimp [h];field_simp;ring
    · dsimp [i];field_simp;ring
    have := sub_pos.mpr hy
    dsimp [h,j];field_simp;ring
  obtain ⟨z,hz⟩ := hs.scale .smallL r
  have hv := sound (near_check r) (nonneg hh.le hi hj)
  simp only [eval_neg,eval_H,real_params,real_near,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,neg_nonneg] at hv
  rw [hs.form_H hz] at hv
  have := hs.posB
  have := hs.posb
  have := hs.posw
  have := hz.pos
  exact nonpos_of_mul_nonpos_right hv (by positivity)

theorem Cone.right_location {q a y : ℝ} {e : Res} (h : Cone q a e) (ha : a ≤ 1) (hy : 2 < y)
    (hx : 0 < X q a y e) : 3-2*q < 2*q*y := by
  have hv : 0 < y := by linarith
  have hd := del_right hv (show a < y by linarith)
  by_contra! hn
  let d := inputs q a y
  obtain ⟨b,c,r,hb,hc,hr,he⟩ := h.sum (y := y) .smallL
  have hh (t : Row) := near_sign h.qpos ⟨h.apos,ha⟩ hy hn t
  have hH : d.H e ≤ 0 := by
    rw [←he,H_lin]
    exact add_nonpos (add_nonpos (mul_nonpos_of_nonneg_of_nonpos hb.le (hh _))
      (mul_nonpos_of_nonneg_of_nonpos hc.le (hh _))) (mul_nonpos_of_nonneg_of_nonpos hr.le (hh _))
  exact hx.not_ge (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (pow_pos hv _).le hH)
    (pow_pos hd _).le)

end
end FourCycles.Saddle.SourceChecks
