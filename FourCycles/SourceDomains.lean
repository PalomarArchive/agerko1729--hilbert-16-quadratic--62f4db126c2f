module

public import FourCycles.SourceHomogeneous

@[expose] public section

/-! # Pulling the coefficient tests back to the source parameter intervals -/

noncomputable section
open Set
namespace FourCycles.Saddle.SourceChecks
variable {q a y : ℝ}

private theorem small (hq : q ∈ Ioo 0 (1/3)) (ha : a ∈ Ioc 0 1) :
    ∃ h i : ℝ, 0 < h ∧ 0 ≤ i ∧ 3*(1+h)*q = 1 ∧ (1+i)*a = 1 := by
  have hq' := hq.1
  have ha' := ha.1
  refine ⟨1/(3*q)-1,1/a-1,sub_pos.mpr ((lt_div_iff₀ (by positivity)).mpr (by linarith [hq.2])),
    sub_nonneg.mpr ((le_div_iff₀ ha').mpr (by linarith [ha.2])),?_,?_⟩ <;> field_simp <;> ring

private theorem middle (hq : q ∈ Ioo 0 (1/3)) (ha : a ∈ Ioo 1 ((1+q)/(1-q))) :
    ∃ h i : ℝ, 0 < h ∧ 0 ≤ i ∧ 3*(1+h)*q = h ∧
      (3*(1+h)-h)*(1+i)*a = 3*(1+h)-h+(3*(1+h)+h)*i := by
  have hq' := hq.1
  have hk : 0 < 1-q := by linarith [hq.2]
  have hu : 0 < 1-3*q := by linarith [hq.2]
  have ht : 0 < 1+q-(1-q)*a := by linarith only [(lt_div_iff₀ hk).mp ha.2]
  have ha' := sub_pos.mpr ha.1
  refine ⟨3*q/(1-3*q),(1-q)*(a-1)/(1+q-(1-q)*a),by positivity,by positivity,?_,?_⟩ <;> field_simp <;> ring

private theorem lower (hy : y ∈ Ioo 0 a) : ∃ j : ℝ, 0 < j ∧ (1+j)*y = a*j := by
  have h := sub_pos.mpr hy.2
  exact ⟨y/(a-y),div_pos hy.1 h,by field_simp;ring⟩


theorem smallL (hq : q ∈ Ioo 0 (1/3)) (ha : a ∈ Ioc 0 1)
    (hy : y ∈ Ioo 0 a) (r : Row) :
    let d := inputs q a y
    let e := d.params .smallL r
    0 < d.J e ∧ d.H e < 0 ∧ 0 < d.leftA e := by
  obtain ⟨h,i,hh,hi,hQ,hA⟩ := small hq ha
  obtain ⟨j,hj,he⟩ := lower hy
  let d := Inputs.make .smallL h i j
  have hs : Spec d q a y := by
    unfold d Inputs.make
    refine ⟨by dsimp;positivity,by dsimp;positivity,by dsimp;positivity,hQ.symm,hA.symm,?_⟩
    dsimp
    linear_combination -(1+i)*he-j*hA
  obtain ⟨z,hz⟩ := hs.scale .smallL r
  obtain ⟨hJ,hH,hR⟩ := test_smallL r hh.le hi hj
  have := hs.posB
  have := hs.posb
  have := hs.posw
  have := hz.pos
  rw [hs.form_J hz] at hJ
  rw [hs.form_H hz] at hH
  rw [hs.form_leftA hz] at hR
  exact ⟨pos_of_mul_pos_right hJ (by positivity),neg_of_mul_neg_right hH (by positivity),
    pos_of_mul_pos_right hR (by positivity)⟩

theorem midL (hq : q ∈ Ioo 0 (1/3)) (ha : a ∈ Ioo 1 ((1+q)/(1-q)))
    (hy : y ∈ Ioo 0 a) (r : Row) :
    let d := inputs q a y
    let e := d.params .midL r
    0 < d.J e ∧ d.H e < 0 ∧ 0 < d.leftB e := by
  obtain ⟨h,i,hh,hi,hQ,hA⟩ := middle hq ha
  obtain ⟨j,hj,he⟩ := lower hy
  let d := Inputs.make .midL h i j
  have hk : 0 < 3*(1+h)-h := by linarith
  have hs : Spec d q a y := by
    unfold d Inputs.make
    refine ⟨by dsimp;positivity,by dsimp;positivity,by dsimp;positivity,hQ.symm,hA.symm,?_⟩
    dsimp
    linear_combination -((3*(1+h)-h)*(1+i))*he-j*hA
  obtain ⟨z,hz⟩ := hs.scale .midL r
  obtain ⟨hJ,hH,hR⟩ := test_midL r hh.le hi hj
  have := hs.posB
  have := hs.posb
  have := hs.posw
  have := hz.pos
  rw [hs.form_J hz] at hJ
  rw [hs.form_H hz] at hH
  rw [hs.form_leftB hz] at hR
  exact ⟨pos_of_mul_pos_right hJ (by positivity),neg_of_mul_neg_right hH (by positivity),
    pos_of_mul_pos_right hR (by positivity)⟩

theorem smallR (hq : q ∈ Ioo 0 (1/3)) (ha : a ∈ Ioc 0 1)
    (hy : 3-2*q < 2*q*y) (r : Row) :
    let d := inputs q a y
    let e := d.params .smallR r
    0 < d.rightA e := by
  obtain ⟨h,i,hh,hi,hQ,hA⟩ := small hq ha
  let j := 2*y/(9*(1+h)-2)-1
  have hpos : 0 < 9*(1+h)-2 := by linarith
  have hj : 0 < j := by
    unfold j
    rw [sub_pos,lt_div_iff₀ hpos]
    apply (mul_lt_mul_iff_right₀ hq.1).mp
    linarith only [hy,hQ]
  let d := Inputs.make .smallR h i j
  have hs : Spec d q a y := by
    unfold d Inputs.make
    refine ⟨by dsimp;positivity,by dsimp;positivity,by dsimp;positivity,hQ.symm,hA.symm,?_⟩
    dsimp
    unfold j
    linarith only [div_mul_cancel₀ (2*y) hpos.ne']
  obtain ⟨z,hz⟩ := hs.scale .smallR r
  have hR := test_smallR r hh.le hi hj.le
  have := hs.posB
  have := hs.posb
  have := hs.posw
  have := hz.pos
  change 0 < d.rightA (d.params .smallR r) at hR
  rw [hs.form_rightA hz] at hR
  exact pos_of_mul_pos_right hR (by positivity)

theorem midR (hq : q ∈ Ioo 0 (1/3)) (ha : a ∈ Ioo 1 ((1+q)/(1-q)))
    (hy : 2 < y) (r : Row) :
    let d := inputs q a y
    let e := d.params .midR r
    0 < d.rightB e := by
  obtain ⟨h,i,hh,hi,hQ,hA⟩ := middle hq ha
  let j := y-2
  have hj := sub_pos.mpr hy
  let d := Inputs.make .midR h i j
  have hk : 0 < 3*(1+h)-h := by linarith
  have hs : Spec d q a y := by
    unfold d Inputs.make
    refine ⟨by dsimp;positivity,by dsimp;positivity,by dsimp;positivity,hQ.symm,hA.symm,?_⟩
    dsimp
    unfold j;ring
  obtain ⟨z,hz⟩ := hs.scale .midR r
  have hR := test_midR r hh hi hj.le
  have := hs.posB
  have := hs.posb
  have := hs.posw
  have := hz.pos
  change 0 < d.rightB (d.params .midR r) at hR
  rw [hs.form_rightB hz] at hR
  exact pos_of_mul_pos_right hR (by positivity)

end FourCycles.Saddle.SourceChecks
