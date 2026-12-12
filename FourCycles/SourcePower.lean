module

public import FourCycles.SourceDisplaced
public import FourCycles.WeakLines

@[expose] public section

/-! # The power comparison when the smooth peak lies below the fold (§11.4) -/

noncomputable section
open Set
namespace FourCycles.Saddle.CommonSource
open WeakPower
variable {p : Params} (s : CommonSource p)
include s

theorem weak_range : WeakPower.Range p := ⟨s.h.lo,s.h.hi⟩

theorem weak_shape (hm : matched p) (hl : s.w.b < p.p) : CubicWeak s.w := by
  have hlow : p.pStar < s.w.b := lt_of_not_ge (fun h => (s.peak_above hm (.inr h)).not_ge hl.le)
  have hs : 2*s.w.c < 3*s.w.b := by unfold Shape.c Params.pStar at *;linarith
  exact ⟨s.c,hs,hl,by rw [mul_comm];exact s.level⟩

theorem V_pos (x : ℝ) : 0 < V s.w x := Real.exp_pos _

theorem V_order {x y : ℝ} (hx : 0 < WeakPower.Z s.w (z x)) (hy : 0 < WeakPower.Z s.w (z y))
    (hv : WeakPower.Z s.w (z x) < WeakPower.Z s.w (z y)) : V s.w y < V s.w x := by
  unfold V WeakPower.P
  rw [Real.exp_lt_exp]
  exact mul_lt_mul_of_neg_left (Real.strictMonoOn_log hx hy hv) (neg_neg_of_pos s.weak_range.pos)

theorem after_z (hw : CubicWeak s.w) {x y u v ν : ℝ}
    (hx : 0 < x) (hx' : x < u) (hu : u < p.A) (hv : p.A < v) (hy : v < y) (hν : 0 < ν)
    (hheight : ν*(height p x-height p u) < height p y-height p v)
    (hi : WeakPower.Z s.w (z v) < WeakPower.Z s.w (z u))
    (he : WeakPower.Z s.w (z x) < WeakPower.Z s.w (z y)) :
    s.logZ x < ν*s.logZ y := by
  have hp := s.h.reg
  have hr := s.weak_range
  have hxu := hx.trans hx'
  have hA := hx'.trans hu
  have hhigh := hv.trans hy
  have hv' := hp.1.trans hv
  have hyy := hv'.trans hy
  have hzu : z u < s.w.b := by
    have h := (signs hw (z_mem hv') (.inr (z_order hp.1 hv))).1.trans hi
    have ht := (lt_div_iff_of_neg (sub_neg.mpr (z_order hxu hu))).mp h
    rw [zero_mul] at ht
    exact sub_neg.mp (neg_of_mul_neg_right ht (s.H_pos (z_mem hxu)).le)
  have hl {t : ℝ} (h : t ∈ Icc x u) : valid s.w t :=
    ⟨hx.trans_le h.1,.inl ((z_le (hx.trans_le h.1) h.2).trans_lt hzu)⟩
  have hh {t : ℝ} (h : t ∈ Icc v y) : valid s.w t :=
    ⟨hv'.trans_le h.1,.inr (z_order hp.1 (hv.trans_le h.1))⟩
  have hV {t : ℝ} (h : valid s.w t) : 0 < WeakPower.Z s.w (z t) := (signs hw (z_mem h.1) h.2).1
  have ha := s.V_order (hV (hh (left_mem_Icc.mpr hy.le))) (hV (hl (right_mem_Icc.mpr hx'.le))) hi
  have hb := s.V_order (hV (hl (left_mem_Icc.mpr hx'.le))) (hV (hh (right_mem_Icc.mpr hy.le))) he
  obtain ⟨l,hl',hL⟩ := mean_range hw hp hx' (fun _ h => hl h)
  obtain ⟨r,hr',hR⟩ := mean_range hw hp hy (fun _ h => hh h)
  have hqp := (outerQ_range hw hp.1 hr (hv.trans hr'.1)).1
  have hright := outerAnti_range hw hp.1 hr (hv.trans hr'.1) hhigh hr'.2
  have hdx := sub_pos.mpr ((height_anti p hp) ⟨hx,hA.le⟩ ⟨hxu,hu.le⟩ hx')
  have hdy := sub_pos.mpr ((height_mono p hp) hv.le hhigh.le hy)
  have hqpos : 0 < WeakPower.Q s.w l := by
    apply pos_of_mul_pos_right _ hdx.le
    linarith only [hL,hR,ha,hb,mul_pos hdy hqp]
  have hleft := innerAnti_range hw hp.1 hr hx hl'.1 (hl'.2.trans hu)
    ((z_order (hx.trans hl'.1) hl'.2).trans hzu) hqpos
  have hsep : ν*WeakPower.Q s.w r*V s.w x < WeakPower.Q s.w l*V s.w y := by
    apply (mul_lt_mul_iff_left₀ hdx).mp
    linarith only [mul_lt_mul_of_pos_right hheight (mul_pos hqp (s.V_pos x)),
      congrArg (·*V s.w y) hL,congrArg (·*V s.w x) hR,
      mul_lt_mul_of_pos_right ha (s.V_pos y),mul_lt_mul_of_pos_left hb (s.V_pos v)]
  have hsep' : ν*WeakPower.Q s.w y*V s.w x < WeakPower.Q s.w x*V s.w y := by
    linarith only [hsep,mul_lt_mul_of_pos_right hleft (s.V_pos y),
      mul_lt_mul_of_pos_left hright (mul_pos hν (s.V_pos x))]
  have heq (t : ℝ) : WeakPower.Q s.w t = -WeakPower.η p*V s.w t*s.logZ t := by
    unfold WeakPower.Q V logZ
    ring
  rw [heq,heq] at hsep'
  apply (mul_lt_mul_iff_left₀ (mul_pos (mul_pos hr.pos (s.V_pos x)) (s.V_pos y))).mp
  linarith only [hsep']

end FourCycles.Saddle.CommonSource
