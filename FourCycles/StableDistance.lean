module

public import FourCycles.StableRates

@[expose] public section

/-! # The alternatives of a large displacement and a small tilt correction -/

namespace FourCycles.One.Stable
open Set Saddle
noncomputable section
variable {x y : ℝ}

namespace TailRates
variable {m a L R : ℝ} (d : TailRates m a x y L R)
include d

theorem base : 2 < a := (le_max_left 2 m).trans_lt d.radius
theorem sep : m < a := (le_max_right 2 m).trans_lt d.radius
theorem upper : 0 < y := by linarith [d.base,d.outer]
theorem pos : 0 < m := by linarith [d.idx.1]

theorem one : 1 < R := by
  have ht := sub_pos.mpr d.radius
  have hy := d.upper
  exact (lt_add_of_pos_right _ (by positivity)).trans d.lower

theorem small (h : y ≤ 30*a) : L-R < (max 2 m-2)/2 := by
  have he := sub_pos.mpr d.radius
  have ha := d.base
  have hy := d.upper
  have hh : (a-max 2 m)/(8*a) ≤ 15*(a-max 2 m)/(4*y) := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h he.le]
  linarith only [d.shape,d.lower,hh]

theorem ratio : L/R-1 ≤ L-R := by
  rw [sub_le_iff_le_add,div_le_iff₀ (by linarith [d.one])]
  linarith only [mul_pos (sub_pos.mpr d.order) (sub_pos.mpr d.one)]

theorem close (h : y ≤ 30*a) : 2 < m := by
  by_contra! ht
  have he := d.small h
  rw [max_eq_left ht] at he
  linarith only [he,d.order]

theorem very_close (h : y < 4*a) : a < 12/5 := by
  have ha := d.base
  have hz : 0 < a := by linarith
  have hm := d.close (by linarith)
  have hy := d.upper
  have he := sub_pos.mpr d.sep
  have hh : 15*(a-m)/(16*a) < 15*(a-m)/(4*y) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_lt_mul_of_pos_left h he]
  have hv := d.lower.trans (d.order.trans d.shape)
  rw [max_eq_right hm.le] at hv
  have hr := (add_lt_add_right hh 1).trans hv
  field_simp at hr
  linarith only [hr, d.idx.2, mul_lt_mul_of_pos_left d.idx.2 hz]

def factor (m a y : ℝ) := Cert.num m a y*(y+m*a)/y^3

theorem factor_bound {B C E : ℝ} (hB : (a-1)/y ≤ B) (hC : m*a/y^2 ≤ C) (hE : a/y ≤ E) :
    factor m a y ≤ ((15/7+2)*(1+15/7*B)+C)*(1+15/7*E) := by
  have hm := d.pos
  have hy := d.upper
  have ha : 0 < a := by linarith [d.base]
  have he : 0 < a-1 := by linarith [d.base]
  have hb := (div_pos he hy).trans_le hB
  have hc := (div_pos (mul_pos hm ha) (sq_pos_of_pos hy)).trans_le hC
  have hh := (div_pos ha hy).trans_le hE
  have hl := d.idx.2.le
  rw [show factor m a y = ((m+2)*(1+m*((a-1)/y))+m*a/y^2)*(1+m*(a/y)) by
    unfold factor Cert.num;field_simp]
  gcongr

theorem factor_far {n : ℝ} (hn : 0 < n) (h : n*a ≤ y) :
    factor m a y ≤ ((15/7+2)*(1+15/7*(1/n))+1/n^2)*(1+15/7*(1/n)) := by
  have hm := d.pos
  have hy := d.upper
  have ha : 0 < a := by linarith [d.base]
  have he : a/y ≤ 1/n := (div_le_div_iff₀ hy hn).mpr (by linarith only [h])
  have hh : (a-1)/y ≤ 1/n := (div_le_div_of_nonneg_right (by linarith) hy.le).trans he
  have hv : m*a/y^2 ≤ 1/n^2 := calc
    _ ≤ (a/y)^2 := by rw [div_pow];gcongr;linarith only [mul_lt_mul_of_pos_right d.sep ha]
    _ ≤ (1/n)^2 := by gcongr
    _ = _ := by ring
  exact d.factor_bound hh hv he

theorem factor_near (hy : 5 < y) (ha : a < 12/5) : factor m a y < 18 := by
  have hz := d.upper
  have hm := d.pos
  have he : a/y ≤ 12/25 := (div_le_iff₀ hz).mpr (by linarith)
  have hh : (a-1)/y ≤ 7/25 := (div_le_iff₀ hz).mpr (by linarith)
  have hv : m*a/y^2 ≤ (15/7)*(12/125) := by
    rw [div_le_iff₀ (sq_pos_of_pos hz)]
    nlinarith only [mul_lt_mul_of_pos_left ha hm,d.idx.2,hy]
  exact (d.factor_bound hh hv he).trans_lt (by norm_num)

def Wide (m a x y L R : ℝ) : Prop :=
  x < 2/5 ∧ 30*a < y ∧ R < 107/100 ∧ L/R < 2 ∧ max 2 m-2 < L/R-1

theorem split (hmax : 2 < m → 1+2*m < y) :
    Wide m a x y L R ∨ 2 < m ∧ (L/R-1)*factor m a y < 9*(m-2) := by
  have hv : 0 ≤ max 2 m-2 := sub_nonneg.mpr (le_max_left _ _)
  have hr : 0 < R := zero_lt_one.trans d.one
  have hh : 0 < L/R-1 := sub_pos.mpr ((one_lt_div hr).mpr d.order)
  rcases le_or_gt y (30*a) with h | h
  · right
    have hm := d.close h
    have he := d.ratio.trans_lt (d.small h)
    rw [max_eq_right hm.le] at he
    have hu : factor m a y < 18 := by
      rcases le_or_gt (4*a) y with he | he
      · exact (d.factor_far (by norm_num) he).trans_lt (by norm_num)
      exact d.factor_near (by linarith [hmax hm]) (d.very_close he)
    exact ⟨hm, by linarith only [mul_lt_mul_of_pos_left hu hh,he]⟩
  rcases le_or_gt (L/R-1) (max 2 m-2) with le | le
  · right
    have hm : 2 < m := by
      by_contra! hn; rw [max_eq_left hn] at le; linarith
    rw [max_eq_right hm.le] at le
    have hu : factor m a y < 9 := (d.factor_far (by norm_num) h.le).trans_lt (by norm_num)
    exact ⟨hm,by linarith only [mul_lt_mul_of_pos_left hu hh, le]⟩
  left
  have hz := d.uniform
  have hm : max 2 m < 15/7 := max_lt (by norm_num) d.idx.2
  have hl := le.trans_le d.ratio
  have hg : x < 2/5 := lt_of_not_ge (fun hn => by linarith only [d.left hn, hl, hv, d.one])
  have hR : R < 107/100 := by linarith only [hl,hz,hv]
  exact ⟨hg,h,hR,by linarith only [d.ratio,d.one,hz,hm],le⟩

end TailRates

end
end FourCycles.One.Stable
