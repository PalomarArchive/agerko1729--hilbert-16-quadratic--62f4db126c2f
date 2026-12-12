module

public import FourCycles.Frequency

@[expose] public section

/-!
# Algebraic bounds on the two logarithmic moment derivatives (§7.2)

The small-radius estimate follows from the restriction on the
damping product. A slightly sharper rational bound on A makes
the common lower estimate in `test_tail` sufficient for Ew.
-/

namespace FourCycles.SinhPair
noncomputable section
variable {x m M r s A : ℝ}

def zmax (m r : ℝ) := m+(1-m)*r
def numerator (m r : ℝ) := (zmax m r)^2 + 2*zmax m r+r^2
def coefficient (m A : ℝ) := 4*A/(m*(m+2)*(1-A)^2)

theorem zmax_nonneg (hm : 0 ≤ m) (hm' : m ≤ 1) (hr : 0 ≤ r) : 0 ≤ zmax m r := by
  unfold zmax; positivity

theorem numerator_nonneg (hm : 0 ≤ m) (hm' : m ≤ 1) (hr : 0 ≤ r) :
    0 ≤ numerator m r := by
  have := zmax_nonneg hm hm' hr
  unfold numerator; positivity

theorem numerator_mono (hm : 0 ≤ m) (hM : m ≤ M) (hM' : M ≤ 1)
    (hr : 0 ≤ r) (hs : r ≤ s) (hs' : s ≤ 1) : numerator m r ≤ numerator M s := by
  have he : zmax m r ≤ zmax M s := by
    unfold zmax
    linarith only [mul_nonneg (sub_nonneg.mpr hM) (sub_nonneg.mpr (hs.trans hs')),
      mul_nonneg (sub_nonneg.mpr hM') (sub_nonneg.mpr hs)]
  have hz := zmax_nonneg hm (hM.trans hM') hr
  unfold numerator
  linarith only [he,pow_le_pow_left₀ hz he 2,pow_le_pow_left₀ hr hs 2]

theorem denominator_anti {d : ℝ} (hd : 1/2 ≤ d) (hm : 0 ≤ m) (hM : m ≤ M)
    (hM' : d*M ≤ 1) : (M+2)*(1-d*M)^2 ≤ (m+2)*(1-d*m)^2 := by
  have hd' : 0 < d := by linarith
  have hm' : 0 ≤ M := hm.trans hM
  have he : (M+2)*(1-d*M) ≤ (m+2)*(1-d*m) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hM) (show 0 ≤ 2*d-1 by linarith),
      mul_nonneg hd'.le (sub_nonneg.mpr (pow_le_pow_left₀ hm hM 2))]
  have hf : 1-d*M ≤ 1-d*m := sub_le_sub_left (mul_le_mul_of_nonneg_left hM hd'.le) _
  have hg := (sub_nonneg.mpr hM').trans hf
  linarith only [mul_le_mul he hf (sub_nonneg.mpr hM') (show 0 ≤ (m+2)*(1-d*m) by positivity)]

structure Suppression (m A r e : ℝ) : Prop where
  pos : 0 < e
  bound : 1-r^2 ≤ e^2*(1-r^2+coefficient m A*numerator m r)

theorem Suppression.solve {e u K : ℝ} (h : Suppression m A r e)
    (hm : 0 ≤ m) (hM : m ≤ M) (hM' : M ≤ 1)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < 1)
    (hK : coefficient m A ≤ K) (hK' : 0 ≤ K) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (he : u^2*(K*numerator M s) ≤ (1-u^2)*(1-s^2)) : u ≤ e := by
  have h₁ := mul_le_mul hK (numerator_mono hm hM hM' hr hrs hs.le)
    (numerator_nonneg hm (hM.trans hM') hr) hK'
  have h₂ : 1-s^2 ≤ 1-r^2 := sub_le_sub_left (pow_le_pow_left₀ hr hrs 2) _
  have h₃ : 0 ≤ 1-u^2 := by nlinarith
  have ht : 0 < 1-r^2 := by have := hrs.trans_lt hs; nlinarith
  have hv := pos_of_mul_pos_right (ht.trans_le h.bound) (sq_nonneg e)
  have hw : u^2*(1-r^2+coefficient m A*numerator m r) ≤ 1-r^2 := by
    linarith only [he,mul_le_mul_of_nonneg_left h₁ (sq_nonneg u),mul_le_mul_of_nonneg_left h₂ h₃]
  have hh := le_of_mul_le_mul_right (hw.trans h.bound) hv
  nlinarith only [hh,h.pos]

theorem tail₂ (hm : 0 < m) (hm' : m < 1/2) (hA : 0 < A) (hA' : A ≤ m)
    {e : ℝ} (h : Suppression m A r e) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < 1)
    (hcase : m ≤ 1/3 ∨ 4*m-1 ≤ s) : (1-s)/2 ≤ e := by
  have hs' := hr.trans hrs
  have H {M : ℝ} (hmM : m ≤ M) (hM : M < 1)
      (hP : 4*(1-s)*numerator M s ≤ (4-(1-s)^2)*(1+s)*(M+2)*(1-M)^2) :
      (1-s)/2 ≤ e := by
    have hA₁ := hA'.trans_lt (hmM.trans_lt hM)
    have hM' := hm.trans_le hmM
    let K := 4/((M+2)*(1-M)^2)
    have hK : coefficient m A ≤ K := by
      have hu := denominator_anti (by norm_num : (1:ℝ)/2 ≤ 1) hm.le hmM (by simpa using hM.le)
      simp only [one_mul] at hu
      have hv := pow_le_pow_left₀ (show 0 ≤ 1-m by linarith) (sub_le_sub_left hA' 1) 2
      unfold coefficient K
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hu hA.le,
        mul_le_mul_of_nonneg_right hA' (show 0 ≤ (m+2)*(1-m)^2 by positivity),
        mul_le_mul_of_nonneg_left hv (show 0 ≤ m*(m+2) by positivity)]
    apply h.solve hm.le hmM hM.le hr hrs hs hK (by unfold K; positivity) (by linarith) (by linarith)
    unfold K
    have ht := sub_pos.mpr hM
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hP (sub_nonneg.mpr hs.le)]
  rcases hcase with hlo | hhi
  · apply H hlo (by norm_num)
    unfold numerator zmax
    linarith only [hs',sq_nonneg s,pow_nonneg hs' 3]
  apply H (by linarith : m ≤ (1+s)/4) (by linarith)
  unfold numerator zmax
  linarith only [sq_nonneg (153*s-113),pow_nonneg hs' 3,pow_nonneg hs' 5,
    mul_nonneg (pow_nonneg hs' 3) (sub_nonneg.mpr hs.le),
    mul_nonneg (pow_nonneg hs' 5) (sub_nonneg.mpr hs.le)]

structure Narrow (m A : ℝ) : Prop where
  m_pos : 0 < m
  m_lt : m < 2
  pos : 0 < A
  radius : A*(3+m) < 2*(1+2*m)
  product : (A-m)*(1+2*m)^2 < m*(1+2*m-A)^2

namespace Narrow
variable (h : Narrow m A)
include h

theorem radius_lt : A < 1+2*m := by
  linarith only [h.radius,h.pos,mul_pos h.pos h.m_pos]

theorem below_two : A < 2*m := by
  have ht := h.m_pos
  have hu := pow_le_pow_left₀ (sub_nonneg.mpr h.radius_lt.le) (show 1+2*m-A ≤ 1+2*m by
    linarith only [h.pos]) 2
  have hv := (h.product).trans_le (mul_le_mul_of_nonneg_left hu ht.le)
  linarith only [lt_of_mul_lt_mul_right hv (sq_nonneg (1+2*m))]

theorem middle (hm : 1/3 ≤ m) : A < 3/2*m := by
  by_contra! ha
  have ht := h.m_pos
  have hu := pow_le_pow_left₀ (sub_nonneg.mpr h.radius_lt.le)
    (show 1+2*m-A ≤ 7/10*(1+2*m) by linarith) 2
  linarith only [h.product,mul_le_mul_of_nonneg_left hu ht.le,
    mul_le_mul_of_nonneg_right ha (sq_nonneg (1+2*m)),
    mul_nonneg ht.le (sq_nonneg (1+2*m))]

theorem small (hm : m ≤ 1/3) : A*(1+51/50*m) < 2*m := by
  by_contra! ha
  have ht := h.m_pos
  have hv : 0 < 1+51/50*m := by positivity
  have hu := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr h.radius_lt.le) hv.le)
    (show (1+2*m-A)*(1+51/50*m) ≤ 1+51/50*m*(1+2*m) by linarith only [ha]) 2
  have hl : 51/50*(1+2*m)+(51/50)^2*m*(1+2*m)^2 ≤ 2*(1+m) := by
    linarith only [hm,pow_le_pow_left₀ ht.le hm 2,pow_le_pow_left₀ ht.le hm 3]
  linarith only [mul_lt_mul_of_pos_right h.product (sq_pos_of_pos hv),
    mul_le_mul_of_nonneg_left hu ht.le,
    mul_le_mul_of_nonneg_right ha (mul_nonneg hv.le (sq_nonneg (1+2*m))),
    mul_le_mul_of_nonneg_left hl (sq_nonneg m)]

theorem coeff_small (hm : m ≤ 1/3) : coefficient m A ≤ 51/5 := by
  have ht := h.m_pos
  have ha := h.small hm
  have hu := h.below_two
  have hA : A < 1 := by linarith
  have hv : 0 < 1+51/50*m := by positivity
  have hh : 8*(1+51/50*m) ≤ 51/5*((m+2)*(1-49/50*m)^2) := by
    linarith only [hm,denominator_anti (show (1:ℝ)/2 ≤ 49/50 by norm_num)
      ht.le hm (by norm_num)]
  have hw := pow_le_pow_left₀ (show 0 ≤ 1-49/50*m by linarith)
    (show 1-49/50*m ≤ (1-A)*(1+51/50*m) by linarith only [ha]) 2
  rw [coefficient,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hv)
  linarith only [mul_le_mul_of_nonneg_right ha.le hv.le,
    mul_le_mul_of_nonneg_left hw (show 0 ≤ m*(m+2) by positivity),
    mul_le_mul_of_nonneg_left hh ht.le]

theorem coeff_middle (hm : 1/3 ≤ m) (hm' : m ≤ 2/5) : coefficient m A ≤ 225/14 := by
  have ht := h.m_pos
  have ha := h.middle hm
  have hu : 2/5 ≤ 1-A := by linarith
  have hv : A < 1 := by linarith
  have hw : 7/3*(2/5)^2 ≤ (m+2)*(1-A)^2 := by
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by norm_num) hu 2)
      (by norm_num) (by linarith)
  rw [coefficient,div_le_iff₀ (by positivity)]
  linarith only [ha,mul_le_mul_of_nonneg_left hw ht.le]

end Narrow

theorem tail₁ (hm : m < 2/5) (hA : Narrow m A) {e : ℝ} (h : Suppression m A r e)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < 1) (hcase : m ≤ 1/3 ∨ 2/3 ≤ s) :
    (1-s)/3 ≤ e := by
  have hs' := hr.trans hrs
  have H {M K : ℝ} (hmM : m ≤ M) (hM : M ≤ 1)
      (hK : coefficient m A ≤ K) (hK' : 0 ≤ K)
      (hP : K*(1-s)*numerator M s ≤ (9-(1-s)^2)*(1+s)) :
      (1-s)/3 ≤ e := by
    apply h.solve hA.m_pos.le hmM hM hr hrs hs hK hK' (by linarith) (by linarith)
    linarith only [mul_le_mul_of_nonneg_left hP (sub_nonneg.mpr hs.le)]
  rcases le_or_gt m (1/3) with hlo | hhi
  · apply H hlo (by norm_num) (hA.coeff_small hlo) (by norm_num)
    unfold numerator zmax
    linarith only [sq_nonneg (1-3*s),sq_nonneg s,pow_nonneg hs' 3,hs']
  have hlow := hcase.resolve_left hhi.not_ge
  apply H hm.le (by norm_num) (hA.coeff_middle hhi.le hm.le) (by norm_num)
  unfold numerator zmax
  linarith only [hlow,sq_nonneg (s-2/3),pow_nonneg (sub_nonneg.mpr hlow) 3]

theorem positive₂_small (hx : 0 < x) (hm : 0 < m) (hm' : m < 1/2)
    (hA : 0 < A) (hA' : A ≤ m) {u : ℝ} (h : Suppression m A (angle (m*x)) (-u)) :
    0 < test₂ x m u := by
  have hr := (angle_pos (mul_pos hm hx)).le
  have hr' := angle_lt_one (m*x)
  by_cases he : m ≤ 1/3 ∨ 4*m-1 ≤ angle (m*x)
  · have h₁ := tail₂ hm hm' hA hA' h hr le_rfl hr' he
    exact (test_tail hx hm (by linarith)).1.trans_le (test₂_dec hx hm (by linarith))
  rw [not_or,not_le,not_le] at he
  have h₁ := tail₂ hm hm' hA hA' h hr he.2.le (by linarith) (.inr le_rfl)
  exact (test₂_small hx he.1.le hm').trans_le (test₂_dec hx hm (by linarith))

theorem positive₁_small (hx : 0 < x) (hm' : m < 2/5) (hA : Narrow m A)
    {u : ℝ} (h : Suppression m A (angle (m*x)) (-u)) : 0 < test₁ x m u := by
  have hm := hA.m_pos
  have hr := (angle_pos (mul_pos hm hx)).le
  have hr' := angle_lt_one (m*x)
  by_cases he : m ≤ 1/3 ∨ 2/3 ≤ angle (m*x)
  · have h₁ := tail₁ hm' hA h hr le_rfl hr' he
    exact (test_tail hx hm (by linarith)).2.trans_le (test₁_dec hx hm (by linarith))
  rw [not_or,not_le,not_le] at he
  have h₁ := tail₁ hm' hA h hr he.2.le (by norm_num) (.inr le_rfl)
  exact (test₁_small hx he.1.le hm').trans_le (test₁_dec hx hm (by linarith))

end
end FourCycles.SinhPair
