module

public import FourCycles.SinhGrowth

@[expose] public section

/-!
# Supporting lines for the hyperbolic moment estimates (§7.2)

The logarithmic derivative G is extended at zero. Upper and lower
bounds by its tangents suffice for all the weighted comparisons,
including the logarithmic moment at q = 1/2.
-/

namespace FourCycles.SinhPair
open Real Set
noncomputable section

def g (x : ℝ) := H x - x/sinh x^2

theorem one_lt_G {x : ℝ} (hx : 0 < x) : 1 < G x := by
  let f := fun x : ℝ => x*cosh x-sinh x
  have hm : StrictMonoOn f (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (by unfold f; fun_prop)
    rw [interior_Ici]
    intro t ht
    have he : HasDerivAt f (t*sinh t) t := by
      convert! ((hasDerivAt_id t).mul (hasDerivAt_cosh t)).sub (hasDerivAt_sinh t) using 1
      simp only [id_eq]; ring
    rw [he.deriv]
    exact mul_pos ht (sinh_pos_iff.mpr ht)
  have hh := hm (show (0:ℝ) ≤ 0 from le_rfl) hx.le hx
  simp only [f,zero_mul,sinh_zero,sub_zero,sub_pos] at hh
  unfold G H
  rw [← mul_div_assoc,lt_div_iff₀ (sinh_pos_iff.mpr hx),one_mul]
  exact hh

theorem Gd {x : ℝ} (hx : 0 < x) : HasDerivAt G (g x) x := by
  convert! (hasDerivAt_id x).mul (Hd hx) using 1
  simp only [id_eq,g]; ring

theorem g_pos {x : ℝ} (hx : 0 < x) : 0 < g x := by
  obtain ⟨d,hd,he⟩ := G_pos hx
  rwa [(Gd hx).unique he]

theorem g_mono : StrictMonoOn g (Ioi 0) := by
  apply rises
  intro x hx
  have hs := sinh_pos_iff.mpr hx
  have hh := one_lt_G hx
  refine ⟨2*(G x-1)/sinh x^2,by positivity,?_⟩
  convert! (Hd hx).sub ((hasDerivAt_id x).div ((hasDerivAt_sinh x).pow 2) (pow_ne_zero 2 hs.ne')) using 1
  simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,id_eq,G,H]
  field_simp; ring

def a (x j : ℝ) := if j = 0 then 1 else G (j*x)
def ad (x j : ℝ) := x*g (j*x)

variable {x u v z j : ℝ}

theorem a_eq (hj : 0 < j) : a x j = G (j*x) := ite_eq_right hj.ne'

theorem ad_pos (hx : 0 < x) (hj : 0 < j) : 0 < ad x j :=
  mul_pos hx (g_pos (mul_pos hj hx))

theorem ad_mono (hx : 0 < x) : StrictMonoOn (ad x) (Ioi 0) :=
  fun _ hu _ hv huv => mul_lt_mul_of_pos_left (g_mono (mul_pos hu hx) (mul_pos hv hx)
    (mul_lt_mul_of_pos_right huv hx)) hx

theorem a_mono (hx : 0 < x) : StrictMonoOn (a x) (Ici 0) := by
  intro u hu v _ huv
  have hv : 0 < v := lt_of_le_of_lt hu huv
  rw [a_eq hv]
  rcases eq_or_lt_of_le (show 0 ≤ u from hu) with rfl | hu
  · simpa only [a,ite_eq_left] using one_lt_G (mul_pos hv hx)
  rw [a_eq hu]
  exact G_mono (mul_pos hu hx) (mul_pos hv hx) (mul_lt_mul_of_pos_right huv hx)

theorem a_deriv (hx : 0 < x) (hj : 0 < j) : HasDerivAt (a x) (ad x j) j := by
  have he : HasDerivAt (fun t => G (t*x)) (ad x j) j := by
    convert! (Gd (mul_pos hj hx)).comp j ((hasDerivAt_id j).mul_const x) using 1
    unfold ad; ring
  apply he.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hj] with t ht
  exact a_eq ht

theorem a_slope (hx : 0 < x) (hu : 0 < u) (huv : u < v) :
    ∃ t ∈ Ioo u v, a x v - a x u = ad x t*(v-u) := by
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (a x) (ad x) huv
    (fun y hy => (a_deriv hx (hu.trans_le hy.1)).continuousAt.continuousWithinAt)
    (fun y hy => a_deriv hx (hu.trans hy.1))
  exact ⟨t,ht,((eq_div_iff (sub_pos.mpr huv).ne').mp he).symm⟩

theorem a_lower (hx : 0 < x) (hz : 0 < z) (hzu : z ≤ u) (huv : u < v) :
    ad x z*(v-u) < a x v-a x u := by
  obtain ⟨t,ht,he⟩ := a_slope hx (hz.trans_le hzu) huv
  rw [he]
  exact mul_lt_mul_of_pos_right (ad_mono hx hz (hz.trans (hzu.trans_lt ht.1))
    (hzu.trans_lt ht.1)) (sub_pos.mpr huv)

theorem a_lower_le (hx : 0 < x) (hz : 0 < z) (hzu : z ≤ u) (huv : u ≤ v) :
    ad x z*(v-u) ≤ a x v-a x u := by
  rcases huv.eq_or_lt with rfl | huv
  · simp
  exact (a_lower hx hz hzu huv).le

theorem a_upper (hx : 0 < x) (hu : 0 ≤ u) (huv : u ≤ v) (hvz : v ≤ z) :
    a x v-a x u ≤ ad x z*(v-u) := by
  rcases huv.eq_or_lt with rfl | huv
  · simp
  have hv := hu.trans_lt huv
  have hz := hv.trans_le hvz
  rcases hu.eq_or_lt with rfl | hu
  · have hvx := mul_pos hv hx
    have hs := sinh_pos_iff.mpr hvx
    have he : a x v - ad x v*v = (v*x/sinh (v*x))^2 := by
      rw [a_eq hv]
      unfold ad G g; ring
    have hl : v*x/sinh (v*x) ≤ 1 := (div_le_one hs).mpr (self_lt_sinh_iff.mpr hvx).le
    have hg := mul_le_mul_of_nonneg_right ((ad_mono hx).monotoneOn hv hz hvz) hv.le
    rw [show a x 0 = 1 from ite_eq_left rfl,sub_zero]
    nlinarith only [he,hg,hl,div_pos hvx hs]
  obtain ⟨t,ht,he⟩ := a_slope hx hu huv
  rw [he]
  exact mul_le_mul_of_nonneg_right (ad_mono hx (hu.trans ht.1) hz (ht.2.trans_le hvz)).le
    (sub_nonneg.mpr huv.le)

theorem a_support (hx : 0 < x) (hu : 0 ≤ u) (hz : 0 < z) :
    a x z + ad x z*(u-z) ≤ a x u := by
  rcases le_total u z with hu'|hu'
  · linarith only [a_upper hx hu hu' le_rfl]
  · linarith only [a_lower_le hx hz le_rfl hu']

variable {m : ℝ}

def delta (x m : ℝ) := a x (m+2)+a x m-2*a x 1

theorem delta_pos (hx : 0 < x) (hm : 0 < m) : 0 < delta x m := by
  unfold delta
  linarith only [a_support hx hm.le zero_lt_one,
    a_support hx (by positivity : 0 ≤ m+2) zero_lt_one,
    mul_pos (ad_pos hx zero_lt_one) hm]

theorem variation_pos (hx : 0 < x) (hm : 0 < m) :
    2*a x |m-1| < a x (2*m)+a x 2 := by
  have ha : |m-1| < m+1 := by rw [abs_lt]; constructor <;> linarith
  have hv : 0 < m+1 := by positivity
  linarith only [a_support hx (by positivity : 0 ≤ 2*m) hv,
    a_support hx (by norm_num : (0:ℝ) ≤ 2) hv,
    a_mono hx (abs_nonneg (m-1)) hv.le ha]

def test₂ (x m u : ℝ) :=
  2*(a x (m+2)-a x m-u*delta x m)+2*a x |m-1|+a x (2*m)-3*a x 2

def test₁ (x m u : ℝ) :=
  3*(a x (m+2)-a x m-u*delta x m)+2*a x |m-1|+2*a x (2*m)-4*a x 2

theorem test₂_dec (hx : 0 < x) (hm : 0 < m) (hu : u ≤ v) : test₂ x m v ≤ test₂ x m u := by
  unfold test₂
  linarith only [mul_le_mul_of_nonneg_right hu (delta_pos hx hm).le]

theorem test₁_dec (hx : 0 < x) (hm : 0 < m) (hu : u ≤ v) : test₁ x m v ≤ test₁ x m u := by
  unfold test₁
  linarith only [mul_le_mul_of_nonneg_right hu (delta_pos hx hm).le]

theorem test₂_top (hx : 0 < x) (hm : 1 ≤ m) (hm' : m < 2) :
    0 < test₂ x m ((m-1)/(m+1)) := by
  have hh : 0 < m := by linarith
  have hu : 0 ≤ m-1 := sub_nonneg.mpr hm
  have hv : 0 < m+1 := by positivity
  have ht : (0:ℝ) < 2 := by norm_num
  have h₁ := a_lower hx ht le_rfl (show 2 < m+2 by linarith)
  have h₂ := a_lower_le hx ht le_rfl (show 2 ≤ 2*m by linarith)
  have h₃ := a_upper hx zero_le_one hm hm'.le
  have h₄ := a_upper hx hu (show m-1 ≤ m by linarith) hm'.le
  have h₅ := a_upper hx hh.le hm'.le le_rfl
  unfold test₂ delta
  rw [abs_of_nonneg hu]
  field_simp
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hv.le,mul_le_mul_of_nonneg_left h₃ hu,
    mul_le_mul_of_nonneg_left h₄ hv.le,mul_le_mul_of_nonneg_left h₅ hu,
    mul_nonneg hu (ad_pos hx ht).le]

theorem test₂_mid (hx : 0 < x) (hm : 1/2 ≤ m) (hm' : m < 1) :
    0 < test₂ x m 0 := by
  have ht : (0:ℝ) < 2 := by norm_num
  unfold test₂
  rw [abs_of_neg (sub_neg.mpr hm'),neg_sub]
  linarith only [a_lower hx ht le_rfl (show 2 < m+2 by linarith),
    a_upper hx (show 0 ≤ 2*m by linarith) (show 2*m ≤ 2 by linarith) le_rfl,
    a_upper hx (sub_nonneg.mpr hm'.le) (show 1-m ≤ m by linarith) (show m ≤ 2 by linarith)]

theorem test₂_small (hx : 0 < x) (hm : 1/3 ≤ m) (hm' : m < 1/2) :
    0 < test₂ x m (2*m-1) := by
  have ht : (0:ℝ) < 2 := by norm_num
  have hm₀ : 0 ≤ m := by linarith
  have hu : 0 ≤ 1-m := by linarith
  have hv : 0 ≤ 2*m := by linarith
  have h₁ := a_lower hx ht le_rfl (show 2 < m+2 by linarith)
  have h₂ := a_upper hx zero_le_one (show (1:ℝ) ≤ 2 by norm_num) le_rfl
  have h₃ := a_upper hx hv (show 2*m ≤ 1 by linarith) (show (1:ℝ) ≤ 2 by norm_num)
  have h₄ := a_upper hx hu (show 1-m ≤ 2*m by linarith) (show 2*m ≤ 2 by linarith)
  have h₅ := (a_mono hx).monotoneOn hm₀ hu (show m ≤ 1-m by linarith)
  unfold test₂ delta
  rw [abs_of_neg (by linarith : m-1 < 0),neg_sub]
  linarith only [mul_lt_mul_of_pos_left h₁ (show 0 < 1-m by linarith),
    mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 4*m-1 by linarith),
    mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 3-4*m by linarith),
    mul_le_mul_of_nonneg_left h₄ (show 0 ≤ 1-2*m by linarith),
    mul_le_mul_of_nonneg_left h₅ hm₀]

theorem test₁_top (hx : 0 < x) (hm : 1 ≤ m) (hm' : m < 2) :
    0 < test₁ x m (1/3) := by
  have ht : (0:ℝ) < 2 := by norm_num
  have hh : 0 < m := by linarith
  have hu := sub_nonneg.mpr hm
  unfold test₁ delta
  rw [abs_of_nonneg hu]
  linarith only [a_lower hx ht le_rfl (show 2 < m+2 by linarith),
    a_lower_le hx ht le_rfl (show 2 ≤ 2*m by linarith),
    a_upper hx zero_le_one hm hm'.le,a_upper hx hu (show m-1 ≤ m by linarith) hm'.le,
    mul_nonneg hu (ad_pos hx ht).le]

theorem test₁_mid (hx : 0 < x) (hm : 1/2 ≤ m) (hm' : m < 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1/3) (he : (1+3*u)*(2-2*m) ≤ 3*(1-u)*m) :
    0 < test₁ x m u := by
  have ht : (0:ℝ) < 2 := by norm_num
  have hh : 0 < m := by linarith
  have hv : 0 ≤ 1-3*u := by linarith
  have h₁ := a_lower hx ht le_rfl (show 2 < m+2 by linarith)
  have h₂ := a_upper hx (show 0 ≤ 2*m by linarith) (show 2*m ≤ 2 by linarith) le_rfl
  have h₃ := a_upper hx (sub_nonneg.mpr hm'.le) (show 1-m ≤ m by linarith) le_rfl
  have h₄ := a_lower_le hx hh le_rfl (show m ≤ 2*m by linarith)
  have h₅ := a_lower_le hx hh le_rfl hm'.le
  have h₆ := (ad_mono hx).monotoneOn hh ht (show m ≤ 2 by linarith)
  unfold test₁ delta
  rw [abs_of_neg (sub_neg.mpr hm'),neg_sub]
  linarith only [mul_lt_mul_of_pos_left h₁ (show 0 < 1-u by linarith),
    mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 1+3*u by linarith),h₃,
    mul_le_mul_of_nonneg_left h₄ hv,mul_le_mul_of_nonneg_left h₅ hu,
    mul_le_mul_of_nonneg_left h₆ (sub_nonneg.mpr he),
    mul_nonneg (mul_nonneg hh.le hv) (ad_pos hx hh).le]

theorem test₁_half (hx : 0 < x) (hm : 2/5 ≤ m) (hm' : m < 1/2) :
    0 < test₁ x m 0 := by
  have ht : (0:ℝ) < 2 := by norm_num
  have hh : 0 ≤ m := by linarith
  have hu : 0 ≤ 2*m := by linarith
  unfold test₁
  rw [abs_of_neg (by linarith : m-1 < 0),neg_sub]
  linarith only [a_lower hx ht le_rfl (show 2 < m+2 by linarith),
    a_upper hx hu (show 2*m ≤ 2 by linarith) le_rfl,
    (a_mono hx).monotoneOn hh hu (show m ≤ 2*m by linarith),
    (a_mono hx).monotoneOn hh (show 0 ≤ 1-m by linarith) (show m ≤ 1-m by linarith),
    mul_nonneg (show 0 ≤ 5*m-2 by linarith) (ad_pos hx ht).le]

theorem test₁_small (hx : 0 < x) (hm : 1/3 ≤ m) (hm' : m < 2/5) :
    0 < test₁ x m (-1/9) := by
  have ht : (0:ℝ) < 2 := by norm_num
  have hh : 0 ≤ m := by linarith
  have hu : 0 ≤ 1-m := by linarith
  have hv : 0 ≤ 2*m := by linarith
  unfold test₁ delta
  rw [abs_of_neg (by linarith : m-1 < 0),neg_sub]
  linarith only [a_lower hx ht le_rfl (show 2 < m+2 by linarith),
    a_upper hx zero_le_one (show (1:ℝ) ≤ 2 by norm_num) le_rfl,
    a_upper hx hv (show 2*m ≤ 1 by linarith) (show (1:ℝ) ≤ 2 by norm_num),
    (a_mono hx).monotoneOn hu hv (show 1-m ≤ 2*m by linarith),
    (a_mono hx).monotoneOn hh hu (show m ≤ 1-m by linarith),
    mul_nonneg (show 0 ≤ 3*m-1 by linarith) (ad_pos hx ht).le]

def angle (x : ℝ) := sinh x / cosh x

theorem angle_pos (hx : 0 < x) : 0 < angle x := div_pos (sinh_pos_iff.mpr hx) (cosh_pos _)

theorem angle_lt_one (x : ℝ) : angle x < 1 := by
  rw [angle,div_lt_one (cosh_pos _),cosh_eq,sinh_eq]
  linarith only [exp_pos (-x)]

theorem angle_G (hx : 0 < x) : angle x*G x = x := by
  have hs := sinh_pos_iff.mpr hx
  have hc := cosh_pos x
  unfold angle G H
  field_simp

theorem angle_double (hx : 0 < x) (hm : 0 < m) :
    a x (2*m)-a x m = angle (m*x)*(m*x) := by
  rw [a_eq (mul_pos (by norm_num) hm),a_eq hm,mul_assoc,double_G (mul_pos hm hx)]
  unfold angle; ring

/-- A common lower bound suffices for both moment tests at small m. -/
theorem test_tail (hx : 0 < x) (hm : 0 < m) (hm' : m < 1) :
    0 < test₂ x m ((angle (m*x)-1)/2) ∧ 0 < test₁ x m ((angle (m*x)-1)/3) := by
  let r := angle (m*x)
  let s := angle x
  let L := 2*a x 1-a x 2
  let d := a x (m+2)-a x 2
  have ht : (0:ℝ) < 2 := by norm_num
  have hr : 0 < r := angle_pos (mul_pos hm hx)
  have hs : 0 < s := angle_pos hx
  have hr' : 0 < 1-r := sub_pos.mpr (angle_lt_one _)
  have hs' : 0 < 1-s := sub_pos.mpr (angle_lt_one _)
  have hR : r*a x m = m*x := by rw [a_eq hm]; exact angle_G (mul_pos hm hx)
  have hS : s*a x 1 = x := by rw [a_eq zero_lt_one,one_mul]; exact angle_G hx
  have hd := a_lower hx ht le_rfl (show 2 < m+2 by linarith)
  have hu : a x 1-a x (1-m) < d := by
    unfold d
    linarith only [hd,a_upper hx (sub_nonneg.mpr hm'.le) (show 1-m ≤ 1 by linarith)
      (show (1:ℝ) ≤ 2 by norm_num)]
  have h₂ : a x 2-a x 1 = s*x := by simpa only [one_mul,mul_one] using angle_double hx zero_lt_one
  have h₃ : m*(s*x) < d := by
    rw [← h₂]
    unfold d
    linarith only [hd,mul_le_mul_of_nonneg_left
      (a_upper hx zero_le_one (show (1:ℝ) ≤ 2 by norm_num) le_rfl) hm.le]
  have h₄ : a x m*(1-s) ≤ L := by
    unfold L
    linarith only [h₂,hS,mul_pos hs' hx,mul_le_mul_of_nonneg_right
      (a_mono hx hm.le (show (0:ℝ) ≤ 1 by norm_num) hm').le hs'.le]
  have hL : 0 ≤ L := by
    have hv : 0 < a x m := by rw [a_eq hm]; linarith only [one_lt_G (mul_pos hm hx)]
    exact (mul_pos hv hs').le.trans h₄
  have h₅ : r*(a x m-L) < d := by
    have hh : r*a x m*s=m*x*s := by rw [hR]
    linarith only [hh,h₃,mul_le_mul_of_nonneg_left h₄ hr.le]
  have h₆ : a x (2*m)-a x m = r^2*a x m := by
    rw [angle_double hx hm,pow_two,mul_assoc,hR]
  have h₇ := mul_lt_mul_of_pos_left h₅ hr'
  have h₈ := mul_nonneg (sq_nonneg r) hL
  unfold d L at h₇
  unfold L at h₈
  unfold d at hu
  change 0 < test₂ x m ((r-1)/2) ∧ 0 < test₁ x m ((r-1)/3)
  have ha : 0 < test₂ x m ((r-1)/2) := by
    unfold test₂ delta
    rw [abs_of_neg (sub_neg.mpr hm'),neg_sub]
    linarith only [hu,h₆,h₇,h₈]
  refine ⟨ha,?_⟩
  unfold test₁
  unfold test₂ at ha
  linarith only [ha,a_mono hx hm.le (show 0 ≤ 2*m by linarith) (show m < 2*m by linarith),
    a_mono hx ht.le (show 0 ≤ m+2 by linarith) (show 2 < m+2 by linarith)]

end
end FourCycles.SinhPair
