module

public import FourCycles.BelowProjection

@[expose] public section

/-!
# Growth of the regular correction after a negative slope

For v=z−1 positive, the product v B(v) increases after
B becomes nonnegative. Together with the decay of z R(z)
this gives the strict interior secant estimate of §6.3.
-/

open Set Filter
open scoped Topology
namespace FourCycles.DoubleParams.Below
noncomputable section

namespace Regular

def S (α c v : ℝ) := (1+v)^2*(v-c+α/v)
def B (α c v : ℝ) := 3-(2*c-1)/v+α*(v-1)/v^3
def C (α c v : ℝ) := (1+v)^2*B α c v

variable {α c v w : ℝ}

theorem Sd (h : v ≠ 0) : HasDerivAt (S α c) ((1+v)*v*B α c v) v := by
  have hd := hasDerivAt_id' v
  refine (((hd.const_add 1).pow 2).mul ((hd.sub_const c).add ((hasDerivAt_const v α).div hd h))).congr_deriv ?_
  dsimp [B]
  field_simp
  ring

theorem negative (hv : 0 < v) (hs : S α c v < 0) : α < c*v := by
  have h := neg_of_mul_neg_right hs (sq_nonneg (1+v))
  apply (div_lt_iff₀ hv).mp
  linarith only [h,hv]

theorem low (hα : 0 < α) (hc : 1/2 < c) (hv : v < 0) :
    0 < B α c v := by
  have h₁ : 0 < 2*c-1 := by linarith
  have h₂ : v-1 < 0 := by linarith
  unfold B
  have hn := div_neg_of_pos_of_neg h₁ hv
  have hm := div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hα h₂) (Odd.pow_neg (by decide : Odd 3) hv)
  linarith only [hn,hm]

theorem low_inc (hα : 0 < α) (hc : 1/2 < c) (hv : -1 < v) (hw : w < 0) (h : v < w) :
    C α c v < C α c w := by
  have h₁ : 0 < 2*c-1 := by linarith
  have h₂ : 0 < -w := neg_pos.mpr hw
  have h₃ := neg_lt_neg h
  have he (s : ℝ) (hs : s < 0) :
      B α c s = 3+(2*c-1)/(-s)+α/(-s)^2+α/(-s)^3 := by
    unfold B; field_simp [hs.ne]; ring
  have hm : B α c v ≤ B α c w := by
    rw [he _ (h.trans hw),he _ hw]
    gcongr
  exact mul_lt_mul (by nlinarith only [mul_pos (sub_pos.mpr h) (show 0 < 2+v+w by linarith)])
    hm (low hα hc (h.trans hw)) (sq_nonneg _)

theorem small (hα : 0 < α) (hc : 1/2 < c) (hv : 0 < v) (hw : w ≤ 1) (h : v < w) :
    B α c v < B α c w := by
  have h₁ : 0 < 2*c-1 := by linarith
  have h₂ := hv.trans h
  have h₃ : 0 ≤ 1-w := sub_nonneg.mpr hw
  have h₄ := sub_pos.mpr (h.trans_le hw)
  have he : α*(1-w)/w^3 ≤ α*(1-v)/v^3 := by gcongr
  have hd : (2*c-1)/w < (2*c-1)/v := by gcongr
  unfold B
  simp only [div_eq_mul_inv] at *
  linarith only [he,hd]

theorem bound (hv : 1 ≤ v) (ha : α < c*v) (hh : 0 ≤ B α c v) : α < 3*v^2 := by
  have hp := zero_lt_one.trans_le hv
  have hb : 0 ≤ 3*v^3-(2*c-1)*v^2+α*(v-1) := by
    have he : B α c v * v^3 = 3*v^3-(2*c-1)*v^2+α*(v-1) := by unfold B; field_simp
    rw [←he]
    exact mul_nonneg hh (pow_pos hp _).le
  by_contra! hn
  have ht : 3*v < c := by nlinarith only [ha,hn,hp]
  linarith only [hb,mul_nonneg (sub_nonneg.mpr ha.le) (sub_nonneg.mpr hv),
    mul_pos (sub_pos.mpr ht) (show 0 < v*(v+1) by positivity),sq_pos_of_pos hp]

theorem large (hα : 0 < α) (hv : 1 ≤ v) (h : v < w) (ha : α < c*v) (hh : 0 ≤ B α c v) :
    C α c v < C α c w := by
  have h₁ := zero_lt_one.trans_le hv
  have h₂ := h₁.trans h
  have hb : α < 3*v*w := (bound hv ha hh).trans (by nlinarith only [mul_pos h₁ (sub_pos.mpr h)])
  have he : v*B α c v < w*B α c w := by
    have hp : 0 < 3*v^2*w^2+α*(w+v-v*w) := by
      linarith only [mul_pos (sub_pos.mpr hb) (mul_pos h₁ h₂),mul_pos hα (add_pos h₂ h₁)]
    have eq : (w*B α c w-v*B α c v)*(v^2*w^2) = (w-v)*(3*v^2*w^2+α*(w+v-v*w)) := by
      unfold B; field_simp; ring
    apply sub_pos.mp
    exact pos_of_mul_pos_left (eq.symm ▸ mul_pos (sub_pos.mpr h) hp) (by positivity)
  have hs : (1+v)^2/v ≤ (1+w)^2/w := by
    apply (div_le_div_iff₀ h₁ h₂).mpr
    have hz : 1 ≤ v*w := by nlinarith only [mul_le_mul hv (hv.trans h.le) zero_le_one h₁.le]
    linarith only [mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr hz)]
  have hw := (mul_le_mul_of_nonneg_right hs (mul_nonneg h₁.le hh)).trans_lt
    (mul_lt_mul_of_pos_left he (by positivity))
  simpa only [C,←mul_assoc,div_mul_cancel₀ _ h₁.ne',div_mul_cancel₀ _ h₂.ne'] using hw

theorem middle (hα : 0 < α) (hc : 1/2 < c) (hv : 0 < v) (h : v < w)
    (ha : α < c*v) (hh : 0 ≤ B α c v) : C α c v < C α c w := by
  have hsmall (x : ℝ) (hx : v < x) (hu : x ≤ 1) : C α c v < C α c x := by
    have h₁ : (1+v)^2 ≤ (1+x)^2 := by gcongr
    exact (mul_le_mul_of_nonneg_right h₁ hh).trans_lt
      (mul_lt_mul_of_pos_left (small hα hc hv hu hx) (sq_pos_of_pos (by linarith)))
  rcases le_or_gt w 1 with hw | hw
  · exact hsmall _ h hw
  rcases le_or_gt 1 v with hm | hm
  · exact large hα hm h ha hh
  exact (hsmall _ hm le_rfl).trans (large hα le_rfl hw
    (ha.trans (mul_lt_mul_of_pos_left hm (by linarith))) (hh.trans (small hα hc hv le_rfl hm).le))

end Regular

variable (p : DoubleParams) {y t : ℝ}

def RS (c y : ℝ) := a p*Regular.S (-J p) c (z p y-1)
def RC (c y : ℝ) := a p*Regular.C (-J p) c (z p y-1)/(z p y*weight p y)

theorem regular_eq (y : ℝ) : RS p (δ p-1) y = a p*S₀ p (z p y) := by
  unfold RS Regular.S S₀
  rw [show 1-z p y = -(z p y-1) by ring,div_neg,neg_div]
  ring

theorem excess_eq (hp : p.regular) (hv : p.V ≠ 0) (hy : y ≠ 1) (hK : y < p.K) (c : ℝ) :
    p.slope y = p.γ+RS p (δ p-1-c) y+a p*(z p y)^2*(Φ p y-c) := by
  rw [slope_eq p hp hv hy hK]
  unfold RS Regular.S Ψ
  rw [show 1-z p y = -(z p y-1) by ring,div_neg,neg_div]
  ring

theorem zw (hp : p.regular) (hy : y ∈ Ioo 0 p.K) :
    z p y*weight p y = p.S y*(p.K-y)^3/(p.K^2*y^2) := by
  have hk := zero_lt_one.trans hp.1
  have hd : 0 < d p := sub_pos.mpr hp.1
  have h₁ := hy.1
  have h₂ := sub_pos.mpr hy.2
  unfold z weight
  field_simp

namespace Range
variable {p} (s : Range p)
include s

theorem zw_anti : StrictAntiOn (fun y => z p y*weight p y) (Ioo 0 p.K) := by
  intro x hx y hy hxy
  dsimp only
  rw [zw p s.hp hx,zw p s.hp hy]
  have hK := zero_lt_one.trans s.hp.1
  have h₀ := hx.1
  have h₁ := hy.1
  have hs := p.S_pos h₁
  have hh := p.S_pos h₀
  have h₂ := sub_pos.mpr hy.2
  have h₃ := sub_pos.mpr hx.2
  have hv : p.S y < p.S x := Real.rpow_lt_rpow_of_neg h₀ hxy (sub_neg.mpr s.hq)
  gcongr

theorem Rsd (c : ℝ) (hy : y ∈ Ioo 0 p.K) (hn : y ≠ 1) :
    HasDerivAt (RS p c) (-p.Fd y*RC p c y) y := by
  have hv := sub_ne_zero.mpr (z_ne p s.hp.1 hn hy.2)
  have hz := z_pos p s.hp.1 hy
  have hw := wp p s.hp hy
  apply (((Regular.Sd (α := -J p) (c := c) hv).comp y ((zd p hy.2).sub_const 1)).const_mul (a p)).congr_deriv
  rw [height_eq p s.hp hy]
  unfold RC Regular.C
  field_simp
  ring

theorem Rsd_height {r x : ℝ} {G P Q : ℝ → ℝ} {bad : Set ℝ} (e : Profile p r G P Q bad) (c : ℝ) (hx : x ∈ Ioo 0 e.obs.v.h)
    (hy : e.y x ∈ Ioo 0 p.K) (hn : e.y x ≠ 1) :
    HasDerivAt (RS p c ∘ e.y) (RC p c (e.y x)) x := by
  have hv : p.Fd (e.y x) ≠ 0 := by
    rcases lt_or_gt_of_ne hn with hl | hl
    · exact (p.Fd_pos hy.1 (p.A_low s.hp.1 hl)).ne'
    exact (p.Fd_neg hy.1 (p.A_middle ⟨hl,hy.2⟩)).ne
  exact ((s.Rsd c hy hn).comp x (e.pos_d _ hx)).congr_deriv (by field_simp)

theorem rc_inc {c : ℝ} (hy : y ∈ Ioo 0 p.K) (ht : t ∈ Ioo 0 p.K) (h : y < t)
    (h₁ : 0 ≤ Regular.C (-J p) c (z p y-1))
    (h₂ : Regular.C (-J p) c (z p y-1) < Regular.C (-J p) c (z p t-1)) :
    RC p c y < RC p c t := by
  have hv := mul_pos (z_pos p s.hp.1 hy) (wp p s.hp hy)
  have hu := mul_pos (z_pos p s.hp.1 ht) (wp p s.hp ht)
  exact (div_le_div_of_nonneg_left (mul_nonneg s.ap.le h₁) hu (s.zw_anti hy ht h).le).trans_lt
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h₂ s.ap) hu)

theorem low_neg (hj : J p < 0) (hc : 3/2 < δ p) (hy : y ∈ Ioo 0 1) :
    RS p (δ p-1) y < 0 ∧ 0 < RC p (δ p-1) y := by
  have hv := z_low p s.hp.1 hy.2
  have hz := z_pos p s.hp.1 ⟨hy.1,hy.2.trans s.hp.1⟩
  rw [regular_eq]
  constructor
  · exact mul_neg_of_pos_of_neg s.ap (mul_neg_of_pos_of_neg (sq_pos_of_pos hz)
      (add_neg (by linarith) (div_neg_of_neg_of_pos hj (sub_pos.mpr hv))))
  exact div_pos (mul_pos s.ap (mul_pos (sq_pos_of_pos (by linarith))
    (Regular.low (neg_pos.mpr hj) (by linarith) (sub_neg.mpr hv))))
    (mul_pos hz (wp p s.hp ⟨hy.1,hy.2.trans s.hp.1⟩))

theorem low_growth (hj : J p < 0) (hc : 3/2 < δ p) (hy : y ∈ Ioo 0 1) (ht : t ∈ Ioo 0 1) (h : y < t) :
    RC p (δ p-1) y < RC p (δ p-1) t := by
  have hk := ht.2.trans s.hp.1
  have hz := z_pos p s.hp.1 ⟨hy.1,h.trans hk⟩
  have h₁ : 1/2 < δ p-1 := by linarith
  apply s.rc_inc ⟨hy.1,h.trans hk⟩ ⟨ht.1,hk⟩ h
  · exact mul_nonneg (sq_nonneg _) (Regular.low (neg_pos.mpr hj) h₁ (sub_neg.mpr (z_low p s.hp.1 hy.2))).le
  exact Regular.low_inc (neg_pos.mpr hj) h₁ (by linarith) (sub_neg.mpr (z_low p s.hp.1 ht.2))
    (sub_lt_sub_right (z_inc p s.hp.1 h hk) _)

theorem middle_growth {u c : ℝ} (hj : J p < 0) (hc : 1/2 < c)
    (hu : 1 < u) (hh : u < y) (h : y < t) (ht : t < p.K)
    (hr : RS p c u < 0) (hd : 0 < RC p c y) : RC p c y < RC p c t := by
  have hy : y ∈ Ioo 0 p.K := ⟨zero_lt_one.trans (hu.trans hh),h.trans ht⟩
  have hz := z_pos p s.hp.1 hy
  have hw := mul_pos hz (wp p s.hp hy)
  have hv := pos_of_mul_pos_right ((div_pos_iff_of_pos_right hw).mp hd) s.ap.le
  have hm := pos_of_mul_pos_right hv (sq_nonneg (1+(z p y-1)))
  have hk := sub_pos.mpr (z_middle p ⟨hu,hh.trans hy.2⟩)
  have h₁ := sub_lt_sub_right (z_inc p s.hp.1 hh hy.2) 1
  have ha := Regular.negative hk (neg_of_mul_neg_right hr s.ap.le)
  apply s.rc_inc hy ⟨hy.1.trans h,ht⟩ h hv.le
  exact Regular.middle (neg_pos.mpr hj) hc (hk.trans h₁) (sub_lt_sub_right (z_inc p s.hp.1 h ht) _)
    (ha.trans (mul_lt_mul_of_pos_left h₁ (by linarith))) hm.le

end Range
end
end FourCycles.DoubleParams.Below
