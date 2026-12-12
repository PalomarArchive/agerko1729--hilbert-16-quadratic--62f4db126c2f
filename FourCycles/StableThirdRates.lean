module

public import FourCycles.StableThirdHeight

@[expose] public section

/-! # Pole rates on shifted lines -/

namespace FourCycles.One.Stable.Third
open Set Saddle
noncomputable section
set_option maxHeartbeats 1500000

variable {p : Params} {x y v n : ℝ}

def reduced (a x y : ℝ) := T a x-x/2+5*x/(2*y)

theorem L_pos (p : Params) (hx : x ∈ Ioo 0 p.A) : 0 < L p x := by
  have := hx.1
  have := sub_pos.mpr hx.2
  have := S_pos p hx.1
  unfold L;positivity

theorem R_pos (p : Params) (hp : 0 < p.A) (hy : p.A < y) : 0 < R p y := by
  have := hp.trans hy
  have := sub_pos.mpr hy
  have := S_pos p (hp.trans hy)
  unfold R;positivity

theorem X_pos (hp : 0 < p.A) (hy : p.A < y) : 0 < X p.A y := by
  have := hp.trans hy
  have := sub_pos.mpr hy
  unfold X;positivity

private theorem alternatives (hp : p.saddleRange) (ha : p.A < 2)
    (hx : x ∈ Ioo 0 p.A) (hy : p.A < y) (hy' : 2/3 ≤ y)
    (hv : v ≤ T p.A x)
    (hred : x ≤ 1/2 → 3*x ≤ p.A-x → 2 ≤ y → v ≤ reduced p.A x y) :
    L (base p) x*v ≤ R (base p) y*X p.A y ∨
    height (base p) x*L (base p) x*v ≤ height (base p) y*R (base p) y*X p.A y := by
  obtain ⟨r,hr,hx'⟩ := cube hx
  obtain ⟨s,hs,hsy⟩ := cube ⟨hp.1,hy⟩
  let b := bins p.A r s
  let C := p.A/S (base p) p.A
  have hc : 0 < C := div_pos hp.1 (S_pos _ hp.1)
  have hs' := hs.1
  have hyy := hp.1.trans hy
  have hA : p.A ∈ Ico (2*s^3/3) 2 := ⟨by
    rw [hsy];linarith only [mul_le_mul_of_nonneg_right hy' (by positivity : 0 ≤ s^3)],ha⟩
  have hL := L_pos (base p) hx
  have hU := mul_pos (height_pos (base p) (range hp) hx.1 hx.2.ne) hL
  have l := left_form (s := s) hp.1 hr hx'
  have m := right_form (r := r) hp.1 hs hsy
  change 0 < b.L ∧ T p.A x = b.D/b.L ∧ L (base p) x = C*r^4/b.L ∧
    height (base p) x*L (base p) x = b.U/(4*b.L) at l
  change 0 < b.M ∧ X p.A y = b.H/b.M ∧ R (base p) y = C*s^2/b.M ∧
    height (base p) y*R (base p) y = b.V/(4*b.M) at m
  obtain ⟨hl,ht,hleft,hwu⟩ := l
  obtain ⟨hm,hX,hright,hwv⟩ := m
  rcases le_or_gt (3/5) r with hlr|hlr
  · right
    refine (mul_le_mul_of_nonneg_left hv hU.le).trans ?_
    rw [hwu,ht,hwv,hX]
    have h₁ := large (s := s) ⟨hp.1,ha⟩ ⟨hlr,hr.2⟩
    have h₂ := weight (r := r) hA hs
    change 0 ≤ 28*b.L^2-6*b.D*b.U at h₁
    change 0 ≤ 6*b.V*b.H-28*b.M^2 at h₂
    refine le_trans (b := 7/6) ?_ ?_
    · field_simp;linarith only [h₁]
    field_simp;linarith only [h₂]
  rcases small hA ⟨hr.1,hlr⟩ hs with h₁|⟨hb,h₁⟩
  · left
    refine (mul_le_mul_of_nonneg_left hv hL.le).trans ?_
    rw [hleft,ht,hright,hX]
    change 0 ≤ s^2*b.H*b.L^2-r^4*b.D*b.M^2 at h₁
    field_simp
    linarith only [h₁]
  right
  have hr' : r^3 ≤ 1/4 := (pow_le_pow_left₀ hr.1.le hlr.le 3).trans (by norm_num)
  have hx'' : x ≤ p.A*(1/4) := hx'.le.trans (mul_le_mul_of_nonneg_left hr' hp.1.le)
  rw [hsy] at hb
  have hy'' : 2 ≤ y := le_of_mul_le_mul_right hb (by positivity)
  refine (mul_le_mul_of_nonneg_left (hred (by linarith) (by linarith) hy'') hU.le).trans ?_
  have hh : reduced p.A x y = b.D/b.L-r^3*(p.A-5*s^3)/2 := by
    rw [reduced,ht,hx',hsy]
    field_simp;ring
  rw [hwu,hh,hwv,hX]
  change 0 ≤ 2*(b.V*b.H*b.L^2-b.U*b.M^2*b.D)+b.U*b.M^2*b.L*r^3*(p.A-5*s^3) at h₁
  field_simp
  linarith only [h₁]

theorem rates (hp : p.saddleRange) (hq : 1/3 < p.q) (ha : p.A < 2)
    (hx : x ∈ Ioo 0 p.A) (hy : p.A < y) (hy' : 2/3 ≤ y)
    (hn : n ∈ Ioo 0 1) (hi : n*height p y < height p x)
    (hv : v ≤ T p.A x)
    (hred : x ≤ 1/2 → 3*x ≤ p.A-x → 2 ≤ y → v ≤ reduced p.A x y) :
    n*(L p x*v) < R p y*X p.A y := by
  have hL := L_pos p hx
  have hR := mul_pos (R_pos p hp.1 hy) (X_pos hp.1 hy)
  rcases le_or_gt v 0 with he | he
  · exact (mul_nonpos_of_nonneg_of_nonpos hn.1.le (mul_nonpos_of_nonneg_of_nonpos hL.le he)).trans_lt hR
  have hl := mul_pos hL he
  have hy₀ := hp.1.trans hy
  obtain ⟨hs,ht⟩ := scale_rate p hx.1 hy₀
  rcases alternatives hp ha hx hy hy' hv hred with hh|hh
  · rw [←hs,←ht,mul_assoc,mul_assoc] at hh
    have ha := ratio_anti hq hx.1 hy₀ (hx.2.trans hy)
    have hw := (mul_lt_mul_of_pos_right ha hl).trans_le hh
    exact (mul_lt_of_lt_one_left hl hn.2).trans
      (lt_of_mul_lt_mul_left hw (ratio_pos p hy₀).le)
  obtain ⟨h₁,h₂⟩ := compare_height hp hq hx hy
  rw [←hs,←ht] at hh
  apply lt_of_mul_lt_mul_left (a := height p y) _ (height_pos p hp hy₀ hy.ne').le
  calc
    _ = (n*height p y)*(L p x*v) := by ring
    _ < (height (base p) x*ratio p x)*(L p x*v) :=
      mul_lt_mul_of_pos_right (hi.trans_le h₁) hl
    _ ≤ (height (base p) y*ratio p y)*(R p y*X p.A y) := by simpa only [mul_assoc] using hh
    _ ≤ _ := mul_le_mul_of_nonneg_right h₂ hR.le

end
end FourCycles.One.Stable.Third
