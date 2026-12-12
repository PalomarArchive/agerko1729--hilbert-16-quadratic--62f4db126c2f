module

public import FourCycles.StableShape
public import FourCycles.StableThirdRates

@[expose] public section

/-! # A uniform deficit correction for both pole-rate bounds (§9) -/

namespace FourCycles.One.Stable.Power
open Set Third
noncomputable section
set_option maxHeartbeats 1300000

def ζ (a b c x : ℝ) := x^2/(1+x)^3*((x-b)*(c-x)/(x-a))
def π (m a x : ℝ) := x^2*(x+m*a)/((x-a)^3*(1+x))

variable {p : Params} {a b c x y n : ℝ}

theorem positive_left (hx : x ∈ Ioo 0 a) (hb : x < b) (hc : x < c) : 0 < ζ a b c x := by
  have := hx.1
  exact mul_pos (by positivity) (div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos
    (sub_neg.mpr hb) (sub_pos.mpr hc)) (sub_neg.mpr hx.2))

theorem positive_right (hx : 0 < x) (ha : a < x) (hb : b < x) (hc : x < c) :
    0 < ζ a b c x := by
  have := sub_pos.mpr ha
  have := sub_pos.mpr hb
  have := sub_pos.mpr hc
  unfold ζ;positivity

theorem past (hx : 0 < x) (ha : a < x) (hb : b < x) (hc : c ≤ x) :
    ζ a b c x ≤ 0 := by
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hb.le) (sub_nonpos.mpr hc)) (sub_nonneg.mpr ha.le))

namespace Range
variable (w : Range p b c)
include w

private theorem corrected (hx : x ∈ Ioo 0 p.A) (hb : x < b) :
    J p.A b c x ≤ T p.A x ∧ J p.A b c x ≤ T p.A x-x/2+5*x/(4*c) := by
  have hc := hb.trans w.bc
  have hbx := sub_pos.mpr hb
  have hcx := sub_pos.mpr hc
  have h₀ := hx.1
  have h₁ := hx.2.ne
  have h₂ := hb.ne
  have h₃ := hc.ne
  have hB := w.bpos
  have hC := hB.trans w.bc
  have he : J p.A b c x = T p.A x-x/(b-x)-x/(c-x) := by
    unfold J Z T
    rw [show x - -1 = 1+x by ring,show p.A-x=-(x-p.A) by ring,
      show b-x=-(x-b) by ring,show c-x=-(x-c) by ring]
    field_simp;ring
  have hz : b*c ≤ 2*(b+c)+5 := by
    have hh := mul_le_mul_of_nonneg_right w.small.le (by positivity : 0 ≤ b+c+2)
    linarith only [hh,w.roots]
  have hd : 1/2-5/(4*c) ≤ 1/b+1/c := by
    field_simp
    by_cases hp : 2 ≤ b
    · linarith only [hz,hp]
    have := mul_le_mul_of_nonneg_right (le_of_not_ge hp) hC.le
    linarith only [this,hB]
  have hh := mul_le_mul_of_nonneg_left hd h₀.le
  have hg := div_le_div_of_nonneg_left h₀.le hbx (sub_le_self b h₀.le)
  have hi := div_le_div_of_nonneg_left h₀.le hcx (sub_le_self c h₀.le)
  rw [he]
  constructor
  · linarith only [div_pos h₀ hbx,div_pos h₀ hcx]
  simp only [div_eq_mul_inv,mul_inv_rev] at hh hg hi ⊢
  linarith only [hh,hg,hi]

theorem pole_rate (hx : x ∈ Ioo 0 p.A) (hb : x < b) (hy : p.A < y)
    (hy' : max b (ξ c) ≤ y) (hc : y ≤ c) (hn : n ∈ Ioo 0 1)
    (hi : n*Saddle.height p y < Saddle.height p x) :
    n*(L p x*J p.A b c x) < Third.R p y*X p.A y := by
  obtain ⟨h₁,h₂⟩ := w.corrected hx hb
  apply Third.rates w.H w.lower w.A hx hy (w.center.le.trans hy') hn hi h₁
  intro _ _ h
  have h₀ := hx.1
  have hy₀ := w.H.1.trans hy
  exact h₂.trans (add_le_add_right (div_le_div_of_nonneg_left (by positivity)
    (by positivity) (by linarith)) _)

private theorem tail_small (hx : x ∈ Ioo 0 p.A) (hb : x < b)
    (ht : x ≤ 1/2) (hu : 3*x ≤ p.A-x) : ζ p.A b c x*(5*x/(4*c)) ≤ 25/108 := by
  have h₀ := hx.1
  have hc := w.bpos.trans w.bc
  have hA := sub_pos.mpr hx.2
  have hb' := sub_pos.mpr hb
  have hc' := sub_pos.mpr (hb.trans w.bc)
  have hx' : x/(1+x) ≤ 1/3 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have h₁ : x^2/(1+x)^3 ≤ (1/3)^2 := by
    calc
      x^2/(1+x)^3 ≤ (x/(1+x))^2 := by field_simp;linarith
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hx' _
  have h₂ : x/(p.A-x) ≤ 1/3 := (div_le_iff₀ hA).mpr (by linarith)
  have h₃ : (b-x)*(c-x)/c ≤ 5 := (div_le_iff₀ hc).mpr
    (mul_le_mul (by linarith [w.small,w.top]) (by linarith) hc'.le (by norm_num))
  calc
    _ = (5/4)*(x^2/(1+x)^3)*(x/(p.A-x))*((b-x)*(c-x)/c) := by
      unfold ζ;rw [show x-p.A=-(p.A-x) by ring];field_simp;ring
    _ ≤ (5/4)*(1/3)^2*(1/3)*5 := by gcongr
    _ = _ := by norm_num

private theorem tail_large (hy : p.A < y) (hc : c ≤ y) (hb : 5 ≤ y) :
    (5/6)^3*(1-c/y)^2 ≤ -ζ p.A b c y := by
  have hy₀ := w.H.1.trans hy
  have hy' : 5/6 ≤ y/(1+y) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hz : 0 ≤ 1-c/y := sub_nonneg.mpr ((div_le_one hy₀).mpr hc)
  have h₁ : 1-c/y ≤ (y-b)/y := by
    rw [sub_div,div_self hy₀.ne']
    exact sub_le_sub_left (div_le_div_of_nonneg_right w.bc.le hy₀.le) _
  have h₂ : 1-c/y ≤ (y-c)/(y-p.A) := by
    calc
      _ = (y-c)/y := by rw [sub_div,div_self hy₀.ne']
      _ ≤ _ := div_le_div_of_nonneg_left (sub_nonneg.mpr hc) (sub_pos.mpr hy) (by linarith [w.H.1])
  have h₃ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5/6) hy' 3
  calc
    _ = (5/6)^3*((1-c/y)*(1-c/y)) := by ring
    _ ≤ (y/(1+y))^3*((y-b)/y*((y-c)/(y-p.A))) :=
      mul_le_mul h₃ (mul_le_mul h₁ h₂ hz (hz.trans h₁)) (by positivity) (by positivity)
    _ = _ := by unfold ζ;field_simp;ring

theorem tail_rate (hx : x ∈ Ioo 0 p.A) (hb : x < b) (hy : p.A < y)
    (hc : c ≤ y) (hn : n ∈ Ioo 0 1) (hi : n*Saddle.height p y < Saddle.height p x) :
    n*(L p x*J p.A b c x)*ζ p.A b c x < Third.R p y*X p.A y*(ζ p.A b c x-ζ p.A b c y) := by
  let u := ζ p.A b c x
  let v := -ζ p.A b c y
  let j := J p.A b c x
  have hy₀ := w.H.1.trans hy
  have hc₀ := w.bpos.trans w.bc
  have hx₀ := hx.1
  have ha := sub_pos.mpr hx.2
  have hu : 0 < u := positive_left hx hb (hb.trans w.bc)
  have hv : 0 ≤ v := neg_nonneg.mpr (past hy₀ hy (w.bc.trans_le hc) hc)
  have huv : 0 < u+v := by positivity
  have hT : 0 < T p.A x := by
    unfold T;have := sub_pos.mpr (hx.2.trans w.A);positivity
  obtain ⟨h₁,h₂⟩ := w.corrected hx hb
  have he : j*u/(u+v) ≤ T p.A x := by
    rw [div_le_iff₀ huv]
    linarith only [mul_le_mul_of_nonneg_right h₁ hu.le,mul_nonneg hT.le hv]
  have hred (h : x ≤ 1/2) (h' : 3*x ≤ p.A-x) (hh : 2 ≤ y) :
      j*u/(u+v) ≤ reduced p.A x y := by
    let d := reduced p.A x y
    let e := (1-c/y)^2
    have hd : 3/4 ≤ d := by
      have : 1 ≤ (2-x)/(1+x) := (le_div_iff₀ (by positivity)).mpr (by linarith)
      unfold d reduced T
      linarith only [this,h,div_pos hx₀ ha,show 0 ≤ 5*x/(2*y) by positivity]
    rcases le_total y 5 with h₅|h₅
    · refine he.trans ?_
      have : x/2 ≤ 5*x/(2*y) := by field_simp;linarith
      unfold reduced;linarith only [this]
    have hdelta : j-d ≤ (5*x/(4*c))*e := by
      have he' : 5*x/(4*c)-5*x/(2*y) ≤ (5*x/(4*c))*e := by
        have heq : 5*x/(4*c)-5*x/(2*y) = (5*x/(4*c))*(1-2*(c/y)) := by field_simp;ring
        rw [heq]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        unfold e;nlinarith only [sq_nonneg (c/y)]
      unfold j d reduced
      linarith only [he',h₂]
    have hmin := w.tail_large hy hc h₅
    have hmax := w.tail_small hx hb h h'
    have hs : 0 ≤ e := sq_nonneg _
    have ht : u*(j-d) ≤ d*v := calc
      _ ≤ u*((5*x/(4*c))*e) := mul_le_mul_of_nonneg_left hdelta hu.le
      _ ≤ 25/108*e := by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right hmax hs
      _ ≤ 3/4*((5/6)^3*e) := by linarith
      _ ≤ _ := mul_le_mul hd hmin (by positivity) (by linarith)
    apply (div_le_iff₀ huv).mpr
    change j*u ≤ d*(u+v)
    linarith only [ht]
  have ht := rates w.H w.lower w.A hx hy (by linarith [w.pos,w.cpos]) hn hi he hred
  have := (div_lt_iff₀ huv).mp (show n*(L p x*j)*u/(u+v) < Third.R p y*X p.A y by
    convert! ht using 1;ring)
  simpa only [u,v,j,sub_eq_add_neg] using this

end Range
end
end FourCycles.One.Stable.Power
