module

public import FourCycles.WeakShape

@[expose] public section

/-!
# Curvature of the weak-focus deficit powers (Lemma 5.7)

Both sides share a positive lower bound after taking the logarithmic
derivative of the cubic factor. The reciprocal pole correction then
has opposite derivative signs on the two sides.
-/

namespace FourCycles.Saddle.WeakPower
open Set
noncomputable section
variable {p : Params} (w : Shape p)

def η (p : Params) := (1+p.q)/2
def σ := 2*w.c/3
def Z (x : ℝ) := x^2*(w.c-x)*(x-w.b)/(x-p.p)
def g (x : ℝ) := 2/x-1/(w.c-x)
def g' (x : ℝ) := -2/x^2-1/(w.c-x)^2
def r (x : ℝ) := 1/(x-p.p)-1/(x-w.b)
def r' (x : ℝ) := -1/(x-p.p)^2+1/(x-w.b)^2
def D (x : ℝ) := g w x-r w x
def D' (x : ℝ) := g' w x-r' w x
def L (p : Params) (x : ℝ) := 1/(x-p.p)-(2+p.q)/x+(2-p.q)/(1-x)
def K (x : ℝ) := (η p*D w x+L p x)*D w x-D' w x
def P (x : ℝ) := Real.exp (-η p * Real.log (Z w x))

variable {w} (hw : CubicWeak w) {x : ℝ}

/-- Index range for both the weak-focus and strong-source comparisons. -/
def Range (p : Params) := -(1/2) < p.q ∧ p.q < 1/3

theorem range_of_angular (hp : p.angular) : Range p := ⟨by linarith [hp.1],hp.2.1⟩
theorem Range.pos (hp : Range p) : 0 < η p := by unfold η;linarith [hp.1]
theorem Range.le (hp : Range p) : η p ≤ 1-p.q := by unfold η;linarith [hp.2]
theorem Range.lt_one (hp : Range p) : η p < 1 := by unfold η;linarith [hp.2]

theorem eta_pos (hp : p.angular) : 0 < η p := by unfold η; linarith [hp.1]
theorem eta_le (hp : p.angular) : η p ≤ 1-p.q := by unfold η; linarith [hp.2.1]

include hw in
theorem sig_b : σ w < w.b := by unfold σ; linarith [hw.peak]

theorem g_eq (hx : x ∈ Ioo 0 1) :
    g w x = 3*(σ w-x)/(x*(w.c-x)) := by
  have h := (sub_pos.mpr (hx.2.trans_le w.c_ge)).ne'
  have h' := hx.1.ne'
  unfold g σ
  field_simp
  ring

theorem g'_neg (hx : x ∈ Ioo 0 1) : g' w x < 0 := by
  have ha := sq_pos_of_pos hx.1
  have hc := sq_pos_of_pos (sub_pos.mpr (hx.2.trans_le w.c_ge))
  unfold g'
  linarith only [div_neg_of_neg_of_pos (show (-2:ℝ)<0 by norm_num) ha, one_div_pos.mpr hc]

theorem g'_eq (hx : x ∈ Ioo 0 1) (hs : x ≠ σ w) :
    g' w x = g w x * (1/(x-σ w)-1/x+1/(w.c-x)) := by
  have h := (sub_pos.mpr (hx.2.trans_le w.c_ge)).ne'
  have h' := hx.1.ne'
  have ht := sub_ne_zero.mpr hs
  rw [g_eq hx]
  unfold g'
  field_simp
  unfold σ
  ring

private theorem recip {a b : ℝ} (h : a < b) (hb : b < 0) : 1/b < 1/a := by
  have ht := neg_lt_neg (one_div_lt_one_div_of_lt (neg_pos.mpr hb) (neg_lt_neg h))
  simpa only [div_neg,neg_neg] using ht

include hw

theorem signs (hx : x ∈ Ioo 0 1) (hs : x < w.b ∨ p.p < x) :
    0 < Z w x ∧ 0 < r w x := by
  have hc := mul_pos (sq_pos_of_pos hx.1) (sub_pos.mpr (hx.2.trans hw.c))
  unfold Z r
  rcases hs with hl|hr
  · have hb := sub_neg.mpr hl
    have ha := sub_neg.mpr (hl.trans hw.low)
    refine ⟨div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hc hb) ha,?_⟩
    exact sub_pos.mpr (recip (sub_lt_sub_left hw.low _) hb)
  · have ha := sub_pos.mpr hr
    have hb := sub_pos.mpr (hw.low.trans hr)
    exact ⟨div_pos (mul_pos hc hb) ha,sub_pos.mpr (one_div_lt_one_div_of_lt ha
      (sub_lt_sub_left hw.low _))⟩

theorem r'_pos (hx : x < w.b) : 0 < r' w x := by
  have h := sub_pos.mpr hx
  have hh : (x-w.b)^2 < (x-p.p)^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hw.low) (by linarith [hw.low] : 0 < p.p+w.b-2*x)]
  unfold r'
  rw [neg_div]
  linarith only [one_div_lt_one_div_of_lt (sq_pos_of_neg (sub_neg.mpr hx)) hh]

theorem r'_neg (hx : p.p < x) : r' w x < 0 := by
  have h := sub_pos.mpr hx
  have hh : (x-p.p)^2 < (x-w.b)^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hw.low) (by linarith [hw.low] : 0 < 2*x-p.p-w.b)]
  unfold r'
  rw [neg_div]
  linarith only [one_div_lt_one_div_of_lt (sq_pos_of_pos h) hh]

theorem core_range (hp : Range p) (hx : x ∈ Ioo 0 1) (hs : x < σ w ∨ p.p < x) :
    0 < η p*D w x+L p x-(1/(x-σ w)-1/x+1/(w.c-x)) := by
  have hb := sig_b hw
  have hR := (signs hw hx (hs.imp_left (·.trans hb))).2
  have ht : 1/(x-σ w) < 1/(x-w.b) := by
    rcases hs with hs|hs
    · exact recip (sub_lt_sub_left hb _) (sub_neg.mpr hs)
    · exact one_div_lt_one_div_of_lt (sub_pos.mpr (hw.low.trans hs)) (sub_lt_sub_left hb _)
  have hd : (1+η p)/(w.c-x) < (2-p.q)/(1-x) :=
    (div_lt_div_of_pos_left (by linarith [hp.pos]) (sub_pos.mpr hx.2)
      (sub_lt_sub_right hw.c x)).trans_le
      (div_le_div_of_nonneg_right (by linarith [hp.le]) (sub_nonneg.mpr hx.2.le))
  have ha := mul_pos (by linarith [hp.lt_one] : 0 < 1-η p) hR
  have he : η p*D w x+L p x-(1/(x-σ w)-1/x+1/(w.c-x)) =
      (1-η p)*r w x + (1/(x-w.b)-1/(x-σ w)) + ((2-p.q)/(1-x)-(1+η p)/(w.c-x)) := by
    unfold D r g L η
    ring
  rw [he]
  exact add_pos (add_pos ha (sub_pos.mpr ht)) (sub_pos.mpr hd)

theorem core (hp : p.angular) (hx : x ∈ Ioo 0 1) (hs : x < σ w ∨ p.p < x) :
    0 < η p*D w x+L p x-(1/(x-σ w)-1/x+1/(w.c-x)) :=
  core_range hw (range_of_angular hp) hx hs

omit hw in
private theorem curvature (hx : x ∈ Ioo 0 1) (hs : x ≠ σ w) :
    K w x = D w x*(η p*D w x+L p x-(1/(x-σ w)-1/x+1/(w.c-x))) +
      r' w x - r w x*(1/(x-σ w)-1/x+1/(w.c-x)) := by
  rw [K,D',g'_eq hx hs]
  unfold D
  ring

theorem outside_range (hp : Range p) (hx : x ∈ Ioo 0 1) (he : p.p < x) :
    D w x < 0 ∧ K w x < 0 := by
  have hs := (sig_b hw).trans (hw.low.trans he)
  have hr := (signs hw hx (.inr he)).2
  have hg : g w x < 0 := by
    rw [g_eq hx]
    exact div_neg_of_neg_of_pos (by linarith) (mul_pos hx.1 (sub_pos.mpr (hx.2.trans hw.c)))
  have hd : D w x < 0 := sub_neg.mpr (hg.trans hr)
  have hb : 0 < 1/(x-σ w)-1/x+1/(w.c-x) := by
    by_contra! hn
    have h := mul_nonneg_of_nonpos_of_nonpos hg.le hn
    rw [←g'_eq hx hs.ne'] at h
    exact (g'_neg hx).not_ge h
  refine ⟨hd,?_⟩
  rw [curvature hx hs.ne']
  exact sub_neg.mpr ((add_neg (mul_neg_of_neg_of_pos hd (core_range hw hp hx (.inr he)))
    (r'_neg hw he)).trans (mul_pos hr hb))

theorem outside (hp : p.angular) (hx : x ∈ Ioo 0 1) (he : p.p < x) :
    D w x < 0 ∧ K w x < 0 :=
  outside_range hw (range_of_angular hp) hx he

theorem inside_range (hp : Range p) (hx : x ∈ Ioo 0 1) (hi : x < w.b) (hd : 0 ≤ D w x) :
    0 < K w x := by
  have hr := (signs hw hx (.inl hi)).2
  have hg : 0 < g w x := hr.trans_le (sub_nonneg.mp hd)
  have hs : x < σ w := by
    rw [g_eq hx,div_pos_iff_of_pos_right (mul_pos hx.1 (sub_pos.mpr (hx.2.trans hw.c)))] at hg
    linarith
  have hb : 1/(x-σ w)-1/x+1/(w.c-x) < 0 := by
    by_contra! hn
    have h := mul_nonneg hg.le hn
    rw [←g'_eq hx hs.ne] at h
    exact (g'_neg hx).not_ge h
  rw [curvature hx hs.ne]
  exact sub_pos.mpr ((mul_neg_of_pos_of_neg hr hb).trans (add_pos_of_nonneg_of_pos
    (mul_nonneg hd (core_range hw hp hx (.inl hs)).le) (r'_pos hw hi)))

theorem inside (hp : p.angular) (hx : x ∈ Ioo 0 1) (hi : x < w.b) (hd : 0 ≤ D w x) :
    0 < K w x :=
  inside_range hw (range_of_angular hp) hx hi hd

omit hw

theorem Zd (hx : x ∈ Ioo 0 1) (hp : x ≠ p.p) (hb : x ≠ w.b) :
    HasDerivAt (Z w) (Z w x*D w x) x := by
  have h := (sub_pos.mpr (hx.2.trans_le w.c_ge)).ne'
  have h' := hx.1.ne'
  have hp' := sub_ne_zero.mpr hp
  have hb' := sub_ne_zero.mpr hb
  have v := hasDerivAt_id x
  convert! (((v.pow 2).mul (v.const_sub w.c)).mul (v.sub_const w.b)).div
    (v.sub_const p.p) hp' using 1
  dsimp [D,Z,g,r]
  field_simp
  ring

theorem Dd (hx : x ∈ Ioo 0 1) (hp : x ≠ p.p) (hb : x ≠ w.b) :
    HasDerivAt (D w) (D' w x) x := by
  have h := (sub_pos.mpr (hx.2.trans_le w.c_ge)).ne'
  have h' := hx.1.ne'
  have hp' := sub_ne_zero.mpr hp
  have hb' := sub_ne_zero.mpr hb
  have v := hasDerivAt_id x
  have u := hasDerivAt_const x (1:ℝ)
  convert! (((hasDerivAt_const x (2:ℝ)).div v h').sub (u.div (v.const_sub w.c) h)).sub
    ((u.div (v.sub_const p.p) hp').sub (u.div (v.sub_const w.b) hb')) using 1
  dsimp [D',g',r']
  ring

include hw in
theorem Pd (hx : x ∈ Ioo 0 1) (hs : x < w.b ∨ p.p < x) :
    HasDerivAt (P w) (-η p*P w x*D w x) x := by
  have hv := (signs hw hx hs).1.ne'
  have ha : x ≠ p.p := hs.elim (fun h => (h.trans hw.low).ne) (·.ne')
  have hb : x ≠ w.b := hs.elim (·.ne) (fun h => (hw.low.trans h).ne')
  convert! (((Zd hx ha hb).log hv).const_mul (-η p)).exp using 1
  unfold P
  field_simp

def B (p : Params) (y : ℝ) := (1+y)^2*heightD p y
def Q (w : Shape p) (y : ℝ) := -η p*P w (z y)*D w (z y)/B p y

variable {y : ℝ}

theorem B_ne (hy : 0 < y) (he : y ≠ p.A) : B p y ≠ 0 :=
  mul_ne_zero (by positivity) (heightD_ne p hy he)

theorem Bd (hA : 0 < p.A) (hy : 0 < y) (he : y ≠ p.A) :
    HasDerivAt (B p) (B p y*L p (z y)/(1+y)^2) y := by
  have ha : z y ≠ p.p := by
    rcases lt_or_gt_of_ne he with h|h
    · exact (z_order hy h).ne
    · exact (z_order hA h).ne'
  have hL : L p (z y) = (1+y)^2*(1/(y-p.A)+3/(1+y)+(p.k-3)/y) := by
    have hn := sub_ne_zero.mpr he
    have hn' := sub_ne_zero.mpr ha
    have hu := sub_pos.mpr (z_mem hy).2
    have hj := (z_mem hy).1
    unfold L
    field_simp
    unfold z Params.p Params.k
    field_simp
    ring
  rw [hL]
  have v := hasDerivAt_id y
  convert! ((v.const_add 1).pow 2).mul
    ((((v.sub_const p.A).mul (v.const_add 1)).mul (S_deriv p hy)).div (v.pow 3)
      (by simpa only [Pi.pow_apply,id_eq] using pow_ne_zero 3 hy.ne')) using 1
  have hn := sub_ne_zero.mpr he
  dsimp [B,heightD,Sd]
  field_simp
  ring

include hw

theorem Qd (hA : 0 < p.A) (hy : 0 < y) (he : y ≠ p.A)
    (hs : z y < w.b ∨ p.p < z y) :
    HasDerivAt (Q w) (η p*P w (z y)*K w (z y)/((1+y)^2*B p y)) y := by
  have hv := B_ne hy he
  have hx := z_mem hy
  have ha : z y ≠ p.p := hs.elim (fun h => (h.trans hw.low).ne) (·.ne')
  have hb : z y ≠ w.b := hs.elim (·.ne) (fun h => (hw.low.trans h).ne')
  convert! ((((Pd hw hx hs).comp y (z_deriv hy)).const_mul (-η p)).mul
    ((Dd hx ha hb).comp y (z_deriv hy))).div (Bd hA hy he) hv using 1
  dsimp [K]
  field_simp
  ring

theorem slope_deficit (hA : 0 < p.A) (hα : p.α = 0) (hy : 0 < y) (he : y ≠ p.A) :
    slope p y = p.γ-p.β/(1+p.A)*Z w (z y) := by
  have ha : z y ≠ p.p := by
    rcases lt_or_gt_of_ne he with h|h
    · exact (z_order hy h).ne
    · exact (z_order hA h).ne'
  have hn := sub_ne_zero.mpr he
  have hn' := sub_ne_zero.mpr ha
  have hu := S_pos p hy
  rw [slope,SinkRange.regularD_eq w hw.level hy,hα,zero_mul,add_zero]
  unfold Shape.UD heightD Z
  field_simp
  unfold z Params.p
  field_simp
  ring

end
end FourCycles.Saddle.WeakPower
