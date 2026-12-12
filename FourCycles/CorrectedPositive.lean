module

public import FourCycles.EqualMean

@[expose] public section

/-!
# Positive exponents, Lemma 7.3

This module treats a negative angular discriminant and a nonnegative
constant term of the corrected quadratic. We compare slopes in the
physical chart using the fractions y/(1+y). For moderate fractions,
interpolate the difference directly in k with the radius ratio fixed.
-/

namespace FourCycles.One
open Set Saddle Excursion
noncomputable section
variable {p : Params}

theorem increasing_J {l n : ℝ} (hk : 0 < p.k) (hl : 0 < l) (hln : l < n) :
    l*J p l < n*J p n := by
  have h₁ := frac_mono hl hln
  have h₂ : S p l < S p n := Real.rpow_lt_rpow hl.le hln hk
  have h := (mul_lt_mul_of_pos_right h₁ (S_pos p hl)).trans
    (mul_lt_mul_of_pos_left h₂ (frac_pos (hl.trans hln)))
  simpa only [frac, J, div_mul_eq_mul_div, mul_div_assoc] using h

theorem offset_sink (hp : p.saddleRange) (hq : 0 < p.q) (hk : 0 < p.k)
    (hc : 1+4*p.k*p.C < 0) (hb : p.A*offset p ≤ residue p)
    (z : Flights p) : p.α ≤ 0 := by
  by_contra! ha
  obtain ⟨l,n,hl,hlA,hAn,he,hw,hJ⟩ := sink_pair hp (by linarith) hk hc ha z
  have hn := hp.1.trans hAn
  have hu := increasing_J hk hl (hlA.trans hAn)
  have hr : 0 < residue p := mul_pos (by linarith [hp.1]) ha
  have hθ := (scale_bounds hp hk hc).1.trans (scale_bounds hp hk hc).2
  have hq₁ : -1 < p.q := by linarith
  rw [force_corrected hp hq₁ hl hlA.ne, force_corrected hp hq₁ hn hAn.ne'] at hw
  rw [height_eq p hq₁.ne'] at he
  rw [show F p l = F p n by linarith only [he]] at hw
  have hL := div_neg_of_pos_of_neg hr (sub_neg.mpr hlA)
  have hN := div_pos hr (sub_pos.mpr hAn)
  unfold corrected at hw
  have ht := mul_lt_mul_of_pos_left hu hθ
  rcases le_or_gt (offset p) 0 with h | h
  · linarith only [hw, ht, mul_le_mul_of_nonpos_left hJ h,
      mul_neg_of_pos_of_neg (J_pos p hl) hL, mul_pos (J_pos p hn) hN]
  have he' : residue p/(l-p.A) < -offset p := by
    rw [div_lt_iff_of_neg (sub_neg.mpr hlA)]
    linarith only [hb,mul_pos hl h]
  linarith only [hw, ht, mul_lt_mul_of_pos_left he' (J_pos p hl),
    mul_pos (J_pos p hn) (add_pos h hN)]

private theorem regular_eq {y : ℝ} (hy : 0 < y) (hne : y ≠ p.A) :
    regularD p y = J p y * ((p.k-frac y)/y * corrected p y - p.θ - residue p/(y-p.A)^2) := by
  unfold regularD Sd Jd poleD J frac corrected offset residue
  field_simp
  unfold Params.k
  ring

def high (p : Params) (y : ℝ) := p.k*frac y*y/(y-p.A)

theorem high_bound (hp : p.saddleRange) (hk : 0 < p.k) (hc : 1+4*p.k*p.C < 0)
    (ha : p.α ≤ 0) (hb : p.A*offset p ≤ residue p)
    {y : ℝ} (hy : 0 < y) (hne : y ≠ p.A) (ht : p.k ≤ frac y) :
    scale p*high p y*heightD p y < regularD p y := by
  have hA := hp.1
  have hr : residue p ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) ha
  have h₁ := frac_pos hy
  have h₂ := frac_lt hy
  have h₃ : offset p ≤ residue p/p.A := (le_div_iff₀ hA).mpr (by linarith only [hb])
  have hs := scale_bounds hp hk hc
  have h₄ : (p.k-frac y)/y ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hy.le
  have hn := sub_ne_zero.mpr hne
  have hbig : 0 ≤ (p.k-frac y)/y*(offset p + residue p/(y-p.A)) - residue p/(y-p.A)^2 := by
    have h := mul_le_mul_of_nonpos_left h₃ h₄
    have hc' : 0 ≤ p.A - (p.k-frac y)*(y-p.A) := by
      have h₁' : 0 ≤ frac y - p.k := by linarith
      have h₂' : 0 ≤ 1+p.k-frac y := by linarith
      linarith only [mul_nonneg h₁' hy.le, mul_nonneg h₂' hA.le]
    have hi : (p.k-frac y)/y*(residue p/p.A + residue p/(y-p.A)) - residue p/(y-p.A)^2 =
        -residue p*(p.A - (p.k-frac y)*(y-p.A))/(p.A*(y-p.A)^2) := by field_simp; ring
    have h' : 0 ≤ -residue p*(p.A - (p.k-frac y)*(y-p.A))/(p.A*(y-p.A)^2) :=
      div_nonneg (mul_nonneg (neg_nonneg.mpr hr) hc') (by positivity)
    linarith only [hi,h,h']
  have hsmall : p.k/frac y ≤ 1+p.k-frac y := by
    rw [div_le_iff₀ h₁]
    linarith only [mul_nonneg (sub_nonneg.mpr h₂.le) (sub_nonneg.mpr ht)]
  have hstrict : scale p*(p.k/frac y) < -p.θ*(1+p.k-frac y) :=
    (mul_le_mul_of_nonneg_left hsmall hs.1.le).trans_lt
      (mul_lt_mul_of_pos_right hs.2 (by linarith))
  rw [regular_eq hy hne, show scale p*high p y*heightD p y = J p y*(scale p*(p.k/frac y)) by
    unfold high heightD J frac; field_simp]
  apply mul_lt_mul_of_pos_left _ (J_pos p hy)
  unfold corrected
  rw [show (p.k-frac y)/y*(offset p-p.θ*y+residue p/(y-p.A))-p.θ =
    (p.k-frac y)/y*(offset p+residue p/(y-p.A))-p.θ*(1+p.k-frac y) by field_simp; ring]
  linarith only [hstrict,hbig]

/-! ## Moderate fractions -/

private def moderate (r T Z k : ℝ) :=
  r*(1+r)*Z*(1-k*T)*(3*Z-2)^2 + (1+r)*T*(1-k*Z)*(3*T-2)^2 -
    4*r*(Z-T)^2*(1-2*k+k*T+k*Z)

private theorem moderate_pos {r T Z k : ℝ} (hr : 0 < r) (hT : 4/9 ≤ T) (hTZ : T < Z)
    (hZ : Z < 1) (hk : 0 < k) (hk' : k < 1) : 0 ≤ moderate r T Z k := by
  have h₀ : 0 ≤ moderate r T Z 0 := by
    have ht : 0 ≤ T-4/9 := by linarith
    have hz : 0 ≤ Z-4/9 := by linarith
    rw [show moderate r T Z 0 = (4/9)*(r*(3*Z-2)+(3*T-2))^2 +
        r*(1+r)*(Z-4/9)*(3*Z-2)^2 + (1+r)*(T-4/9)*(3*T-2)^2 by unfold moderate; ring]
    positivity
  have h₁ : 0 ≤ moderate r T Z 1 := by
    rcases le_or_gt 1 (T+Z) with h | h
    · rw [show moderate r T Z 1 = quartic (1-T) (1-Z) r 0 by unfold moderate quartic; ring]
      exact quartic_zero (by linarith) (by linarith) (by linarith) hr.le
    have ht : 0 < T := by linarith
    have hz : 0 < Z := by linarith
    have ht' : 0 < 1-T := by linarith
    have hz' : 0 < 1-Z := by linarith
    unfold moderate
    simp only [one_mul]
    exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (by linarith)).trans (by positivity))
  rw [show moderate r T Z k = (1-k)*moderate r T Z 0 + k*moderate r T Z 1 by
    unfold moderate; ring]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hk'.le) h₀) (mul_nonneg hk.le h₁)

private def mixed (r T Z k : ℝ) :=
  r*(1+r)*Z^2*(1-k*T) + (1+r)*T*(1-k*Z)*(3*T-2)^2 -
    4*r*(1-T)*(1-k+k*T)*(Z-T)

private theorem mixed_pos {r T Z k : ℝ} (hr : 0 < r) (hT : 4/9 ≤ T) (ht : T ≤ 1)
    (hz : 1 ≤ Z) (hk : 0 < k) (hk' : k*Z ≤ 1) : 0 ≤ mixed r T Z k := by
  have hT' : 0 < T := by linarith
  have htz : 0 ≤ Z-T := by linarith
  have h₀ : 0 ≤ mixed r T Z 0 := by
    have hi : mixed r T Z 0 = r*(Z-2*(1-T))^2 + r^2*Z^2 +
        (1+r)*T*(3*T-2)^2 + 4*r*(1-T)*(2*T-1) := by unfold mixed; ring
    rw [hi]
    have ht' : 0 ≤ 1-T := by linarith
    rcases le_or_gt (1/2) T with h | h
    · have : 0 ≤ 2*T-1 := by linarith
      positivity
    have h₁ : 1/9 ≤ T*(3*T-2)^2 := by
      have hh : 1/4 ≤ (3*T-2)^2 := by nlinarith
      linarith [mul_le_mul hT hh (by norm_num : (0:ℝ) ≤ 1/4) hT'.le]
    have h₂ : 2*r/3 ≤ r^2*Z^2+T*(3*T-2)^2 := by
      linarith only [sq_nonneg (r*Z-1/3), h₁, mul_le_mul_of_nonneg_left hz hr.le]
    have h₃ : -2/3 ≤ 4*(1-T)*(2*T-1) := by
      nlinarith only [hT,h,mul_nonneg ht' (show 0 ≤ 2*T-1+1/9 by linarith)]
    linarith only [h₂, mul_le_mul_of_nonneg_left h₃ hr.le,
      mul_nonneg hr.le (sq_nonneg (Z-2*(1-T))), mul_nonneg (mul_pos hr hT').le (sq_nonneg (3*T-2))]
  have hi : mixed r T Z k = (1-k*Z)*mixed r T Z 0 +
      k*r*(Z-T)*((Z-2*(1-T))^2+r*Z^2) := by unfold mixed; ring
  rw [hi]
  have := sub_nonneg.mpr hk'
  positivity

def target (p : Params) (n : ℝ) := if frac n < p.k then extremal p n else high p n

theorem moderate_bound (hk : 0 < p.k) (hk' : p.k < 1)
    {l n : ℝ} (hl : 0 < l) (hlA : l < p.A) (hAn : p.A < n)
    (ht : 4*p.k/9 ≤ frac l) (ht' : frac l ≤ p.k) :
    extremal p l ≤ target p n := by
  let t := frac l
  let z := frac n
  let r := ratio p l n
  let T := t/p.k
  let Z := z/p.k
  have htz : t < z := frac_mono hl (hlA.trans hAn)
  have hr : 0 < r := div_pos (sub_pos.mpr hlA) (sub_pos.mpr hAn)
  have hn := (hl.trans hlA).trans hAn
  have hT : 4/9 ≤ T := (le_div_iff₀ hk).mpr (by linarith only [ht])
  have hT' : T ≤ 1 := (div_le_one hk).mpr ht'
  have heT : t = p.k*T := (mul_div_cancel₀ _ hk.ne').symm
  have heZ : z = p.k*Z := (mul_div_cancel₀ _ hk.ne').symm
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ (sub_pos.mpr htz)
  apply nonneg_of_mul_nonneg_left _ hr
  rcases lt_or_ge (frac n) p.k with h | h
  · rw [target, ite_eq_left h, extremal_difference hl hlA hAn]
    change 0 ≤ difference p.k r t z
    rw [heT,heZ,show difference p.k r (p.k*T) (p.k*Z) = p.k^3*moderate r T Z p.k by
      unfold difference moderate; ring]
    exact mul_nonneg (by positivity)
      (moderate_pos hr hT (div_lt_div_of_pos_right htz hk) ((div_lt_one hk).mpr h) hk hk')
  rw [target, ite_eq_right h.not_gt]
  have h₁ := (sub_pos.mpr hAn).ne'
  have h₂ := (sub_neg.mpr hlA).ne
  have hR : n/(n-p.A)*(z-t) = (1+r)*z*(1-t) := by
    unfold z t r frac ratio; field_simp; ring
  have hL : l/(l-p.A)*(z-t)*r = -(1+r)*t*(1-z) := by
    unfold z t r frac ratio; field_simp; ring
  have hi : (high p n - extremal p l)*(z-t)*r =
      r*(1+r)*p.k*z^2*(1-t) + (1+r)*t*(1-z)*(3*t-2*p.k)^2 -
        4*r*p.k*(p.k-t)*(1-p.k+t)*(z-t) := by
    unfold high extremal
    linear_combination r*p.k*z*hR - (3*t-2*p.k)^2*hL
  rw [hi, heT, heZ]
  have hz' : p.k*Z ≤ 1 := heZ.symm.le.trans (frac_lt hn).le
  have hu := mul_nonneg (pow_nonneg hk.le 3) (mixed_pos hr hT hT' ((one_le_div hk).mpr h) hk hz')
  unfold mixed at hu
  linarith only [hu]

theorem target_lower (hk : 0 < p.k) (hk' : p.k < 1)
    {n : ℝ} (hA : 0 < p.A) (hAn : p.A < n) : 4*p.k^2/5 ≤ target p n := by
  let z := frac n
  have hn := hA.trans hAn
  have hn' := sub_pos.mpr hAn
  have hr : 1 ≤ n/(n-p.A) := (one_le_div hn').mpr (by linarith)
  unfold target
  split
  · have he : 4*p.k^2/5 ≤ 4*p.k*(p.k-z)*(1-p.k+z)+(3*z-2*p.k)^2 := by
      have hk₁ : 0 < 9-4*p.k := by linarith
      apply sub_nonneg.mp
      apply nonneg_of_mul_nonneg_left _ hk₁
      linarith only [sq_nonneg ((9-4*p.k)*z-4*(2-p.k)*p.k),
        mul_nonneg (sq_nonneg p.k) (sub_nonneg.mpr hk'.le)]
    unfold extremal
    linarith only [he,mul_le_mul_of_nonneg_right hr (sq_nonneg (3*z-2*p.k))]
  · rename_i h
    unfold high
    rw [mul_div_assoc (p.k*frac n)]
    have h₁ := mul_le_mul_of_nonneg_left (le_of_not_gt h) hk.le
    have h₂ := mul_le_mul_of_nonneg_left hr (mul_pos hk (frac_pos hn)).le
    linarith only [h₁,h₂,sq_nonneg p.k]

/-! ## Small inner fraction -/

private def cutPolynomial (k e T : ℝ) :=
  let B := 1+e*k*(1-T)
  let D := B+e
  4*e*B*D^2 + 5*T^2*D^2 - 20*(1+e*k)*(1-T)*
    (T*(1-k)*(2-k)*D^2 + (2-k)*((2+e)*k*T-1)*B*D + (1-k)*(1+e)*(1-k*T)*B^2)

private theorem cut_base {m e : ℝ} (hm : 0 < m) (he : 0 < e) :
    0 < cutPolynomial (m/(1+m)) e (4/9) := by
  have h : 0 < 729*(1+m)^4*cutPolynomial (m/(1+m)) e (4/9) -
      (324*(e+1)*(3*e-2)^2 + 36*m*(1-e)^2*(160+270*e) + 4*m^2*1200*e*(1-e)^2) := by
    unfold cutPolynomial
    dsimp only
    field_simp
    ring_nf
    positivity
  have hh : 0 ≤ 324*(e+1)*(3*e-2)^2 + 36*m*(1-e)^2*(160+270*e) + 4*m^2*1200*e*(1-e)^2 := by
    positivity
  exact pos_of_mul_pos_right (hh.trans_lt (sub_pos.mp h)) (by positivity)

set_option maxHeartbeats 800000 in
private theorem cut_pos {k e T : ℝ} (hk : 0 < k) (hk' : k < 1) (he : 0 < e) (ht : T ≤ 4/9) :
    0 < cutPolynomial k e T := by
  have hk₁ := sub_pos.mpr hk'
  have h := cut_base (div_pos hk hk₁) he
  rw [show (k/(1-k))/(1+k/(1-k)) = k by field_simp; ring] at h
  set w := 4-9*T
  have hw : 0 ≤ w := by unfold w; linarith
  have hi : 0 ≤ cutPolynomial k e ((4-w)/9) - cutPolynomial k e (4/9) -
      (8*k/2187*e^3*w*450*(k-1)^2 + 4*k^2/6561*e^4*w*340*(3*k-2)^2) := by
    unfold cutPolynomial
    dsimp only
    ring_nf
    positivity
  have hs : 0 ≤ 8*k/2187*e^3*w*450*(k-1)^2 + 4*k^2/6561*e^4*w*340*(3*k-2)^2 := by
    positivity
  rw [show (4-w)/9 = T by unfold w; ring] at hi
  exact h.trans_le (sub_nonneg.mp (hs.trans (sub_nonneg.mp hi)))

def innerProbe (p : Params) (x : ℝ) :=
  x + (p.A-x)*x/((p.A-x)*(p.k-frac x)+x)

theorem inner_between {x : ℝ} (hx : 0 < x) (hA : x < p.A) (ht : frac x < p.k) :
    x < innerProbe p x ∧ innerProbe p x < p.A ∧ innerProbe p x < x+x/(p.k-frac x) := by
  have ha := sub_pos.mpr hA
  have hk := sub_pos.mpr ht
  have hd : 0 < (p.A-x)*(p.k-frac x)+x := by positivity
  refine ⟨lt_add_of_pos_right _ (by positivity), ?_, ?_⟩
  · unfold innerProbe
    have h : (p.A-x)*x/((p.A-x)*(p.k-frac x)+x) < p.A-x := by
      rw [div_lt_iff₀ hd]
      linarith only [mul_pos (sq_pos_of_pos ha) hk]
    linarith only [h]
  unfold innerProbe
  apply add_lt_add_right
  rw [div_lt_div_iff₀ hd hk]
  linarith only [sq_pos_of_pos hx]

def phi (p : Params) (y : ℝ) :=
  4*(1+y)*((1-p.k)*(2-p.k) + p.k*(2-p.k)*(p.A-1)/y + p.k*(1-p.k)*p.A/y^2)

theorem phi_eq (hp : p.saddleRange) (hq : 0 < p.q) {y : ℝ} (hy : 0 < y) :
    scale p * phi p y * J p y = -p.γ*F p y := by
  unfold scale phi J F K Params.γ
  field_simp [hp.2.1]
  unfold Params.k
  ring

def low (p : Params) (x : ℝ) :=
  (frac x)^2*x/(p.A-x)*((innerProbe p x-x+phi p (innerProbe p x))*(p.k-frac x)/x-1)

set_option maxHeartbeats 1000000 in
theorem low_bound (hk : 0 < p.k) (hk' : p.k < 1)
    {x : ℝ} (hx : 0 < x) (hA : x < p.A) (ht : frac x ≤ 4*p.k/9) :
    low p x ≤ 4*p.k^2/5 := by
  let v := innerProbe p x
  let T := frac x / p.k
  let e := (p.A-x)/x
  let B := 1+e*p.k*(1-T)
  let D := B+e
  have he : 0 < e := div_pos (sub_pos.mpr hA) hx
  have hT : 0 < T := div_pos (frac_pos hx) hk
  have hT' : T ≤ 4/9 := (div_le_iff₀ hk).mpr (by linarith only [ht])
  have hT₁ : 0 < 1-T := by linarith
  have hB : 0 < B := by unfold B; positivity
  have hD : 0 < D := add_pos hB he
  have hT₂ : frac x = p.k*T := (mul_div_cancel₀ _ hk.ne').symm
  have hT₃ : 0 < 1-p.k*T := by rw [← hT₂]; exact sub_pos.mpr (frac_lt hx)
  have hA' : p.A = x*(1+e) := by unfold e; field_simp; ring
  have hv : v = x*D/B := by
    unfold v innerProbe
    rw [hT₂,hA',show (x*(1+e)-x)*(p.k-p.k*T)+x = x*B by unfold B; ring]
    unfold D; field_simp; ring
  have hx' : x = p.k*T/(1-p.k*T) := by rw [← hT₂]; unfold frac; field_simp; ring
  have hphi : phi p v / x =
      4*(1+e*p.k)/(B*p.k*T^2*D^2) *
        (T*(1-p.k)*(2-p.k)*D^2 + (2-p.k)*((2+e)*p.k*T-1)*B*D +
          (1-p.k)*(1+e)*(1-p.k*T)*B^2) := by
    unfold phi
    rw [hA',hv,hx']
    field_simp
    unfold D B
    ring
  have hi : low p x / p.k^2 = T^2/e*((e/B+phi p v/x)*p.k*(1-T)-1) := by
    unfold low
    change (frac x)^2*x/(p.A-x)*((v-x+phi p v)*(p.k-frac x)/x-1)/p.k^2 = _
    rw [hT₂,hA',show v-x = x*e/B by rw [hv]; unfold D; field_simp; ring,
      show x*(1+e)-x = x*e by ring]
    field_simp
  have hh : (4-5*(low p x / p.k^2))*(e*B*D^2) = cutPolynomial p.k e T := by
    rw [hi,hphi]
    change _ = 4*e*B*D^2 + 5*T^2*D^2 - 20*(1+e*p.k)*(1-T)*
      (T*(1-p.k)*(2-p.k)*D^2 + (2-p.k)*((2+e)*p.k*T-1)*B*D +
        (1-p.k)*(1+e)*(1-p.k*T)*B^2)
    field_simp
    unfold B
    ring
  have hh' := cut_pos hk hk' he hT'
  rw [← hh] at hh'
  have h := pos_of_mul_pos_left hh' (by positivity)
  have h' : low p x / p.k^2 ≤ 4/5 := by linarith only [h]
  linarith only [(div_le_iff₀ (sq_pos_of_pos hk)).mp h']

theorem low_regular (hp : p.saddleRange) (hq : 0 < p.q) (hk : 0 < p.k)
    (hc : 1+4*p.k*p.C < 0)
    {x : ℝ} (hx : 0 < x) (hA : x < p.A) (ht : frac x < p.k) (hw : 0 < W p (innerProbe p x)) :
    scale p*low p x*heightD p x < regularD p x := by
  let v := innerProbe p x
  let L := x/(p.k-frac x)
  have hL : 0 < L := div_pos hx (sub_pos.mpr ht)
  obtain ⟨hxv,hvA,hvL⟩ := inner_between hx hA ht
  have hv := hx.trans hxv
  have hx' := sub_ne_zero.mpr hA.ne
  have ht' := sub_pos.mpr ht
  have hA' := sub_pos.mpr hA
  have hd : 0 < (p.A-x)*(p.k-frac x)+x := by positivity
  have hInv : 1/(v-p.A) = 1/(x-p.A)-L/(x-p.A)^2 := by
    have h : v-p.A = -(p.A-x)^2*(p.k-frac x)/((p.A-x)*(p.k-frac x)+x) := by
      unfold v innerProbe; field_simp; ring
    rw [h]
    unfold L; field_simp; ring
  have eq : regularD p x = J p x/L*(corrected p v-p.θ*(x+L-v)) := by
    rw [regular_eq hx hA.ne]
    unfold corrected
    rw [show residue p/(v-p.A) = residue p*(1/(v-p.A)) by ring,hInv]
    unfold L; field_simp; ring
  have heq : scale p*low p x*heightD p x = J p x/L*
      (-(scale p*phi p v) + scale p*(x+L-v)) := by
    unfold low J heightD L
    field_simp
    unfold frac
    field_simp
    ring
  have hW : -(scale p*phi p v) < corrected p v := by
    rw [force_corrected hp (by linarith) hv hvA.ne] at hw
    have hh := phi_eq hp hq hv
    apply lt_of_mul_lt_mul_right _ (J_pos p hv).le
    linarith only [hh,hw]
  rw [heq,eq]
  apply mul_lt_mul_of_pos_left _ (div_pos (J_pos p hx) hL)
  linarith only [hW, mul_lt_mul_of_pos_right (scale_bounds hp hk hc).2 (sub_pos.mpr hvL)]

/-! ## Matched flights -/

theorem slopes_positive (hp : p.saddleRange) (hq : 0 < p.q) (hk : 0 < p.k)
    (hc : 1+4*p.k*p.C < 0) (ha : p.α ≤ 0) (hb : p.A*offset p ≤ residue p)
    {l n : ℝ} (hl : 0 < l) (hlA : l < p.A) (hAn : p.A < n)
    (hW : ∀ x ∈ Ico l p.A, 0 < W p x) (hWn : 0 ≤ W p n) :
    Saddle.slope p l < Saddle.slope p n := by
  have hk' : p.k < 1 := by unfold Params.k; linarith
  have hq' : -1 < p.q := by linarith
  have hn := hp.1.trans hAn
  have hpos := (scale_bounds hp hk hc).1
  have hright : scale p * target p n < regularD p n / heightD p n := by
    rw [lt_div_iff₀ (heightD_right p hn hAn)]
    unfold target; split
    · rename_i h
      exact regular_bound hp hk hq' hc ha hn hAn.ne' hWn h.le
    · rename_i h
      exact high_bound hp hk hc ha hb hn hAn.ne' (le_of_not_gt h)
  have hleft : regularD p l / heightD p l < scale p * target p n := by
    have hu := target_lower hk hk' hp.1 hAn
    have hd := heightD_left p hl hlA
    rcases le_or_gt p.k (frac l) with ht | ht
    · have hh := (div_lt_iff_of_neg hd).mpr (high_bound hp hk hc ha hb hl hlA.ne ht)
      have hL : high p l ≤ 0 := (div_neg_of_pos_of_neg (mul_pos (mul_pos hk (frac_pos hl)) hl)
        (sub_neg.mpr hlA)).le
      exact hh.trans_le (mul_le_mul_of_nonneg_left (hL.trans ((by positivity : 0 ≤ 4*p.k^2/5).trans hu))
        hpos.le)
    rcases le_or_gt (4*p.k/9) (frac l) with h | h
    · have hh := (div_lt_iff_of_neg hd).mpr
        (regular_bound hp hk hq' hc ha hl hlA.ne (hW l ⟨le_rfl,hlA⟩).le ht.le)
      exact hh.trans_le (mul_le_mul_of_nonneg_left (moderate_bound hk hk' hl hlA hAn h ht.le) hpos.le)
    obtain ⟨hx,hx',_⟩ := inner_between hl hlA ht
    have hh := (div_lt_iff_of_neg hd).mpr (low_regular hp hq hk hc hl hlA ht (hW _ ⟨hx.le,hx'⟩))
    exact hh.trans_le (mul_le_mul_of_nonneg_left ((low_bound hk hk' hl hlA h.le).trans hu) hpos.le)
  unfold Saddle.slope
  linarith only [hleft,hright]

theorem W_regular (hp : p.saddleRange) (hq : -1 < p.q) {y : ℝ} (hy : 0 < y) (hA : y ≠ p.A) :
    HasDerivAt (W p) (Saddle.slope p y * heightD p y) y := by
  have hd := ((((F_deriv_regular p hp.2.1 hp.2.2.1 (by linarith) hy).const_mul (-p.γ)).sub
    ((S_deriv p hy).const_mul p.θ)).add ((J_deriv p hy).const_mul p.β)).add
    ((pole_deriv p hy hA).const_mul p.α)
  have he : W p =ᶠ[nhds y]
      (fun x => -p.γ * F p x - p.θ * S p x + p.β * J p x + p.α * pole p x) := by
    filter_upwards [eventually_gt_nhds hy, eventually_ne_nhds hA] with x hx hx'
    exact force_regular p hp.1 hp.2.1 hp.2.2.1 (by linarith) hp.2.2.2 hx hx'
  convert! hd.congr_of_eventuallyEq he using 1
  rw [Saddle.slope, add_mul, div_mul_cancel₀ _ (heightD_ne p hy hA)]
  unfold regularD
  ring

theorem left_regular (hp : p.saddleRange) (hq : -1 < p.q) (z : Flights p)
    {t : ℝ} (ht : t ∈ Ioc 0 z.i.h) :
    HasDerivAt (W p ∘ z.l) (Saddle.slope p (z.l t)) t := by
  obtain ⟨hy,hA,_⟩ := z.left t ht
  have hd := (W_regular hp hq hy hA.ne).comp t (z.l_deriv t ht)
  rwa [mul_assoc, mul_inv_cancel₀ (heightD_ne p hy hA.ne), mul_one] at hd

theorem right_regular (hp : p.saddleRange) (hq : -1 < p.q) (z : Flights p)
    {t : ℝ} (ht : t ∈ Ioc 0 z.e.h) :
    HasDerivAt (W p ∘ z.n) (Saddle.slope p (z.n t)) t := by
  have hA := (z.right t ht).1
  have hy := hp.1.trans hA
  have hd := (W_regular hp hq hy hA.ne').comp t (z.n_deriv t ht)
  rwa [mul_assoc, mul_inv_cancel₀ (heightD_ne p hy hA.ne'), mul_one] at hd

theorem positive_inner (hp : p.saddleRange) (ha : p.α ≤ 0) (z : Flights p)
    {t : ℝ} (ht : t ∈ Ioc 0 z.i.h) (x : ℝ) (hx : x ∈ Ico (z.l t) p.A) : 0 < W p x := by
  obtain ⟨hl,hlA,he⟩ := z.left t ht
  have hx' := hl.trans_le hx.1
  have hu := height_anti p hp
  have hh : height p x ∈ Ioc 0 z.i.h :=
    ⟨height_pos p hp hx' hx.2.ne,
      (hu.antitoneOn ⟨hl,hlA.le⟩ ⟨hx',hx.2.le⟩ hx.1).trans (he.le.trans ht.2)⟩
  obtain ⟨hl',hr,he'⟩ := z.left _ hh
  have hw := z.restoring_left ha _ hh
  rwa [hu.injOn ⟨hl',hr.le⟩ ⟨hx',hx.2.le⟩ he'] at hw

theorem corrected_duration (hp : p.saddleRange) (hq : 0 < p.q) (hk : 0 < p.k)
    (hc : 1+4*p.k*p.C < 0) (hb : p.A*offset p ≤ residue p) (z : Flights p) :
    z.e.duration < z.i.duration := by
  have ha := offset_sink hp hq hk hc hb z
  have hq' : -1 < p.q := by linarith
  have hs : Slopes z.i z.e := by
    refine ⟨z.restoring_left ha, fun _ ht => (left_regular hp hq' z ht).differentiableAt,
      fun _ ht => (right_regular hp hq' z ht).differentiableAt, ?_⟩
    intro s hs t ht _ hw
    rw [(left_regular hp hq' z ht).deriv, (right_regular hp hq' z hs).deriv]
    obtain ⟨hl,hlA,_⟩ := z.left t ht
    obtain ⟨hAn,_⟩ := z.right s hs
    exact slopes_positive hp hq hk hc ha hb hl hlA hAn (positive_inner hp ha z ht) hw.le
  exact hs.duration_order z.common.symm

/-- Nonnegative constant term of the corrected quadratic under the negative
angular discriminant. -/
theorem nest_corrected (hp : p.saddleRange) (hq : 0 < p.q) (hk : 0 < p.k)
    (hc : 1+4*p.k*p.C < 0) (hb : p.A*offset p ≤ residue p)
    {m : Plane} (hr : RegularNest p m) : (p.field.nest m).Subsingleton :=
  hr.of_duration (.inr (corrected_duration hp hq hk hc hb))

end
end FourCycles.One
