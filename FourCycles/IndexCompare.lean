module

public import FourCycles.OneNest

@[expose] public section

/-!
# Negative index comparison of Lemma 7.3

We interpolate the auxiliary quartic between zero and the smaller of the
radius ratio and one half. Two auxiliary polynomials control both terminal
cases. Their sign follows by splitting the physical triangle in three and
completing two squares in its bottom corner.
-/

namespace FourCycles.One
open Set Saddle Excursion
noncomputable section

def quartic (a b r m : ℝ) :=
  r*(1+r)*a*(1-b+2*m*b)*(1-3*b)^2 + (1+r)*b*(1-a+2*m*a)*(1-3*a)^2
    - 4*r*(1+m)*(a-b)^2*(1-a-b)

private def Y (a b : ℝ) :=
  a*(1-b)*(1-3*b)^2 + 2*b*(1-3*a)^2 - 4*(a-b)^2*(1-a-b)
private def Z (a b : ℝ) :=
  2*a*(1-3*b)^2 + b*(1-3*a)^2 - 6*(a-b)^2*(1-a-b)

private def homogenize (a b c : ℝ) :=
  a*(c-b)*(c-3*b)^2 + 2*b*c*(c-3*a)^2 - 4*(a-b)^2*(c-a-b)*c
private def cubic (a b c : ℝ) :=
  2*a*(c-3*b)^2 + b*(c-3*a)^2 - 6*(a-b)^2*(c-a-b)

private theorem corner {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ homogenize (3*x+2*y) (2*y) (6*(x+y+z)) ∧
    0 ≤ cubic (3*x+2*y) (2*y) (6*(x+y+z)) := by
  constructor
  · have h : 0 ≤ homogenize (3*x+2*y) (2*y) (6*(x+y+z)) -
        36*((x*y-3*x*z)^2+(x*y-4*y*z)^2) := by
      unfold homogenize
      ring_nf
      positivity
    exact (by positivity : 0 ≤ 36*((x*y-3*x*z)^2+(x*y-4*y*z)^2)).trans (sub_nonneg.mp h)
  · unfold cubic
    ring_nf
    positivity

private theorem middle {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ homogenize (6*x+2*y+3*z) (2*y) (6*(x+y+z)) ∧
    0 ≤ cubic (6*x+2*y+3*z) (2*y) (6*(x+y+z)) := by
  unfold homogenize cubic
  constructor <;> ring_nf <;> positivity

private theorem last {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ homogenize (3*x+2*y+6*z) (3*x+2*y) (6*(x+y+z)) ∧
    0 ≤ cubic (3*x+2*y+6*z) (3*x+2*y) (6*(x+y+z)) := by
  unfold homogenize cubic
  constructor <;> ring_nf <;> positivity

private theorem auxiliary {a b : ℝ} (hb : 0 ≤ b) (ha : b ≤ a) (hs : a+b ≤ 1) :
    0 ≤ Y a b ∧ 0 ≤ Z a b := by
  have h : 0 ≤ homogenize (6*a) (6*b) 6 ∧ 0 ≤ cubic (6*a) (6*b) 6 := by
    rcases le_or_gt (2*a+b) 1 with h | h
    · convert! corner (x := 2*(a-b)) (y := 3*b) (z := 1-2*a-b)
        (by linarith) (by linarith) (by linarith) using 1 <;> ring_nf
    rcases le_or_gt (a+2*b) 1 with h' | h'
    · convert! middle (x := 2*a+b-1) (y := 3*b) (z := 2*(1-a-2*b))
        (by linarith) (by linarith) (by linarith) using 1 <;> ring_nf
    · convert! last (x := 2*(a+2*b-1)) (y := 3*(1-a-b)) (z := a-b)
        (by linarith) (by linarith) (by linarith) using 1 <;> ring_nf
  rw [show homogenize (6*a) (6*b) 6 = 1296 * Y a b by unfold homogenize Y; ring,
    show cubic (6*a) (6*b) 6 = 216 * Z a b by unfold cubic Z; ring] at h
  constructor <;> linarith [h.1, h.2]

/-- The signed difference in the Cauchy bound controls the right side
on the whole triangle. -/
private theorem signed (u v : ℝ) (huv : 1 ≤ u*v) :
    0 ≤ ((v+u)^2+u^2*v^2+u*v-2)^2 - 4*(v+u)^2*(u^2*v^2-1) := by
  have h : 0 ≤ u^2*v^2-1 := by nlinarith
  have h' := sub_nonneg.mpr huv
  rw [show ((v+u)^2+u^2*v^2+u*v-2)^2 - 4*(v+u)^2*(u^2*v^2-1) =
      ((v+u)^2-(u^2*v^2-1))^2 + 2*((v+u)^2+(u^2*v^2-1))*(u*v-1)+(u*v-1)^2 by ring]
  positivity

private theorem quartic_root (u v r : ℝ) (huv : 1 ≤ u*v) (hr : 0 ≤ r) :
    0 ≤ quartic (1/(1+u^2)) (1/(1+v^2)) r 0 := by
  have h := signed u v huv
  have h₁ : 0 < 1+u^2 := by positivity
  have h₂ : 0 < 1+v^2 := by positivity
  rw [show quartic (1/(1+u^2)) (1/(1+v^2)) r 0 =
      ((r*v*(v^2-2)*(1+u^2) + u*(u^2-2)*(1+v^2))^2 +
        r*(v-u)^2*(((v+u)^2+u^2*v^2+u*v-2)^2 - 4*(v+u)^2*(u^2*v^2-1))) /
        ((1+u^2)*(1+v^2))^3 by unfold quartic; field_simp; ring]
  positivity

theorem quartic_zero {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : a+b ≤ 1) (hr : 0 ≤ r) :
    0 ≤ quartic a b r 0 := by
  let u := Real.sqrt ((1-a)/a)
  let v := Real.sqrt ((1-b)/b)
  have hu : u^2 = (1-a)/a := Real.sq_sqrt (div_nonneg (by linarith) ha.le)
  have hv : v^2 = (1-b)/b := Real.sq_sqrt (div_nonneg (by linarith) hb.le)
  have huv : 1 ≤ u*v := by
    have h₁ : 1 ≤ (u*v)^2 := by
      rw [mul_pow, hu, hv, div_mul_div_comm, le_div_iff₀ (mul_pos ha hb)]
      linarith only [hs]
    have h₂ : 0 ≤ u*v := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith only [h₁,h₂]
  have h := quartic_root u v r huv hr
  rwa [show 1/(1+u^2) = a by rw [hu]; field_simp; ring,
    show 1/(1+v^2) = b by rw [hv]; field_simp; ring] at h

theorem quartic_nonneg {a b r m : ℝ} (hb : 0 < b) (ha : b ≤ a) (hs : a+b ≤ 1)
    (hm : 0 < m) (hm' : m ≤ 1/2) (hr : m ≤ r) : 0 ≤ quartic a b r m := by
  have h₀ := quartic_zero (hb.trans_le ha) hb hs (hm.trans_le hr).le
  obtain ⟨hY, hZ⟩ := auxiliary hb.le ha hs
  have ha' := hb.trans_le ha
  have ha'' : 0 ≤ 1-a := by linarith
  have hr' := hm.trans_le hr
  have interp (s : ℝ) (hs' : m ≤ s) (h₁ : 0 ≤ quartic a b r s) : 0 ≤ quartic a b r m := by
    apply nonneg_of_mul_nonneg_right _ (hm.trans_le hs')
    rw [show s*quartic a b r m = (s-m)*quartic a b r 0 + m*quartic a b r s by
      unfold quartic; ring]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hs') h₀) (mul_nonneg hm.le h₁)
  rcases le_or_gt r (1/2) with h | h
  · apply interp r hr
    have : 0 ≤ 1-2*r := by linarith
    rw [show quartic a b r r = (1+r)*(r*Y a b+2*r^2*a*b*(1-3*b)^2+
      (1-2*r)*b*(1-a)*(1-3*a)^2) by unfold quartic Y; ring]
    positivity
  · apply interp (1/2) hm'
    have : 0 ≤ r-1/2 := by linarith
    rw [show quartic a b r (1/2) = (3/4)*(Y a b+a*b*(1-3*b)^2)+
      (r-1/2)*Z a b+(r-1/2)^2*a*(1-3*b)^2 by unfold quartic Y Z; ring]
    positivity

/-! ## Paired positions and radius ratio -/

def frac (x : ℝ) := x/(1+x)

theorem frac_lt {x : ℝ} (hx : 0 < x) : frac x < 1 :=
  (div_lt_one (by linarith)).mpr (by linarith)

theorem frac_pos {x : ℝ} (hx : 0 < x) : 0 < frac x := div_pos hx (by linarith)

theorem frac_mono {x y : ℝ} (hx : 0 < x) (h : x < y) : frac x < frac y :=
  (div_lt_div_iff₀ (by linarith) (by linarith)).mpr (by linarith)

variable {p : Params}

def moment (p : Params) (x : ℝ) := S p x / (x * (-p.q))
def moment' (p : Params) (x : ℝ) := -S p x / (x^2 * (1+p.q))

theorem momentD (hq : p.q ≠ 0) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (moment p) (S p x / x^2) x := by
  convert! (S_deriv p hx).div ((hasDerivAt_id x).mul_const (-p.q)) (mul_ne_zero hx.ne' (neg_ne_zero.mpr hq)) using 1
  simp only [Sd, id_eq]
  field_simp
  unfold Params.k
  ring

theorem momentD' (hq : 1+p.q ≠ 0) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (moment' p) (S p x / x^3) x := by
  convert! (S_deriv p hx).neg.div (((hasDerivAt_id x).pow 2).mul_const (1+p.q))
    (mul_ne_zero (pow_ne_zero _ hx.ne') hq) using 1
  simp only [Sd, id_eq, Pi.neg_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  unfold Params.k
  ring

theorem moment_bounds {l n : ℝ} (hl : 0 < l) (hn : l < n)
    (hq : -1 < p.q) (hq' : p.q ≠ 0) :
    0 < moment' p n - moment' p l ∧
    l*(moment' p n - moment' p l) < moment p n - moment p l ∧
    moment p n - moment p l < (n-l)*S p l/l^2 := by
  have hq₁ : 0 < 1+p.q := by linarith
  have pos {x y : ℝ} (hx : 0 < x) (hxy : x < y) : moment' p x < moment' p y := by
    apply rises hxy (fun t ht => (momentD' hq₁.ne' (hx.trans_le ht.1)).continuousAt.continuousWithinAt)
    intro t ht
    have ht' := hx.trans ht.1
    rw [(momentD' hq₁.ne' ht').deriv]
    exact div_pos (S_pos p ht') (pow_pos ht' 3)
  refine ⟨sub_pos.mpr (pos hl hn), ?_, ?_⟩
  · let f := fun x => moment p x - l * moment' p x
    have hd {x : ℝ} (hx : 0 < x) : HasDerivAt f (S p x / x^2-l*(S p x / x^3)) x :=
      (momentD hq' hx).sub ((momentD' hq₁.ne' hx).const_mul l)
    have h : f l < f n := by
      apply rises hn (fun x hx => (hd (hl.trans_le hx.1)).continuousAt.continuousWithinAt)
      intro x hx
      have hx' := hl.trans hx.1
      rw [(hd hx').deriv, show S p x / x^2-l*(S p x / x^3) = (x-l)*S p x/x^3 by
        field_simp]
      exact div_pos (mul_pos (sub_pos.mpr hx.1) (S_pos p hx')) (pow_pos hx' 3)
    unfold f at h
    linarith only [h]
  · let f := fun x => x*(S p l/l^2) - moment p x
    have hd {x : ℝ} (hx : 0 < x) : HasDerivAt f (1*(S p l/l^2)-S p x/x^2) x :=
      ((hasDerivAt_id x).mul_const _).sub (momentD hq' hx)
    have h : f l < f n := by
      apply rises hn (fun x hx => (hd (hl.trans_le hx.1)).continuousAt.continuousWithinAt)
      intro x hx
      have hx' := hl.trans hx.1
      rw [(hd hx').deriv, show 1*(S p l/l^2)-S p x/x^2 =
        (1+p.q)*(moment' p x-moment' p l) by unfold moment'; field_simp; ring]
      exact mul_pos hq₁ (sub_pos.mpr (pos hl hx.1))
    unfold f at h
    rw [mul_div_assoc]
    linarith only [h]

def ratio (p : Params) (l n : ℝ) := (p.A-l)/(n-p.A)

theorem ratio_bound {l n : ℝ} (hl : 0 < l) (hlA : l < p.A) (hAn : p.A < n)
    (hq : -1 < p.q) (hq' : p.q < 0) (he : height p n ≤ height p l)
    (ht : -p.q/(1+p.q) ≤ l) : -p.q ≤ ratio p l n := by
  have hn := (hl.trans hlA).trans hAn
  have hk : 0 < p.k := by unfold Params.k; linarith
  have hq₁ : 0 < 1+p.q := by linarith
  let M := moment p n - moment p l
  let N := moment' p n - moment' p l
  obtain ⟨hN, hMN, hM⟩ := moment_bounds hl (hlA.trans hAn) hq hq'.ne
  change 0 < N at hN
  change l*N < M at hMN
  change M < (n-l)*S p l/l^2 at hM
  have heq : p.k*(F p l - F p n) =
      (l-(-p.q)/(1+p.q))*((n-l)*S p l/l^2-M) + (M-l*N) +
        (l-p.q*n-p.k*p.A)*(M+N) := by
    unfold F K M N moment moment'
    field_simp [hq'.ne]
    unfold Params.k
    ring
  rw [height_eq p hq.ne'] at he
  have hF : F p l - F p n ≤ 0 := by linarith only [he]
  have h₁ := mul_nonpos_of_nonneg_of_nonpos hk.le hF
  rw [heq] at h₁
  have h₂ := mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hM.le)
  have h₃ : 0 < M+N := add_pos ((mul_pos hl hN).trans hMN) hN
  have h₄ := neg_of_mul_neg_left
    (show (l-p.q*n-p.k*p.A)*(M+N) < 0 by linarith only [h₁,h₂,hMN]) h₃.le
  rw [ratio, le_div_iff₀ (sub_pos.mpr hAn)]
  unfold Params.k at h₄
  linarith only [h₄]

/-! ## Comparison of the extremal slopes -/

def extremal (p : Params) (y : ℝ) :=
  4*p.k*(p.k-frac y)*(1-p.k+frac y) + y/(y-p.A)*(3*frac y-2*p.k)^2

def difference (k r t z : ℝ) :=
  r*(1+r)*z*(1-t)*(3*z-2*k)^2 + (1+r)*t*(1-z)*(3*t-2*k)^2 -
    4*r*k*(z-t)^2*(1-2*k+t+z)

theorem extremal_difference {l n : ℝ} (hl : 0 < l) (hlA : l < p.A) (hAn : p.A < n) :
    (extremal p n - extremal p l)*(frac n-frac l)*ratio p l n =
      difference p.k (ratio p l n) (frac l) (frac n) := by
  have hn := (hl.trans hlA).trans hAn
  have h₁ := (sub_pos.mpr hAn).ne'
  have h₂ := (sub_neg.mpr hlA).ne
  let t := frac l
  let z := frac n
  let r := ratio p l n
  have hR : n/(n-p.A)*(z-t) = (1+r)*z*(1-t) := by
    unfold z t r frac ratio; field_simp; ring
  have hL : l/(l-p.A)*(z-t)*r = -(1+r)*t*(1-z) := by
    unfold z t r frac ratio; field_simp; ring
  unfold extremal difference
  linear_combination r*(3*z-2*p.k)^2 * hR - (3*t-2*p.k)^2 * hL

theorem negative_extremal {l n : ℝ} (hl : 0 < l) (hlA : l < p.A) (hAn : p.A < n)
    (hq : -(1/2) < p.q) (hq' : p.q < 0) (he : height p n ≤ height p l) :
    extremal p l ≤ extremal p n := by
  let t := frac l
  let z := frac n
  let r := ratio p l n
  have htz : t < z := frac_mono hl (hlA.trans hAn)
  have ht : 0 < t := frac_pos hl
  have hz : z < 1 := frac_lt ((hl.trans hlA).trans hAn)
  have hr : 0 < r := div_pos (sub_pos.mpr hlA) (sub_pos.mpr hAn)
  have hk : 0 < p.k := by unfold Params.k; linarith
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ (sub_pos.mpr htz)
  apply nonneg_of_mul_nonneg_left _ hr
  rw [extremal_difference hl hlA hAn]
  change 0 ≤ difference p.k r t z
  rcases le_or_gt (1-2*p.k+t+z) 0 with hs | hs
  · unfold difference
    have : 0 ≤ 1-t := by linarith
    have : 0 ≤ 1-z := by linarith
    have : 0 ≤ z := by linarith
    exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos (by positivity) hs).trans (by positivity))
  unfold Params.k at hs
  have ht' : -p.q < t := by linarith
  have hq₁ : 0 < 1+p.q := by linarith
  have hr' : -p.q ≤ r := by
    apply ratio_bound hl hlA hAn (by linarith) hq' he
    rw [div_le_iff₀ hq₁]
    change -p.q < l/(1+l) at ht'
    rw [lt_div_iff₀ (show 0 < 1+l by linarith)] at ht'
    linarith only [ht']
  let c := 1+2*p.q
  have hc : 0 < c := by unfold c; linarith
  let a := (1-t)/c
  let b := (1-z)/c
  have hb : 0 < b := div_pos (by linarith) hc
  have hab : b ≤ a := div_le_div_of_nonneg_right (by linarith) hc.le
  have hsum : a+b ≤ 1 := by
    unfold a b
    rw [← add_div, div_le_one hc]
    unfold c
    linarith
  have hh := quartic_nonneg hb hab hsum (neg_pos.mpr hq') (by linarith) hr'
  rw [show t = 1-c*a by unfold a; field_simp; ring,
    show z = 1-c*b by unfold b; field_simp; ring,
    show difference p.k r (1-c*a) (1-c*b) = c^3*quartic a b r (-p.q) by
      unfold difference quartic c Params.k; ring]
  positivity

/-! ## Force slope bounds -/

def scale (p : Params) := p.t^2 / (4*p.k)

theorem scale_bounds (hp : p.saddleRange) (hk : 0 < p.k) (hc : 1+4*p.k*p.C < 0) :
    0 < scale p ∧ scale p < -p.θ := by
  have hd := hp.2.2.2
  have ht : p.t ≠ 0 := inv_ne_zero hd
  have hid : p.γ = (1-p.t^2)/4 := by
    unfold Params.γ
    linear_combination ((p.t * (1+2*p.q) + 1)/4) * p.t_mul hd
  unfold scale
  refine ⟨by positivity, ?_⟩
  rw [div_lt_iff₀ (by positivity : 0 < 4*p.k), theta_eq,
    show -(p.C+p.γ/p.k)*(4*p.k) = -4*p.k*p.C-4*p.γ by field_simp; ring, hid]
  linarith only [hc]

theorem regular_bound (hp : p.saddleRange) (hk : 0 < p.k) (hq : -1 < p.q)
    (hc : 1+4*p.k*p.C < 0) (ha : p.α ≤ 0) {y : ℝ} (hy : 0 < y) (hne : y ≠ p.A)
    (hw : 0 ≤ W p y) (ht : frac y ≤ p.k) :
    scale p * extremal p y * heightD p y < regularD p y := by
  have hs := S_pos p hy
  have hj := J_pos p hy
  have hA := hp.1
  have hq₁ : 1+p.q ≠ 0 := by linarith
  have hne' := sub_ne_zero.mpr hne
  have hd : 0 ≤ Jd p y := by
    apply div_nonneg (mul_nonneg hs.le ?_) (by positivity)
    rw [frac, div_le_iff₀ (by linarith : 0 < 1+y)] at ht
    unfold Params.k at ht ⊢
    linarith only [ht]
  have hid : regularD p y =
      Jd p y / J p y * (W p y + p.γ*F p y) - p.θ*J p y -
        p.α*((1+p.A)*J p y/(y-p.A)^2) := by
    rw [force_regular p hp.1 hp.2.1 hp.2.2.1 hq₁ hp.2.2.2 hy hne]
    unfold regularD Jd J pole poleD Sd
    field_simp
    unfold Params.k
    ring
  have hid' : scale p * extremal p y * heightD p y =
      Jd p y / J p y * (p.γ*F p y) + scale p*J p y := by
    unfold scale extremal heightD Jd J F K frac Params.γ
    field_simp [hp.2.2.1, hq₁]
    unfold Params.k
    ring
  rw [hid, hid']
  have hs' := mul_lt_mul_of_pos_right (scale_bounds hp hk hc).2 hj
  have hc' : 0 ≤ (1+p.A)*J p y/(y-p.A)^2 := by positivity
  linarith only [hs', mul_nonneg (div_nonneg hd hj.le) hw, mul_nonpos_of_nonpos_of_nonneg ha hc']

theorem slopes_of_extremal (hp : p.saddleRange) (hk : 0 < p.k) (hq : -1 < p.q)
    (hc : 1+4*p.k*p.C < 0) (ha : p.α ≤ 0)
    {l n : ℝ} (hl : 0 < l) (hlA : l < p.A) (hAn : p.A < n) (hwl : 0 ≤ W p l)
    (hwn : 0 ≤ W p n) (hz : frac n ≤ p.k) (he : extremal p l ≤ extremal p n) :
    Saddle.slope p l < Saddle.slope p n := by
  have hn := hp.1.trans hAn
  have ht := (frac_mono hl (hlA.trans hAn)).le.trans hz
  have hh := mul_le_mul_of_nonneg_left he (scale_bounds hp hk hc).1.le
  have h₁ := regular_bound hp hk hq hc ha hl hlA.ne hwl ht
  have h₂ := regular_bound hp hk hq hc ha hn hAn.ne' hwn hz
  unfold Saddle.slope
  linarith only [(div_lt_iff_of_neg (heightD_left p hl hlA)).mpr h₁, hh,
    (lt_div_iff₀ (heightD_right p hn hAn)).mpr h₂]

theorem negative_duration (h : p.oneDirection) (hq : -(1/2) < p.q) (hq' : p.q < 0)
    (ha : p.α ≤ 0) (z : Flights p) : z.e.duration < z.i.duration := by
  have hp := p.saddleRange_of_cases (.inr h)
  have hk : 1 < p.k := by unfold Params.k; linarith
  have hs : Slopes z.i z.e := by
    refine ⟨z.restoring_left ha, fun _ ht => (left_deriv h z ht).differentiableAt,
      fun _ ht => (right_deriv h z ht).differentiableAt, ?_⟩
    intro s hs t ht hst hw
    rw [(left_deriv h z ht).deriv, (right_deriv h z hs).deriv]
    obtain ⟨hl, hlA, hht⟩ := z.left t ht
    obtain ⟨hAn, hhs⟩ := z.right s hs
    exact slopes_of_extremal hp (by linarith) (by linarith) h.2.2.2 ha hl hlA hAn
      (z.restoring_left ha t ht).le hw.le ((frac_lt (hp.1.trans hAn)).trans hk).le
      (negative_extremal hl hlA hAn hq hq' (by rwa [hhs,hht]))
  exact hs.duration_order z.common.symm

end
end FourCycles.One
