module

public import FourCycles.LowDilation
public import FourCycles.SinhHeight

@[expose] public section

/-!
# Paired differences at low indices, Lemma 7.5 and Corollary 7.7

The hyperbolic product and growth comparisons now go in the other
direction. For m ≥ 2 and A ≥ 2 the scaled root ξ decreases. When
ξ > 1, divide both numerator and denominator of D* by ξ. When
ξ ≤ 1, compare -D*/T* instead.
-/

namespace FourCycles.SinhPair
open Real Set Filter
open scoped Topology
noncomputable section

theorem product_le {m x : ℝ} (hm : 2 ≤ m) (hx : 0 < x) :
    2*R m x*R (m+2) x ≤ m*(m+2)*cosh (m*x)*(1+cosh (m*x)) := by
  have hm' : 0 < m := by linarith
  let t := m*x
  have ht : 0 < t := mul_pos hm' hx
  have hxt : x ≤ t/2 := by unfold t; nlinarith
  have hr := (N_mono ht).monotoneOn hx (show 0 < t/2 by linarith) hxt
  have hi : 2*U t*N t x ≤ cosh t*(1+cosh t) := by
    apply le_trans (mul_le_mul_of_nonneg_left hr (by have := U_pos ht; positivity))
    have hg := double_U (show 0 < t/2 by linarith)
    have he := Real.cosh_two_mul (t/2)
    rw [show 2*(t/2)=t by ring] at hg he
    have hsum : 1+cosh t=2*cosh (t/2)^2 := by linarith only [he,cosh_sq_sub_sinh_sq (t/2)]
    have hu := U_pos (show 0 < t/2 by linarith)
    rw [N,show t+2*(t/2)=2*t by ring,double_U ht,hg,hsum]
    apply le_of_eq; field_simp
  have hh := mul_le_mul_of_nonneg_left hi (show 0 ≤ m*(m+2) by positivity)
  have hs := sinh_pos_iff.mpr hx
  have he : m*(m+2)*(2*U t*N t x) = 2*R m x*R (m+2) x := by
    unfold t
    rw [N,show m*x+2*x=(m+2)*x by ring]
    unfold U R; field_simp
  rw [he] at hh
  linarith only [hh]

theorem b_bound {m A x y : ℝ} (hm : 2 ≤ m) (hA : 2 ≤ A) (hx : 0 < x) (hy : 0 < y)
    (he : R m x*y^2 = c m A y + b m A x) :
    b m A x ≤ c m A y*cosh (m*x) := by
  by_contra! h
  let Z := cosh (m*x)
  have hZ : 0 < Z := cosh_pos _
  have hm' : 0 < m := by linarith
  have hR := R_pos hm' hx
  have hC : m*y ≤ c m A y := by
    unfold c
    linarith only [mul_nonneg (sub_nonneg.mpr hA) (mul_pos hm' hy).le]
  have h₁ : m*(1+Z) < R m x*y := by
    apply lt_of_mul_lt_mul_right _ hy.le
    linarith only [he,h,mul_le_mul_of_nonneg_right hC (show 0 ≤ 1+Z by positivity)]
  have h₂ : y*Z*(m+2) < 2*R (m+2) x := by
    unfold c b at h
    rw [div_mul_eq_mul_div,lt_div_iff₀ (by linarith : 0 < m+2)] at h
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ m*A by positivity)
    linarith only [h,mul_nonneg (sub_nonneg.mpr hA) (show 0 ≤ m*y*Z*(m+2) by positivity)]
  linarith only [product_le hm hx,mul_lt_mul_of_pos_left h₂ hR,
    mul_lt_mul_of_pos_right h₁ (show 0 < (m+2)*Z by positivity)]

theorem root_drop {m A x y : ℝ} (hm : 2 ≤ m) (hA : 2 ≤ A) (hx : 0 < x) (hy : 0 < y)
    (he : R m x*y^2 = c m A y + b m A x) :
    r (m+2) x * b m A x ≤ r m x * (3*b m A x + 2*c m A y) := by
  let t := m*x
  have ht : 0 < t := by unfold t; positivity
  have hxt : x ≤ t/2 := by unfold t; nlinarith
  have hg := G_mono.monotoneOn hx (show 0 < t/2 by positivity) hxt
  have hi := G_mono.monotoneOn (show 0 < t+2*x by positivity) (show 0 < 2*t by positivity)
    (by linarith : t+2*x ≤ 2*t)
  have hr : 0 ≤ r m x := sub_nonneg.mpr (G_mono.monotoneOn hx ht (by linarith))
  have hb := b_pos (show 0 < m by linarith) (show 0 < A by linarith) hx
  have hgt : r (m+2) x ≤ (3+2/cosh t)*r m x := by
    have hh := mul_le_mul_of_nonneg_left hg (show 0 ≤ 2+2/cosh t by have := cosh_pos t; positivity)
    unfold r
    rw [show (m+2)*x=t+2*x by unfold t; ring]
    linarith only [hh,hi,growth_eq ht]
  have hc := (div_le_iff₀ (cosh_pos (m*x))).mpr (b_bound hm hA hx hy he)
  have h₁ := mul_le_mul_of_nonneg_left hc hr
  have h₂ := mul_le_mul_of_nonneg_right hgt hb.le
  simp only [div_eq_mul_inv] at h₁ h₂
  linarith only [h₁,h₂]

theorem scaled_decreases {m A : ℝ} (hm' : 2 ≤ m) (hA' : 2 ≤ A) {X Y : ℝ → ℝ} {t dx dy : ℝ}
    (hx : 0 < X t) (hy : 0 < Y t) (hX : HasDerivAt X dx t) (hY : HasDerivAt Y dy t)
    (hxd : 0 < dx) (h : ∀ᶠ u in 𝓝 t, R m (X u)*(Y u)^2 = c m A (Y u)+b m A (X u)) :
    ∃ a, a ≤ 0 ∧ HasDerivAt (fun u => Y u / R m (X u)) a t := by
  have hm : 0 < m := by linarith
  have hA : 0 < A := by linarith
  let M := R m (X t)
  let v := dx/X t
  let f := r m (X t)
  let g := r (m+2) (X t)
  let B := b m A (X t)
  let C := c m A (Y t)
  have hb : 0 < B := b_pos hm hA hx
  have hm₀ : 0 < M := R_pos hm hx
  have hv : 0 < v := div_pos hxd hx
  have he : M*(Y t)^2 = C+B := h.self_of_nhds
  have hd : HasDerivAt (fun u => R m (X u)) (M*f*v) t := by
    convert! (R_deriv hm hx).comp t hX using 1
    unfold M f v; ring
  have hB : HasDerivAt (fun u => b m A (X u)) (B*g*v) t := by
    have hu := (R_deriv (show 0<m+2 by linarith) hx).comp t hX
    convert! hu.const_mul (m*A/(m+2)) using 1
    unfold B b g v; ring
  have hl := hd.mul (hY.pow 2)
  have hr := (hY.const_mul (m*(A-1))).add hB
  have he' := hl.unique (hr.congr_of_eventuallyEq h)
  simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one] at he'
  have hz : 0 < 2*M*Y t-m*(A-1) := by
    apply pos_of_mul_pos_left (b := Y t) _ hy.le
    unfold C c at he
    linarith only [he,hb,mul_pos hm₀ (sq_pos_of_pos hy)]
  have hgt : g*B ≤ f*(3*B+2*C) := root_drop hm' hA' hx hy he
  have hh : (dy-Y t*f*v)*(2*M*Y t-m*(A-1)) = v*(g*B-f*(3*B+2*C)) := by
    change M*f*v*Y t^2 + M*(2*Y t*dy) = m*(A-1)*dy+B*g*v at he'
    unfold C c at he ⊢
    linear_combination he' - 3*f*v*he
  have hdy := nonpos_of_mul_nonpos_left (hh.le.trans (mul_nonpos_of_nonneg_of_nonpos hv.le (sub_nonpos.mpr hgt))) hz
  refine ⟨(dy-Y t*f*v)/M,div_nonpos_of_nonpos_of_nonneg hdy hm₀.le,?_⟩
  convert! hY.div hd hm₀.ne' using 1
  change _ = (dy*M-Y t*(M*f*v))/M^2
  field_simp

open FourCycles.One FourCycles.Saddle
variable {p : Params}

def ξ (p : Params) (l n : ℝ) := Y l n / R (m p) (X p l n)

theorem ξ_pos (hq : 0 < p.q) (hk : 0 < p.k) {l n : ℝ} (hl : 0 < l) (hln : l < n) :
    0 < ξ p l n := div_pos (exp_pos _) (R_pos (div_pos hk hq) (X_pos hq hl hln))

theorem ξ_decreases (hp : p.saddleRange) (hq : 0 < p.q) (hm' : 2 ≤ m p) (hA : 2 ≤ p.A)
    {l n : ℝ} (h : Pair p l n) :
    AntitoneOn (fun t => ξ p (left p t) (right p t)) (Ioc 0 (height p l)) := by
  have hm : 0 < m p := by linarith
  have hk := (div_pos_iff.mp hm).resolve_right (fun h => h.2.not_gt hq) |>.1
  let x := fun t => X p (left p t) (right p t)
  let y := fun t => Y (left p t) (right p t)
  have hdata (t : ℝ) (ht : t ∈ Ioc 0 (height p l)) :
      0 < x t ∧ (∃ d, 0 < d ∧ HasDerivAt x d t) ∧ DifferentiableAt ℝ y t := by
    obtain ⟨h',_⟩ := h.earlier hp ht
    have he := h'.lower.trans h'.upper
    have hl := (left_spec p hp h.pos h.lower ht).2.2.2
    have hn := (right_spec p hp h.upper (h.equal ▸ ht)).2.2.2
    have dl : (heightD p (left p t))⁻¹ < 0 := by
      rw [← one_div]; exact one_div_neg.mpr (heightD_left p h'.pos h'.lower)
    have dn := inv_pos.mpr (heightD_right p h'.high h'.upper)
    have hx := (((hn.log h'.high.ne').sub (hl.log h'.pos.ne')).div_const 2).const_mul p.q
    have hy := (((hn.log h'.high.ne').add (hl.log h'.pos.ne')).div_const 2).exp
    refine ⟨X_pos hq h'.pos he,⟨_,?_,hx⟩,hy.differentiableAt⟩
    exact mul_pos hq (div_pos (sub_pos.mpr
      ((div_neg_of_neg_of_pos dl h'.pos).trans (div_pos dn h'.high))) (by norm_num))
  have hd (t : ℝ) (ht : t ∈ Ioc 0 (height p l)) :
      DifferentiableAt ℝ (fun t => ξ p (left p t) (right p t)) t := by
    obtain ⟨hx,⟨_,_,hd⟩,hy⟩ := hdata t ht
    exact hy.div ((R_deriv hm hx).comp t hd).differentiableAt (R_pos hm hx).ne'
  apply antitoneOn_of_deriv_nonpos (convex_Ioc _ _)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
  · exact fun t ht => (hd t (interior_subset ht)).differentiableWithinAt
  intro t ht
  obtain ⟨hx,⟨_,hdx,hd₁⟩,hy⟩ := hdata t (interior_subset ht)
  have heq : ∀ᶠ u in 𝓝 t, R (m p) (x u)*(y u)^2 = c (m p) p.A (y u)+b (m p) p.A (x u) := by
    filter_upwards [mem_interior_iff_mem_nhds.mp ht] with u hu
    have hh := (h.earlier hp hu).1
    exact quadratic hq hk hh.pos (hh.lower.trans hh.upper) hh.equal
  obtain ⟨d,hp',hδ⟩ := scaled_decreases (Y := y) hm' hA hx (exp_pos _) hd₁ hy.hasDerivAt hdx heq
  exact hδ.deriv.le.trans hp'

theorem ξ_earlier (hp : p.saddleRange) (hq : 0 < p.q) (hm : 2 ≤ m p) (hA : 2 ≤ p.A)
    {l n L N : ℝ} (u : Pair p L N) (v : Pair p l n) (hl : L < l) : ξ p L N ≤ ξ p l n := by
  have he := height_anti p hp ⟨u.pos,u.lower.le⟩ ⟨v.pos,v.lower.le⟩ hl
  have ht := height_pos p hp v.pos v.lower.ne
  have hh := ξ_decreases hp hq hm hA u ⟨ht,he.le⟩ ⟨ht.trans he,le_rfl⟩ he.le
  simpa only [(v.final hp).1,(v.final hp).2,(u.final hp).1,(u.final hp).2] using hh

theorem y_square {l n : ℝ} (hl : 0 < l) (hn : 0 < n) : l*n = (Y l n)^2 := by
  unfold Y
  rw [pow_two,← Real.exp_add,show (log n+log l)/2+(log n+log l)/2 = log l+log n by ring,
    exp_add,exp_log hl,exp_log hn]

theorem ξ_eq (hq : 0 < p.q) (hk : 0 < p.k) {l n : ℝ} (hl : 0 < l) (hln : l < n) :
    ξ p l n*(S p n-S p l) = n*S p l-l*S p n := by
  have hn := hl.trans hln
  have hy : 0 < Y l n := exp_pos _
  have hx := X_pos hq hl hln
  have hs := sinh_pos_iff.mpr (mul_pos (show 0 < m p from div_pos hk hq) hx)
  have he := y_square hl hn
  obtain ⟨h₁,h₂,_⟩ := powers hq hl hn
  rw [show n*S p l-l*S p n = (l*n)*(S p l/l-S p n/n) by field_simp,
    h₁,h₂,he]
  unfold ξ R
  field_simp

theorem divided (hq : 0 < p.q) (hk : 0 < p.k) {l n : ℝ} (h : Pair p l n) :
    D p l n = (1-ξ p l n)/((1+l)*(1+n)) ∧
    T p l n = (p.A+ξ p l n)/((p.A-l)*(n-p.A)) := by
  have hln := h.lower.trans h.upper
  have hl := h.pos
  have hn := h.high
  have hs : S p l < S p n := Real.rpow_lt_rpow hl.le hln hk
  have hs' := sub_pos.mpr hs
  have hA₁ := sub_pos.mpr h.lower
  have hA₂ := sub_pos.mpr h.upper
  have hh := ξ_eq hq hk hl hln
  constructor
  · unfold D J; field_simp
    linarith only [hh]
  · unfold T pole
    rw [show l-p.A = -(p.A-l) by ring,div_neg]
    field_simp
    linarith only [hh]

theorem R_increasing {m : ℝ} (hm : 1 < m) : StrictMonoOn (R m) (Ioi 0) := by
  apply SinhPair.rises
  intro x hx
  have hm' : 0 < m := by linarith
  have ht : 0 < r m x := sub_pos.mpr (G_mono hx (mul_pos hm' hx) (by nlinarith))
  exact ⟨_,div_pos (mul_pos (R_pos hm' hx) ht) hx,R_deriv hm' hx⟩

private theorem R_quotient {m x : ℝ} (hm : 0 < m) (hx : 0 < x) :
    R (m+2) x / R m x = R ((m+2)/m) (m*x) := by
  have hs := sinh_pos_iff.mpr hx
  have hs' := sinh_pos_iff.mpr (mul_pos hm hx)
  unfold R
  rw [show (m+2)/m * (m*x) = (m+2)*x by field_simp]
  field_simp

private theorem denominator (hq : 0 < p.q) (hk : 0 < p.k) {l n : ℝ} (h : Pair p l n) :
    let x := X p l n
    let z := ξ p l n
    ((1+l)*(1+n))/z = 1/z + 2*R (m p) x*cosh ((m p+1)*x) + m p*(p.A-1) +
      (m p*p.A/(m p+2))*(R ((m p+2)/m p) (m p*x)/z) := by
  let x := X p l n
  let y := Y l n
  let z := ξ p l n
  have hln := h.lower.trans h.upper
  have hm : 0 < m p := div_pos hk hq
  have hx : 0 < x := X_pos hq h.pos hln
  have hy : 0 < y := exp_pos _
  have hz : 0 < z := ξ_pos hq hk h.pos hln
  have hr := R_pos hm hx
  have he : y = z*R (m p) x := (div_mul_cancel₀ _ hr.ne').symm
  have he' : l+n = 2*y*cosh ((m p+1)*x) := by
    have hh := exponents hq h.pos h.high
    calc
      l+n = y/(exp (m p*x)*exp x)+y*(exp (m p*x)*exp x) := congrArg₂ (· + ·) hh.2.1 hh.1
      _ = _ := by rw [cosh_eq,exp_neg,show (m p+1)*x = m p*x+x by ring,exp_add]; field_simp; ring
  have hi := quadratic hq hk h.pos hln h.equal
  have hg : l*n = m p*(p.A-1)*z + (m p*p.A/(m p+2))*R ((m p+2)/m p) (m p*x) := by
    rw [← R_quotient hm hx, y_square h.pos h.high]
    unfold b c at hi
    apply mul_right_cancel₀ hr.ne'
    rw [add_mul, mul_assoc (m p*p.A/(m p+2)),div_mul_cancel₀ _ hr.ne',
      mul_assoc (m p*(p.A-1)),← he]
    linarith only [hi]
  change (1+l)*(1+n)/z = _
  rw [show (1+l)*(1+n) = 1+(l+n)+l*n by ring,he',he,hg]
  change _ = 1/z + 2*R (m p) x*cosh ((m p+1)*x) + m p*(p.A-1) +
    (m p*p.A/(m p+2))*(R ((m p+2)/m p) (m p*x)/z)
  field_simp
  ring

theorem denominator_earlier (hp : p.saddleRange) (hq : 0 < p.q) (hk : 0 < p.k)
    (hm : 2 ≤ m p) (hA : 2 ≤ p.A) {l n L N : ℝ}
    (u : Pair p L N) (v : Pair p l n) (hl : L < l) (hn : n < N) :
    (1+l)*(1+n)/ξ p l n ≤ (1+L)*(1+N)/ξ p L N := by
  have hξ := ξ_earlier hp hq hm hA u v hl
  have hz := ξ_pos hq hk u.pos (u.lower.trans u.upper)
  have hx := X_pos hq v.pos (v.lower.trans v.upper)
  have hm' : 0 < m p := div_pos hk hq
  have hx' : X p l n < X p L N := by
    unfold X
    apply mul_lt_mul_of_pos_left _ hq
    linarith only [log_lt_log u.pos hl, log_lt_log v.high hn]
  have hy := hx.trans hx'
  have hr := R_increasing (m := m p) (by linarith) hx hy hx'
  have he : 1 < (m p+2)/m p := (one_lt_div hm').mpr (by linarith)
  have hs := R_increasing he (mul_pos hm' hx) (mul_pos hm' hy) (mul_lt_mul_of_pos_left hx' hm')
  have hc : cosh ((m p+1)*X p l n) ≤ cosh ((m p+1)*X p L N) := by
    apply cosh_le_cosh.mpr
    rw [abs_of_pos (by positivity),abs_of_pos (by positivity)]
    exact (mul_lt_mul_of_pos_left hx' (by positivity)).le
  have hr' := R_pos hm' hy
  have hs' := R_pos (zero_lt_one.trans he) (mul_pos hm' hy)
  have hc' := cosh_pos ((m p+1)*X p l n)
  have hA' := hp.1
  rw [denominator hq hk v,denominator hq hk u]
  exact add_le_add (add_le_add_left (add_le_add (one_div_le_one_div_of_le hz hξ)
    (mul_le_mul (by linarith only [hr]) hc hc'.le (by positivity))) _)
    (mul_le_mul_of_nonneg_left (div_le_div₀ hs'.le hs.le hz hξ) (by positivity))

theorem D_order (hp : p.saddleRange) (hq : 0 < p.q) (hk : 0 < p.k)
    (hm : 2 ≤ m p) (hA : 2 ≤ p.A) {l n L N : ℝ}
    (u : Pair p L N) (v : Pair p l n) (hl : L < l) (hn : n < N) :
    D p l n ≤ D p L N ∨ D p l n/T p l n ≤ D p L N/T p L N := by
  have hξ := ξ_earlier hp hq hm hA u v hl
  have hu := ξ_pos hq hk u.pos (u.lower.trans u.upper)
  have hv := ξ_pos hq hk v.pos (v.lower.trans v.upper)
  have hL := u.pos
  have hN := u.high
  have hl' := v.pos
  have hn' := v.high
  have hA' := hp.1
  rcases le_or_gt 1 (ξ p l n) with he | he
  · left
    have he' : 0 ≤ 1-1/ξ p l n := sub_nonneg.mpr ((div_le_one hv).mpr he)
    have h₁ : 1-1/ξ p L N ≤ 1-1/ξ p l n := by linarith only [one_div_le_one_div_of_le hu hξ]
    have h₂ := denominator_earlier hp hq hk hm hA u v hl hn
    have h₃ := div_le_div₀ he' h₁ (show 0 < (1+l)*(1+n)/ξ p l n by positivity) h₂
    have hi {x y : ℝ} (r : Pair p x y) :
        (1-1/ξ p x y)/((1+x)*(1+y)/ξ p x y) = -D p x y := by
      have hx := r.pos
      have hy := r.high
      have hz := ξ_pos hq hk r.pos (r.lower.trans r.upper)
      rw [(divided hq hk r).1]
      field_simp
      ring
    rwa [hi u,hi v,neg_le_neg_iff] at h₃
  right
  have hi {x y : ℝ} (r : Pair p x y) : D p x y/T p x y =
      ((1-ξ p x y)/(p.A+ξ p x y))*((p.A-x)/(1+x))*((y-p.A)/(1+y)) := by
    rw [(divided hq hk r).1,(divided hq hk r).2]
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring
  rw [hi v,hi u]
  have hf : 0 < 1-ξ p L N := sub_pos.mpr (hξ.trans_lt he)
  have hh := sub_pos.mpr v.lower
  have hh' := sub_pos.mpr u.lower
  have ho := sub_pos.mpr v.upper
  have h₁ : (1-ξ p l n)/(p.A+ξ p l n) ≤ (1-ξ p L N)/(p.A+ξ p L N) :=
    div_le_div₀ hf.le (by linarith) (by positivity) (by linarith)
  have h₂ : (p.A-l)/(1+l) ≤ (p.A-L)/(1+L) :=
    div_le_div₀ hh'.le (by linarith) (by positivity) (by linarith)
  have h₃ : (n-p.A)/(1+n) ≤ (N-p.A)/(1+N) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hn,mul_pos hA' (sub_pos.mpr hn)]
  exact mul_le_mul (mul_le_mul h₁ h₂ (by positivity) (by positivity)) h₃
    (by positivity) (by positivity)

theorem T_order (hp : p.saddleRange) (hq : 0 < p.q) (hk : 0 < p.k)
    (hm : 2 ≤ m p) (hA : 2 ≤ p.A) {l n L N : ℝ}
    (u : Pair p L N) (v : Pair p l n) (hl : L < l) (hn : n < N) :
    0 < T p L N ∧ T p L N < T p l n := by
  have hz := ξ_pos hq hk u.pos (u.lower.trans u.upper)
  have hξ := ξ_earlier hp hq hm hA u v hl
  have h₁ := sub_pos.mpr v.lower
  have h₂ := sub_pos.mpr v.upper
  have h₃ := sub_pos.mpr u.lower
  have h₄ := sub_pos.mpr u.upper
  have hA' := hp.1
  have he : (p.A-l)*(n-p.A) < (p.A-L)*(N-p.A) := by gcongr
  rw [(divided hq hk u).2,(divided hq hk v).2]
  exact ⟨by positivity,(div_lt_div_of_pos_left (add_pos hA' hz) (mul_pos h₁ h₂) he).trans_le
    (div_le_div_of_nonneg_right (by linarith) (mul_pos h₁ h₂).le)⟩

end
end FourCycles.SinhPair
