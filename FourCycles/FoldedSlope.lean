module

public import FourCycles.FiveTriangles
public import FourCycles.DoubleSmall

@[expose] public section

/-!
# Comparison across the upper damping root (§7.3)

Equality of heights bounds the ratio of the two distances. This
controls the possibly adverse order of the two quadratic terms
in the completion of squares.
-/

open Set
noncomputable section
namespace FourCycles.DoubleParams

variable (p : DoubleParams)

def weight (x : ℝ) := (x-1)*p.S x/x^3
def weight' (x : ℝ) := p.S x*((p.k-2)*x+3-p.k)/x^4

theorem weight_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt p.weight (p.weight' x) x := by
  refine ((((hasDerivAt_id' x).sub_const 1).mul (p.S_deriv hx)).div
    ((hasDerivAt_id' x).pow 3) (pow_ne_zero _ hx.ne')).congr_deriv ?_
  dsimp [weight']
  field_simp
  ring

/-- The primitive correction vanishes at both ends and avoids
integrating the singular reference density. -/
theorem middle_ratio (hp : p.regular) (hq : -1 < p.q) (hQ : p.q < 0)
    {x y : ℝ} (hx : 1 < x) (hy : x < y) (he : p.F y ≤ p.F x) :
    (-p.q)*(y-p.K) ≤ p.K-x := by
  have hk : 0 < p.k := sub_pos.mpr (hQ.trans zero_lt_one)
  by_contra! hn
  have hv : 0 < x+(p.k-1)*y-p.k*p.K := by unfold k; linarith only [hn]
  let f := fun s => p.k*p.F s-(s-x)*(s-y)*p.weight s
  have hf (s : ℝ) (hs : s ∈ Icc x y) :
      HasDerivAt f ((x+(p.k-1)*y-p.k*p.K)*p.weight s +
        (y-s)*((s-x)*p.weight' s+(2-p.k)*p.weight s)) s := by
    have ht := zero_lt_one.trans (hx.trans_le hs.1)
    refine (((p.F_deriv hp ht).const_mul p.k).sub
      ((((hasDerivAt_id' s).sub_const x).mul ((hasDerivAt_id' s).sub_const y)).mul
        (p.weight_deriv ht))).congr_deriv ?_
    dsimp [Fd,A,weight]
    ring
  have hm : StrictMonoOn f (Icc x y) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun s hs => (hf s hs).continuousAt.continuousWithinAt)
    intro s hs
    have hs' := interior_subset hs
    have ht := hx.trans_le hs'.1
    have hu := p.S_pos (zero_lt_one.trans ht)
    have h₁ : 0 ≤ 2-p.k := by unfold k; linarith
    have ha := sub_nonneg.mpr hs'.1
    have hb := sub_nonneg.mpr hs'.2
    have hh : (s-x)*p.weight' s+(2-p.k)*p.weight s =
        (s-x+(2-p.k)*x*(s-1))*p.S s/s^4 := by
      unfold weight weight'
      field_simp
      ring
    rw [(hf s hs').deriv,hh,weight]
    positivity
  have hh := hm ⟨le_rfl,hy.le⟩ ⟨hy.le,le_rfl⟩ hy
  simp only [f,sub_self,mul_zero,zero_mul,sub_zero] at hh
  exact hh.not_ge (mul_le_mul_of_nonneg_left he hk.le)

private theorem folded_test {t z k r : ℝ} (hz : 1 < z) (ht : z < t)
    (hk : 0 < k) (hr : 0 < r)
    (h : ∀ a b, 0 < b → b < a → a+b < 1 → 1/2 < k →
      t = 1+(2*k-1)*a → z = 1+(2*k-1)*b → 0 ≤ Triangles.S a b 1 k 1 r) :
    4*(1+k)*(t-z)*(1+2*k-z-t) ≤
      (1+r)*z*(t-1)/(t-z)*(3*z-2*(1+k))^2 +
      (1+1/r)*t*(z-1)/(t-z)*(3*t-2*(1+k))^2 := by
  have h₀ := hz.trans ht
  rcases le_or_gt (1+2*k-z-t) 0 with hn | hn
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn).trans (by positivity)
  have hq : 1/2 < k := by linarith
  have hd : 0 < 2*k-1 := by linarith
  let a := (t-1)/(2*k-1)
  let b := (z-1)/(2*k-1)
  have hb : 0 < b := by unfold b; positivity
  have hab : b < a := div_lt_div_of_pos_right (sub_lt_sub_right ht 1) hd
  have hs : a+b < 1 := by
    unfold a b
    rw [←add_div,div_lt_one hd]
    linarith
  have ha' : t = 1+(2*k-1)*a := by unfold a; field_simp; ring
  have hb' : z = 1+(2*k-1)*b := by unfold b; field_simp; ring
  have hi := h a b hb hab hs hq ha' hb'
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ (mul_pos hr (sub_pos.mpr ht))
  convert! mul_nonneg (pow_nonneg hd.le 3) hi using 1
  unfold Triangles.S Triangles.I Triangles.L
  rw [show 3*z-2*(1+k) = (2*k-1)*(3*b-1) by rw [hb']; ring,
    show 3*t-2*(1+k) = (2*k-1)*(3*a-1) by rw [ha']; ring,
    show 1+2*k-z-t = (2*k-1)*(1-a-b) by rw [ha',hb']; ring]
  field_simp [(sub_pos.mpr ht).ne']
  rw [ha',hb']
  generalize 2*k-1 = u
  ring

theorem folded_squares (hQ : p.q < 0)
    {x y : ℝ} (hx : 1 < x) (hl : x < p.K) (hr : p.K < y)
    (hT : ∀ a b, 0 < b → b < a → a+b < 1 → 1/2 < -p.q →
      ZH x = 1+(2*(-p.q)-1)*a → ZH y = 1+(2*(-p.q)-1)*b →
      0 ≤ Triangles.S a b 1 (-p.q) 1 ((p.K-x)/(y-p.K))) :
    4*p.k*(ZH x-ZH y)*(2*p.k-1-ZH y-ZH x) ≤
      y/(y-p.K)*(3*ZH y-2*p.k)^2 + x/(p.K-x)*(3*ZH x-2*p.k)^2 := by
  have hy := hx.trans (hl.trans hr)
  let r := (p.K-x)/(y-p.K)
  have hpos : 0 < r := div_pos (sub_pos.mpr hl) (sub_pos.mpr hr)
  have hz := ZH_decr hx hy (hl.trans hr)
  have h₁ : (1+r)*ZH y*(ZH x-1)/(ZH x-ZH y) = y/(y-p.K) := by
    apply (div_eq_iff (sub_pos.mpr hz).ne').mpr
    unfold ZH r
    field_simp [(sub_pos.mpr hx).ne',(sub_pos.mpr hy).ne',(sub_pos.mpr hl).ne',(sub_pos.mpr hr).ne']
    ring
  have h₂ : (1+1/r)*ZH x*(ZH y-1)/(ZH x-ZH y) = x/(p.K-x) := by
    apply (div_eq_iff (sub_pos.mpr hz).ne').mpr
    unfold ZH r
    field_simp [(sub_pos.mpr hx).ne',(sub_pos.mpr hy).ne',(sub_pos.mpr hl).ne',(sub_pos.mpr hr).ne']
    ring
  have h := folded_test (above_one hy) hz (neg_pos.mpr hQ) hpos hT
  rwa [h₁,h₂,show 1 + -p.q = p.k from rfl,show 1+2*(-p.q) = 2*p.k-1 by unfold k; ring] at h

theorem middle_squares (hp : p.regular) (hq : -1 < p.q) (hQ : p.q < 0)
    {x y : ℝ} (hx : 1 < x) (hl : x < p.K) (hr : p.K < y) (he : p.F y ≤ p.F x) :
    4*p.k*(ZH x-ZH y)*(2*p.k-1-ZH y-ZH x) ≤
      y/(y-p.K)*(3*ZH y-2*p.k)^2 + x/(p.K-x)*(3*ZH x-2*p.k)^2 := by
  have hbound : -p.q ≤ (p.K-x)/(y-p.K) := (le_div_iff₀ (sub_pos.mpr hr)).mpr
    (p.middle_ratio hp hq hQ hx (hl.trans hr) he)
  exact p.folded_squares hQ hx hl hr
    (fun a b hb hab hs hk _ _ => Triangles.middle hb.le hab.le hs.le hk.le (by linarith) hbound)

def shellSlope (y : ℝ) := p.baseSlope (ZH y) +
  y/(y-p.K)*(3*ZH y-2*p.k)^2/(4*((1+2*p.q)^2*p.k))

theorem shell_slope (hp : p.regular) (hl : p.L < -1/(4*(1+2*p.q)^2))
    (hv : p.V ≤ 0) {y : ℝ} (hy : 1 < y) (hn : y ≠ p.K) (hd : p.D y < 0)
    (hz : ZH y < p.k) : 0 < p.A y * (p.slope y-p.shellSlope y) := by
  have h := p.small_square_bound hp hl hv hy hn hd hz
  have he : p.A y * (p.slope y-p.shellSlope y) =
      p.A y * (p.slope y-p.baseSlope (ZH y)) -
      y*(y-1)*(3*ZH y-2*p.k)^2/(4*((1+2*p.q)^2*p.k)) := by
    have hn' := sub_ne_zero.mpr hn
    unfold A shellSlope
    generalize 4*((1+2*p.q)^2*p.k) = c
    field_simp
    ring
  exact he.symm ▸ sub_pos.mpr h

theorem shell_order (hp : p.regular) (hQ : p.q < 0) {x y : ℝ}
    (h : 4*p.k*(ZH x-ZH y)*(2*p.k-1-ZH y-ZH x) ≤
      y/(y-p.K)*(3*ZH y-2*p.k)^2 + x/(p.K-x)*(3*ZH x-2*p.k)^2) :
    p.shellSlope x ≤ p.shellSlope y := by
  have hk : 0 < p.k := sub_pos.mpr (hQ.trans zero_lt_one)
  have hn := hp.2.2.2.2
  have he : p.shellSlope y-p.shellSlope x =
      (y/(y-p.K)*(3*ZH y-2*p.k)^2+x/(p.K-x)*(3*ZH x-2*p.k)^2-
        4*p.k*(ZH x-ZH y)*(2*p.k-1-ZH y-ZH x))/(4*((1+2*p.q)^2*p.k)) := by
    unfold shellSlope baseSlope
    rw [show p.K-x = -(x-p.K) by ring,div_neg]
    generalize y/(y-p.K) = u, x/(x-p.K) = v
    field_simp
    ring
  exact sub_nonneg.mp (he.symm ▸ div_nonneg (sub_nonneg.mpr h) (by positivity))

theorem middle_contact (hp : p.regular) (hq : -1 < p.q) (hQ : p.q < 0)
    (hL : p.L < -1/(4*(1+2*p.q)^2)) (hu : p.U ≤ 0) (hv : p.V ≤ 0)
    {x y : ℝ} (hx : 1 < x) (hl : x < p.K) (hr : p.K < y) (he : p.F y ≤ p.F x)
    (hi : p.D x < 0) (ho : p.D y < 0) : p.slope x < p.slope y := by
  have hy := hp.1.trans hr
  have hz := ZH_decr hx hy (hl.trans hr)
  have hx' := p.A_middle ⟨hx,hl⟩
  have hy' := p.A_high hp.1 hr
  rcases le_or_gt p.k (ZH x) with ht | ht
  · have hs := p.slope_lt (zero_lt_one.trans hx)
      (mul_pos_of_neg_of_neg hx' (p.small_B_neg hp (p.L_neg hp hL) hQ hu hv hx ht))
    have hb := sub_pos.mp (pos_of_mul_pos_right (p.clamped_sign hp hL hQ hu hv hy hr.ne' ho) hy'.le)
    refine (hs.trans_le ?_).trans hb
    unfold clamped baseSlope
    apply le_add_of_nonneg_right
    have hk : 1 < p.k := by unfold k; linarith
    have hm := lt_min hk (above_one hy)
    have h₁ := sub_nonneg.mpr (min_le_left p.k (ZH y))
    have h₂ : 0 < 1-p.k+min p.k (ZH y) := by
      have h : p.k < 2 := by unfold k; linarith
      linarith
    positivity
  have ha := sub_neg.mp (neg_of_mul_pos_right (p.shell_slope hp hL hv hx hl.ne hi ht) hx'.le)
  have hb := sub_pos.mp (pos_of_mul_pos_right (p.shell_slope hp hL hv hy hr.ne' ho (hz.trans ht)) hy'.le)
  exact (ha.trans_le (p.shell_order hp hQ (p.middle_squares hp hq hQ hx hl hr he))).trans hb

theorem Graph.negative_repels {p : DoubleParams} {m : ℝ} (g : Graph p m) (hp : p.regular)
    (hq : -1 < p.q) (hQ : p.q < 0) (hl : p.L < -1/(4*(1+2*p.q)^2))
    (hm : p.K ≤ m) (hu : p.U ≤ 0) (hv : p.V ≤ 0) : 0 < g.exponent := by
  obtain ⟨h,hr⟩ := g.high_only hp (hp.1.trans_le hm) hu
  have hD (z : ℝ) (hz : z ∈ Ioo g.l p.K) : p.D z < 0 := by
    exact mul_neg_of_pos_of_neg (p.S_pos (g.lp.trans hz.1))
      (div_neg_of_pos_of_neg (g.below _ ⟨hz.1.le,hz.2.trans_le hm⟩)
        (p.A_middle ⟨hr.trans hz.1,hz.2⟩))
  apply sub_pos.mpr
  refine h.repels_of_contacts hp ?_ ?_
  · intro z hz
    have hh := p.clamped_sign hp hl hQ hu hv (hr.trans hz.1) hz.2.ne (hD z hz)
    have hb := sub_neg.mp (neg_of_mul_pos_right hh (p.A_middle ⟨hr.trans hz.1,hz.2⟩).le)
    exact hb.trans_le (p.base_quarter hp _)
  intro z hz u hi hF hd
  exact p.middle_contact hp hq hQ hl hu hv (hr.trans hz.1) hz.2 hi.1 hF.ge (hD z hz) (hd ▸ hD z hz)

end FourCycles.DoubleParams
