module

public import FourCycles.FoldedSlope
public import FourCycles.LargeTriangles

@[expose] public section

/-!
# Ratios of the paired ordinates for q < −1 (§7.3)

Endpoint corrections to the common height replace weighted
integration. The last comparison tilts by (s−1)/(s−b), where
b=(k−2)x/k. Clearing the derivative leaves a positive square.
-/

open Set
noncomputable section
namespace FourCycles.DoubleParams

variable (p : DoubleParams)

private theorem comparison (hp : p.regular) {x y a k : ℝ} (hx : 1 < x)
    (hy : x < y) (he : p.F y ≤ p.F x) (hk : 0 < k) (ha : a ≤ x)
    (hw : ∀ s ∈ Icc x y, 0 ≤ (s-a)*p.weight' s+(2-k)*p.weight s) :
    a+(k-1)*y ≤ k*p.K := by
  by_contra! ht
  have hv := sub_pos.mpr ht
  let f := fun s => k*p.F s-(s-a)*(s-y)*p.weight s
  have hf (s : ℝ) (hs : s ∈ Icc x y) :
      HasDerivAt f ((a+(k-1)*y-k*p.K)*p.weight s +
        (y-s)*((s-a)*p.weight' s+(2-k)*p.weight s)) s := by
    have h := zero_lt_one.trans (hx.trans_le hs.1)
    refine (((p.F_deriv hp h).const_mul k).sub
      ((((hasDerivAt_id' s).sub_const a).mul ((hasDerivAt_id' s).sub_const y)).mul
        (p.weight_deriv h))).congr_deriv ?_
    dsimp [Fd,A,weight]
    ring
  have hpos (s : ℝ) (hs : x ≤ s) : 0 < p.weight s := by
    have h := hx.trans_le hs
    have h' := p.S_pos (zero_lt_one.trans h)
    unfold weight
    positivity
  have hm : StrictMonoOn f (Icc x y) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun s hs => (hf s hs).continuousAt.continuousWithinAt)
    intro s hs
    have h := interior_subset hs
    rw [(hf s h).deriv]
    exact add_pos_of_pos_of_nonneg (mul_pos hv (hpos _ h.1)) (mul_nonneg (sub_nonneg.mpr h.2) (hw _ h))
  have hh := hm ⟨le_rfl,hy.le⟩ ⟨hy.le,le_rfl⟩ hy
  have hh' := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha) (sub_nonpos.mpr hy.le)) (hpos _ le_rfl).le
  unfold f at hh
  linarith only [hh,hh',mul_le_mul_of_nonneg_left he hk.le]

variable (hp : p.regular) (hq : p.q < -1) {x y : ℝ} (hx : 1 < x) (hl : x < p.K) (hr : p.K < y)
  (he : p.F y ≤ p.F x)
include hp hq hx hl hr he

theorem large_ratio :
    y-p.K ≤ p.K-x ∧ p.k*(y-p.K) ≤ y := by
  have hk : 2 < p.k := by unfold k; linarith
  have h₁ := p.comparison hp hx (hl.trans hr) he (by norm_num : (0:ℝ) < 2) (le_refl x) (by
    intro s hs
    have hs' := hx.trans_le hs.1
    have ha := p.S_pos (zero_lt_one.trans hs')
    have hh : 0 < (p.k-2)*s+3-p.k := by linarith only [mul_pos (sub_pos.mpr hk) (sub_pos.mpr hs')]
    have hb := sub_nonneg.mpr hs.1
    unfold weight'
    simp only [sub_self,zero_mul,add_zero]
    positivity)
  have h₂ := p.comparison hp hx (hl.trans hr) he (by linarith : 0 < p.k)
    (zero_lt_one.trans hx).le (by
      intro s hs
      have h := zero_lt_one.trans (hx.trans_le hs.1)
      rw [show (s-0)*p.weight' s+(2-p.k)*p.weight s = p.S s / s^3 by
        unfold weight' weight; field_simp; ring]
      exact (div_pos (p.S_pos h) (pow_pos h _)).le)
  constructor <;> linarith only [h₁,h₂]

theorem sharp_ratio (hb : (p.k-2)*x ≤ p.k) :
    (p.k-1)*(y-x)*(y-p.K) ≤ y*(p.K-x) := by
  have hk : 2 < p.k := by unfold k; linarith
  have hy := hl.trans hr
  let b := (p.k-2)*x/p.k
  have hb' : b ≤ 1 := (div_le_one (by linarith)).mpr hb
  let D := p.k*y-(p.k-1)*x
  let P := (p.k-1)*y-(p.k-2)*x
  have hd : 0 < D := by unfold D; linarith only [hx,mul_pos (by linarith : 0 < p.k) (sub_pos.mpr hy)]
  by_contra! hn
  have hh : 0 < P*y-D*p.K := by unfold P D; linarith only [hn]
  let G := fun s => p.S s*(s-y)*(D*s-P*x)/(p.k*s^2)
  have hG (s : ℝ) (hs : x ≤ s) : HasDerivAt G (p.S s/s^3*(s-b)*(D*s-P*y)) s := by
    have h := zero_lt_one.trans (hx.trans_le hs)
    have h' := ((p.S_deriv h).mul ((hasDerivAt_id' s).sub_const y)).mul
      (((hasDerivAt_id' s).const_mul D).sub_const (P*x))
    refine (h'.div (((hasDerivAt_id' s).pow 2).const_mul p.k)
      (by dsimp; positivity)).congr_deriv ?_
    dsimp
    unfold b
    field_simp
    unfold P D
    ring
  let f := fun s => D*(p.K-b)*p.F s-(p.K-1)*G s
  have hf (s : ℝ) (hs : x ≤ s) : HasDerivAt f (p.S s/s^3*
      (D*(1-b)*(s-p.K)^2+(P*y-D*p.K)*(p.K-1)*(s-b))) s := by
    have h := zero_lt_one.trans (hx.trans_le hs)
    refine (((p.F_deriv hp h).const_mul _).sub ((hG s hs).const_mul _)).congr_deriv ?_
    unfold Fd A
    ring
  have hm : StrictMonoOn f (Icc x y) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun s hs => (hf s hs.1).continuousAt.continuousWithinAt)
    intro s hs
    have ht := (interior_subset hs).1
    have ht' := hx.trans_le ht
    have h₁ := hb'.trans_lt ht'
    have h₂ := p.S_pos (zero_lt_one.trans ht')
    have h₃ := hp.1
    rw [(hf s ht).deriv]
    positivity
  have h := hm ⟨le_rfl,hy.le⟩ ⟨hy.le,le_rfl⟩ hy
  have h₁ : G x < 0 := by
    have heq : D*x-P*x = x*(y-x) := by unfold D P; ring
    unfold G
    rw [heq]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (p.S_pos (zero_lt_one.trans hx)) (sub_neg.mpr hy)) (by positivity)) (by positivity)
  have h₂ : G y = 0 := by simp [G]
  unfold f at h
  rw [h₂,mul_zero,sub_zero] at h
  linarith only [h,mul_le_mul_of_nonneg_left he (mul_pos hd (sub_pos.mpr (hb'.trans_lt hp.1))).le,
    mul_neg_of_pos_of_neg (sub_pos.mpr hp.1) h₁]

theorem large_squares :
    4*p.k*(ZH x-ZH y)*(2*p.k-1-ZH y-ZH x) ≤
      y/(y-p.K)*(3*ZH y-2*p.k)^2 + x/(p.K-x)*(3*ZH x-2*p.k)^2 := by
  apply p.folded_squares (by linarith) hx hl hr
  intro a b hb hab hs hk ht hz
  obtain ⟨hr₁,hr₂⟩ := p.large_ratio hp hq hx hl hr he
  let R := (p.K-x)/(y-p.K)
  have hy := hx.trans (hl.trans hr)
  have hr' : 0 < y-p.K := sub_pos.mpr hr
  have h₁ : 1 ≤ R := (one_le_div hr').mpr hr₁
  let u := 2*(-p.q)-1
  have hu : 0 < u := by unfold u; linarith
  have hax : u*a*(x-1)=1 := by
    have heq := (div_eq_iff (sub_pos.mpr hx).ne').mp ht
    unfold u
    linarith only [heq]
  have hby : u*b*(y-1)=1 := by
    have heq := (div_eq_iff (sub_pos.mpr hy).ne').mp hz
    unfold u
    linarith only [heq]
  have h₀ : a*(x-1) = b*(y-1) := by
    apply mul_left_cancel₀ hu.ne'
    linarith only [hax,hby]
  let X := a*(1+u*b)
  have ha := hb.trans hab
  have hX : 0 < X := by unfold X; positivity
  have hrel : (a-b)*y = X*(y-x) := by
    unfold X
    linear_combination (1+u*b)*h₀ + (b-a)*hby
  have hR : (1+R)*(y-p.K) = y-x := by unfold R; field_simp; ring
  have hR' : R*(y-p.K) = p.K-x := div_mul_cancel₀ _ hr'.ne'
  apply Triangles.large hb hab hs (by linarith) h₁
  · rw [mul_assoc (1+R)]
    change p.k*(a-b) ≤ (1+R)*X
    apply (mul_le_mul_iff_left₀ hr').mp
    have hh := mul_le_mul_of_nonneg_right hr₂ (sub_nonneg.mpr hab.le)
    have hh' := congrArg (X*·) hR
    linarith only [hh,hrel,hh']
  intro ht'
  have hδ : (p.k-2)*x ≤ p.k := by
    have hh := mul_lt_mul_of_pos_right ht' (mul_pos hu (sub_pos.mpr hx))
    unfold u at hh hax
    unfold k
    linarith only [hh,hax,hx]
  have hh := p.sharp_ratio hp hq hx hl hr he hδ
  rw [mul_assoc R]
  change (-p.q)*(a-b) ≤ R*X
  apply (mul_le_mul_iff_left₀ (mul_pos (zero_lt_one.trans hy) hr')).mp
  have hi := mul_le_mul_of_nonneg_right hh hX.le
  unfold k at hi
  linarith only [hi,congrArg (fun s => s*y*X) hR',congrArg (fun s => (-p.q)*s*(y-p.K)) hrel]

omit hp hq hx hl hr he in
private theorem mixed_poly {z k t : ℝ} (hz : 1 < z) (hk : z < k) (ht : k ≤ t) :
    0 ≤ 4*k*(k-z)*(1-k+z)*(t-z) + ((k-1)*(t-z)+z*(t-1))*(3*z-2*k)^2 +
      k*t^2*(z-1) := by
  obtain ⟨c,hc,rfl⟩ : ∃ c : ℝ, 0 ≤ c ∧ t = k+c := ⟨_,sub_nonneg.mpr ht,by ring⟩
  obtain ⟨b,hb,rfl⟩ : ∃ b : ℝ, 0 < b ∧ k = z+b := ⟨_,sub_pos.mpr hk,by ring⟩
  obtain ⟨a,ha,rfl⟩ : ∃ a : ℝ, 0 < a ∧ z = 1+a := ⟨_,sub_pos.mpr hz,by ring⟩
  apply le_trans (by positivity : 0 ≤ a*(b-c)^2+2*a*c*(a-b)^2)
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem mixed_contact (hL : p.L < -1/(4*(1+2*p.q)^2)) (hu : p.U ≤ 0) (hv : p.V ≤ 0)
    (hz : ZH y < p.k) (ht : p.k ≤ ZH x) (ho : p.D y < 0) :
    p.slope x < p.slope y := by
  let t := ZH x
  let z := ZH y
  let k := p.k
  have hy := hx.trans (hl.trans hr)
  have hz' : 1 < z := above_one hy
  have hk : 1 < k := hz'.trans hz
  have ht' : 1 < t := hk.trans_le ht
  have htz : 0 < t-z := sub_pos.mpr (hz.trans_le ht)
  have hk' : k*(x-1) ≤ x := (le_div_iff₀ (sub_pos.mpr hx)).mp ht
  have h₁ := p.sharp_ratio hp hq hx hl hr he (by linarith only [hk',hx] : (k-2)*x ≤ k)
  have hx' := (sub_pos.mpr hx).ne'
  have hy' := (sub_pos.mpr hy).ne'
  have hxy := sub_pos.mpr (hl.trans hr)
  have hr' := sub_pos.mpr hr
  have hl' := sub_pos.mpr hl
  have hi : t*(z-1) ≤ x/(p.K-x)*(t-z) := by
    have h : t*(z-1) = x/(y-x)*(t-z) := by
      unfold t z ZH
      field_simp
      ring
    rw [h]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (zero_lt_one.trans hx).le hl' (sub_le_sub_right hr.le _)) htz.le
  have hh : (k-1)*(t-z)+z*(t-1) ≤ y/(y-p.K)*(t-z) := by
    have h : z*(t-1) = y/(y-x)*(t-z) := by
      unfold t z ZH
      field_simp
      ring
    rw [h,←add_mul]
    apply mul_le_mul_of_nonneg_right _ htz.le
    field_simp
    change (k-1)*(y-x)*(y-p.K) ≤ _ at h₁
    linarith only [h₁]
  have hgap : 0 ≤ 4*k*(k-z)*(1-k+z)+y/(y-p.K)*(3*z-2*k)^2+k*t*x/(p.K-x) := by
    apply nonneg_of_mul_nonneg_left _ htz
    have hp₁ := mul_le_mul_of_nonneg_right hh (sq_nonneg (3*z-2*k))
    have hp₂ := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ k*t)
    have hpos : 0 ≤ 4*k*(k-z)*(1-k+z)*(t-z)+((k-1)*(t-z)+z*(t-1))*(3*z-2*k)^2+
        k*t^2*(z-1) := mixed_poly hz' hz ht
    rw [mul_div_assoc]
    linarith only [hp₁,hp₂,hpos]
  have hB : p.B x ≤ p.L := by
    have hnut : 0 ≤ p.q*x+p.k := by unfold k DoubleParams.k at hk'; unfold DoubleParams.k; linarith only [hk']
    have hnut' : 0 ≤ p.q*x+p.k*p.K := by
      have h := mul_lt_mul_of_pos_left hp.1 (show 0 < p.k from zero_lt_one.trans hk)
      linarith only [hnut,h]
    have hb : 0 ≤ p.b 1 x := by unfold b; simp only [mul_one]; positivity
    have hb' : 0 ≤ p.b p.K x := by unfold b; positivity
    unfold B
    linarith only [mul_nonpos_of_nonpos_of_nonneg hu hb,mul_nonpos_of_nonpos_of_nonneg hv hb']
  let P := (1+2*p.q)^2
  have hP : 0 < P := sq_pos_of_ne_zero hp.2.2.2.2
  have hs : p.slope x = p.γ+t*x/(p.K-x)*p.B x := by
    unfold slope t ZH A
    field_simp [(sub_neg.mpr hl).ne]
    ring
  have hi' : p.slope x < p.γ+t*x/(p.K-x)*(-1/(4*P)) := by
    rw [hs,add_lt_add_iff_left]
    exact mul_lt_mul_of_pos_left (hB.trans_lt hL) (by positivity)
  have ho' := sub_pos.mp (pos_of_mul_pos_right (p.shell_slope hp hL hv hy hr.ne' ho hz)
    (p.A_high hp.1 hr).le)
  refine (hi'.trans_le ?_).trans ho'
  have hf : p.shellSlope y - (p.γ+t*x/(p.K-x)*(-1/(4*P))) =
      (4*k*(k-z)*(1-k+z)+y/(y-p.K)*(3*z-2*k)^2+k*t*x/(p.K-x))/(4*P*k) := by
    change p.γ+(k-z)*(1-k+z)/P+y/(y-p.K)*(3*z-2*k)^2/(4*(P*k)) - _ = _
    field_simp
    ring
  exact sub_nonneg.mp (hf.symm ▸ div_nonneg hgap (by positivity))

theorem large_contact (hL : p.L < -1/(4*(1+2*p.q)^2)) (hu : p.U ≤ 0) (hv : p.V ≤ 0)
    (hi : p.D x < 0) (ho : p.D y < 0) : p.slope x < p.slope y := by
  have hQ : p.q < 0 := by linarith
  have hy := hp.1.trans hr
  have hz := ZH_decr hx hy (hl.trans hr)
  have hx' := p.A_middle ⟨hx,hl⟩
  have hy' := p.A_high hp.1 hr
  rcases le_or_gt p.k (ZH x) with ht | ht
  · rcases le_or_gt p.k (ZH y) with hz | hz
    · have hn := p.L_neg hp hL
      exact (p.slope_lt (zero_lt_one.trans hx)
        (mul_pos_of_neg_of_neg hx' (p.small_B_neg hp hn hQ hu hv hx ht))).trans
        (p.slope_gt (zero_lt_one.trans hy)
          (mul_neg_of_pos_of_neg hy' (p.small_B_neg hp hn hQ hu hv hy hz)))
    exact p.mixed_contact hp hq hx hl hr he hL hu hv hz ht ho
  have ha := sub_neg.mp (neg_of_mul_pos_right (p.shell_slope hp hL hv hx hl.ne hi ht) hx'.le)
  have hb := sub_pos.mp (pos_of_mul_pos_right (p.shell_slope hp hL hv hy hr.ne' ho (hz.trans ht)) hy'.le)
  exact (ha.trans_le (p.shell_order hp hQ (p.large_squares hp hq hx hl hr he))).trans hb

omit hp hq hx hl hr he
theorem Graph.all_negative_repels {p : DoubleParams} {m : ℝ} (g : Graph p m) (hp : p.regular)
    (hQ : p.q < 0) (hl : p.L < -1/(4*(1+2*p.q)^2))
    (hm : p.K ≤ m) (hu : p.U ≤ 0) (hv : p.V ≤ 0) : 0 < g.exponent := by
  rcases lt_or_gt_of_ne hp.2.2.2.1 with hq | hq
  swap
  · exact g.negative_repels hp hq hQ hl hm hu hv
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
  exact p.large_contact hp hq (hr.trans hz.1) hz.2 hi.1 hF.ge hl hu hv (hD z hz) (hd ▸ hD z hz)

end FourCycles.DoubleParams
