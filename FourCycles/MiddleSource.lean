module

public import FourCycles.DoublePerko
public import FourCycles.LowRayCurve

@[expose] public section

/-!
# Neutral returns at a source between the two damping roots

When one residue is negative, the disk has a single active pair.
In the fractional linear coordinate the slope after subtracting
gamma and dividing by the square of that coordinate decreases
strictly on both wings.
-/

open Set Filter
open scoped Topology
noncomputable section
namespace FourCycles.DoubleParams

open Response.Order (Varying Curve velocity)
variable {r : ℝ}

/-- Along duration, the unmarked exterior input decreases. The
marked input increases as long as it is below the threshold. -/
structure SourceInput (r : ℝ) (i e : ℝ → ℝ) : Prop where
  low : ∀ t ∈ Ioo 0 r, e t ≤ 1/4
  switch : ∀ s t, 0 < s → s < t → t < r → e s ≤ i s → e t < i t

theorem SourceInput.compare_order (e i : Varying r) (hr : 0<r) (he : e.low)
    (hle : ∀ t ∈ Ioc 0 r, i.z t ≤ e.z t) (hlt : ∃ t ∈ Ioo 0 r, i.z t < e.z t) :
    e.T r < i.T r := by
  have hr' : r ∈ Ioc 0 r := ⟨hr,le_rfl⟩
  have hb (t : ℝ) (ht : t ∈ Ioc 0 r) := e.of_above_star ht (he.T_le e ht)
  have hdiff (t : ℝ) : i.difference e t - 1/(2*i.z t)*(i.T t-e.T t) =
      velocity t (e.T t) (i.z t)-velocity t (e.T t) (e.z t) := by
    unfold Varying.difference velocity
    ring
  apply (i.compare e i hr' (by
    intro t ht
    have hv := Ioo_subset_Ioc_self ht
    rw [←sub_nonneg,hdiff t,sub_nonneg]
    exact (hb t hv).antitoneOn (i.zmem t hv) (e.zmem t hv) (hle t hv))).2
  obtain ⟨t,ht,ht'⟩ := hlt
  have hv := Ioo_subset_Ioc_self ht
  refine ⟨t,ht,?_⟩
  rw [←sub_pos,hdiff t,sub_pos]
  exact hb t hv (i.zmem t hv) (e.zmem t hv) ht'

theorem SourceInput.compare {b : ℝ} (e : Varying r) (i : Varying b) (hr : 0 < r)
    (heq : r = b) (h : SourceInput r i.input e.input) (hz : i.z r = e.z r) : e.T r < i.T r := by
  subst b
  have hr' : r ∈ Ioc 0 r := ⟨hr,le_rfl⟩
  have hsw : i.toCurve.Upward e.toCurve :=
    fun s t hs hst ht he => (h.switch s t hs hst ht he.le).le
  have hle := i.toCurve.before_switch e.toCurve hsw hr' hz.le
  have hlt : ∃ t ∈ Ioo 0 r, i.z t < e.z t := by
    by_contra! hn
    have he := response_input_agree i.toCurve e.toCurve
      (fun t ht => le_antisymm (hle t (Ioo_subset_Ioc_self ht)) (hn t ht))
    obtain ⟨t,ht,ht'⟩ := exists_between hr
    obtain ⟨s,hs,hst⟩ := exists_between ht
    exact (he t ⟨ht,ht'⟩).not_gt (h.switch s t hs hst ht' (he s ⟨hs,hst.trans ht'⟩).ge)
  exact SourceInput.compare_order e i hr h.low hle hlt

def corrPole (a b c x : ℝ) := (a-x)*(b+c*x)/x^3

theorem corrPole_decreases {a b c x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hxy : x < y) (hy : y < a) (hz : y < 0 ∨ 0 < x) (hx' : 0 < b+c*x) (hy' : 0 < b+c*y) :
    corrPole a b c y < corrPole a b c x := by
  have hd (s : ℝ) (hs : s ∈ Icc x y) : deriv (corrPole a b c) s < 0 := by
    have h₀ : s ≠ 0 := hz.elim (fun hn => (hs.2.trans_lt hn).ne) (fun hp => (hp.trans_le hs.1).ne')
    have h₁ := sub_pos.mpr (hs.2.trans_lt hy)
    have h₂ : 0 < b+c*s := by
      rcases le_total 0 c with h | h
      · linarith only [hx',mul_le_mul_of_nonneg_left hs.1 h]
      · linarith only [hy',mul_le_mul_of_nonpos_left hs.2 h]
    have he : HasDerivAt (corrPole a b c) (-(a*(b+c*s) + (a-s)*b + (a-s)*(b+c*s))/s^4) s := by
      have hu := ((hasDerivAt_id' s).const_sub a).mul (((hasDerivAt_id' s).const_mul c).const_add b)
      refine (hu.div ((hasDerivAt_id' s).pow 3) (pow_ne_zero _ h₀)).congr_deriv ?_
      dsimp
      field_simp
      ring
    rw [he.deriv]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)
  have hm : StrictAntiOn (corrPole a b c) (Icc x y) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun s hs => (differentiableAt_of_deriv_ne_zero (hd s hs).ne).continuousAt.continuousWithinAt)
      (fun s hs => hd s (interior_subset hs))
  exact hm ⟨le_rfl,hxy.le⟩ ⟨hxy.le,le_rfl⟩ hxy

private theorem weighted_gap {x y a b : ℝ} (hx : 0 < x) (hxy : x < y) (hba : b < a)
    (hb : b ≤ 0) : y^2*b < x^2*a :=
  (mul_le_mul_of_nonpos_right (by nlinarith : x^2 ≤ y^2) hb).trans_lt
    (mul_lt_mul_of_pos_left hba (sq_pos_of_pos hx))

variable (p : DoubleParams)

def lowCorr (y : ℝ) := p.PL.A (p.ZL y) + p.U * corrPole (p.K-1) 1 p.q (y-1)
def highCorr (y : ℝ) := p.PH.A (ZH y) + p.V * corrPole (p.K-1) p.K (-p.q) (p.K-y)

theorem slope_low (hp : p.regular) {y : ℝ} (hy : y < p.K) (hn : y ≠ 1) :
    p.slope y = p.γ + (p.ZL y)^2 * p.lowCorr y := by
  rw [lowCorr,mul_add,←Inactive.Profile.Q,←p.Td_low hp.1 hy hn]
  unfold slope Td B b A ZL corrPole
  field_simp [sub_ne_zero.mpr hy.ne,sub_ne_zero.mpr hy.ne']
  unfold k
  ring

theorem slope_high (hp : p.regular) {y : ℝ} (hy : 1 < y) (hn : y ≠ p.K) :
    p.slope y = p.γ + (ZH y)^2 * p.highCorr y := by
  rw [highCorr,mul_add,←Inactive.Profile.Q,←p.Td_high hp.1 hy hn]
  unfold slope Td B b A ZH corrPole
  field_simp [sub_ne_zero.mpr hn.symm,sub_ne_zero.mpr hy.ne']
  unfold k
  ring

section
variable (hp : p.regular) (hq : 0 < p.q) (hQ : p.q < 1)
include hp hq hQ

omit hq in
theorem low_partial (hu : 0 < p.U) (hv : p.V < 0) (hd : 0 < p.PL.d) :
    (∀ y ∈ Ioo 0 1, p.slope y < p.γ) ∧
    (∀ x y : ℝ, 0 < 1+p.q*(x-1) → 0 < 1+p.q*(y-1) → 0 < x → x < y → y < p.K → (y < 1 ∨ 1 < x) →
      (p.slope y ≤ p.γ ∨ p.slope x ≤ p.γ) → p.slope y < p.slope x) := by
  let P := Inactive.Case.low hp hv
  have hi (x : ℝ) (hx : x ∈ Ioo 0 1) :
      0 < p.ZL x ∧ 0 < p.ZL x+p.PL.β ∧ p.ZL x < p.PL.α := by
    have hk := hp.1
    have hr : 0 < p.k := sub_pos.mpr hQ
    have h : 0 < p.ZL x := div_pos hx.1 (sub_pos.mpr (hx.2.trans hk))
    exact ⟨h,add_pos h (by dsimp [PL]; positivity),p.ZL_incr hk (hx.2.trans hk) hk hx.2⟩
  constructor
  · intro y hy
    have hi := hi y hy
    have hy' : 0 < 1+p.q*(y-1) := by
      linarith only [hy.1,mul_lt_mul_of_neg_right hQ (sub_neg.mpr hy.2)]
    have ha := p.PL.A_neg (p.PL.exterior P.pp hd hi.1 hi.2.1 hi.2.2)
    have hw : corrPole (p.K-1) 1 p.q (y-1) < 0 :=
      div_neg_of_pos_of_neg (mul_pos (by linarith [hp.1,hy.2]) hy')
        (Odd.pow_neg (by decide) (sub_neg.mpr hy.2))
    have hh : p.lowCorr y < 0 := add_neg ha (mul_neg_of_pos_of_neg hu hw)
    rw [p.slope_low hp (hy.2.trans hp.1) hy.2.ne,add_lt_iff_neg_left]
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos hi.1) hh
  intro x y hx₀ hy₀ hx hxy hy hr hs
  have hn := hr.elim (fun h => (hxy.trans h).ne) (fun h => h.ne')
  have hn' := hr.elim (fun h => h.ne) (fun h => (h.trans hxy).ne')
  have hZ := p.ZL_incr hp.1 (hxy.trans hy) hy hxy
  have hz : 0 < p.ZL x := div_pos hx (sub_pos.mpr (hxy.trans hy))
  have hm := p.PL.A_decr P.pp hd hZ (by
    rcases hr with h | h
    · exact .inl (hi _ ⟨hx.trans hxy,h⟩).2.2
    exact .inr (Inactive.Case.low_inner hp hv ⟨h,hxy.trans hy⟩).order)
  have hpol := corrPole_decreases (sub_pos.mpr hp.1) zero_lt_one (sub_lt_sub_right hxy 1)
    (sub_lt_sub_right hy 1) (hr.imp sub_neg.mpr sub_pos.mpr) hx₀ hy₀
  have hg : p.lowCorr y < p.lowCorr x := add_lt_add hm (mul_lt_mul_of_pos_left hpol hu)
  rw [p.slope_low hp hy hn',p.slope_low hp (hxy.trans hy) hn,add_lt_add_iff_left]
  apply weighted_gap hz hZ hg
  rw [p.slope_low hp hy hn',p.slope_low hp (hxy.trans hy) hn,add_le_iff_nonpos_right,add_le_iff_nonpos_right] at hs
  rcases hs with hs | hs
  · exact nonpos_of_mul_nonpos_right hs (sq_pos_of_pos (hz.trans hZ))
  exact hg.le.trans (nonpos_of_mul_nonpos_right hs (sq_pos_of_pos hz))

private theorem low_prop (hu : 0 < p.U) (hv : p.V < 0) (hd : 0 < p.PL.d) :
    (∀ y ∈ Ioo 0 1, p.slope y < p.γ) ∧
    (∀ x y : ℝ, 0 < x → x < y → y < p.K → (y < 1 ∨ 1 < x) →
      (p.slope y ≤ p.γ ∨ p.slope x ≤ p.γ) → p.slope y < p.slope x) := by
  obtain ⟨he,hi⟩ := p.low_partial hp hQ hu hv hd
  have hm (x : ℝ) (hx : 0 < x) : 0 < 1+p.q*(x-1) := by
    linarith only [mul_pos hq hx,hQ]
  exact ⟨he,fun x y hx hxy => hi x y (hm x hx) (hm y (hx.trans hxy)) hx hxy⟩

private theorem high_prop (hu : p.U < 0) (hv : 0 < p.V) (hd : 0 < p.PH.d) :
    (∀ y ∈ Ioi p.K, p.slope y < p.γ) ∧
    (∀ x y : ℝ, 1 < y → y < x → (p.K < y ∨ x < p.K) →
      (p.slope y ≤ p.γ ∨ p.slope x ≤ p.γ) → p.slope y < p.slope x) := by
  let P := Inactive.Case.high hp hu
  have hk := zero_lt_one.trans hp.1
  have h₁ (x : ℝ) (hx : 1 < x) : 0 < p.K+(-p.q)*(p.K-x) := by
    linarith only [mul_pos hq (zero_lt_one.trans hx),mul_pos (sub_pos.mpr hQ) hk]
  constructor
  · intro y hy
    have hi := Inactive.Case.high_outer hp hu hq hQ hy
    have ha := p.PH.A_neg (p.PH.exterior P.pp hd hi.order.1 hi.order.2.1 hi.order.2.2)
    have hw : corrPole (p.K-1) p.K (-p.q) (p.K-y) < 0 :=
      div_neg_of_pos_of_neg (mul_pos (by linarith [hp.1.trans hy]) (h₁ _ (hp.1.trans hy)))
        (Odd.pow_neg (by decide) (sub_neg.mpr hy))
    have hh : p.highCorr y < 0 := add_neg ha (mul_neg_of_pos_of_neg hv hw)
    rw [p.slope_high hp (hp.1.trans hy) (ne_of_gt hy),add_lt_iff_neg_left]
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos hi.order.1) hh
  intro x y hy hxy hr hs
  have hn := hr.elim (fun h => (h.trans hxy).ne') (fun h => h.ne)
  have hn' := hr.elim (fun h => h.ne') (fun h => (hxy.trans h).ne)
  have hZ := ZH_decr hy (hy.trans hxy) hxy
  have hz := zero_lt_one.trans (above_one (hy.trans hxy))
  have hm := p.PH.A_decr P.pp hd hZ (by
    rcases hr with h | h
    · exact .inl (Inactive.Case.high_outer hp hu hq hQ h).order.2.2
    exact .inr (Inactive.Case.high_inner hp hu ⟨hy.trans hxy,h⟩).order)
  have hpol := corrPole_decreases (sub_pos.mpr hp.1) hk (sub_lt_sub_left hxy p.K)
    (sub_lt_sub_left hy p.K) (hr.imp sub_neg.mpr sub_pos.mpr) (h₁ _ (hy.trans hxy)) (h₁ _ hy)
  have hg : p.highCorr y < p.highCorr x := add_lt_add hm (mul_lt_mul_of_pos_left hpol hv)
  rw [p.slope_high hp hy hn',p.slope_high hp (hy.trans hxy) hn,add_lt_add_iff_left]
  apply weighted_gap hz hZ hg
  rw [p.slope_high hp hy hn',p.slope_high hp (hy.trans hxy) hn,add_le_iff_nonpos_right,add_le_iff_nonpos_right] at hs
  rcases hs with hs | hs
  · exact nonpos_of_mul_nonpos_right hs (sq_pos_of_pos (hz.trans hZ))
  exact hg.le.trans (nonpos_of_mul_nonpos_right hs (sq_pos_of_pos hz))

end

private theorem SourceInput.of_threshold {i e : ℝ → ℝ} {γ : ℝ} (hγ : γ < 1/4)
    (hl : ∀ t ∈ Ioo 0 r, e t < γ) (ha : StrictAntiOn e (Ioo 0 r))
    (hb : ∀ s ∈ Ioo 0 r, ∀ t ∈ Ioo 0 r, s < t → i t ≤ γ → i s < i t) :
    SourceInput r i e := by
  refine ⟨fun t ht => ((hl t ht).trans hγ).le,?_⟩
  intro s t hs hst ht he
  have hs' : s ∈ Ioo 0 r := ⟨hs,hst.trans ht⟩
  have ht' : t ∈ Ioo 0 r := ⟨hs.trans hst,ht⟩
  rcases lt_or_ge γ (i t) with hi | hi
  · exact (hl t ht').trans hi
  exact ((ha hs' ht' hst).trans_le he).trans (hb s hs' t ht' hst hi)

variable {p} {hp : p.regular} {m : Plane}

theorem RayData.source_of_shape (d : p.RayData hp m r) (hu : p.U < 0)
    (hlow : ∀ y ∈ Ioo p.K d.v.rows.h, p.slope y < p.γ)
    (hdecr : ∀ x y, 1 < y → y < x → (p.K < y ∧ x < d.v.rows.h ∨ x < p.K) →
      (p.slope y ≤ p.γ ∨ p.slope x ≤ p.γ) → p.slope y < p.slope x)
    (hn : deriv (rayReturn p.field m) r = 1) :
    0 < iteratedDeriv 2 (rayReturn p.field m) r := by
  have hl := d.outside hu.le
  let q := d.o hl
  have hs : Ioo 0 d.time ⊆ Ioo 0 (Return.EnergyArc.loss d.s.o d.v.E) := by rw [d.duration hn]
  have hi (t : ℝ) (ht : t ∈ Ioo 0 d.time) :
      q.y t ∈ Ioo 1 p.K ∧ q.curve.input t = p.slope (q.y t) := by
    have hv := q.v.X_interior (hs ht)
    rw [q.height] at hv
    have hy : q.y t ∈ Ioo 1 p.K := by
      change 1 < p.K + -1*q.v.X t ∧ p.K + -1*q.v.X t < p.K
      constructor <;> linarith only [hv.1,hv.2,hl]
    exact ⟨hy,q.input hp (hs ht) (zero_lt_one.trans hy.1) hy.1.ne' hy.2.ne⟩
  have hcap (t : ℝ) (ht : t ∈ Ioo 0 d.time) : d.i.y t < d.v.rows.h := by
    have h := (d.i.v.X_interior ht).2
    rw [d.i.height] at h
    change p.K+1*d.i.v.X t < _
    linarith only [h]
  have hinput : SourceInput d.time q.curve.input d.i.curve.input := by
    apply SourceInput.of_threshold (p.gamma_lt hp)
    · intro t ht
      rw [(d.marked_input t ht).2]
      exact hlow _ ⟨(d.marked_input t ht).1,hcap t ht⟩
    · intro s hs' t ht hst
      rw [(d.marked_input t ht).2,(d.marked_input s hs').2]
      have hy := (d.marked_input t ht).1
      exact hdecr _ _ (hp.1.trans hy) (d.marked_decreasing hs' ht hst) (.inl ⟨hy,hcap s hs'⟩)
        (.inl (hlow _ ⟨hy,hcap t ht⟩).le)
    intro s hs' t ht hst he
    rw [(hi t ht).2] at he ⊢
    rw [(hi s hs').2]
    have hy : q.y s < q.y t := by
      change p.K + -1*q.v.X s < p.K + -1*q.v.X t
      linarith only [row_decreasing q.v (hs hs') (hs ht) hst]
    exact hdecr _ _ (hi s hs').1.1 hy (.inr (hi t ht).1.2) (.inr he)

  have hz : d.i.curve.z d.time = q.curve.z d.time := by
    change d.i.v.z (Return.EnergyArc.loss d.s.i d.v.E) = q.v.z d.time
    have hm := d.s.identity.eq_of_nhds
    simp only [Function.comp_apply,d.w.ret.fixed,d.s.initial] at hm
    exact d.i.v.data.1.trans ((congrArg (fun y => Response.z (Real.sqrt (2*d.v.E))
      (Real.sqrt (2*y))) hm).trans (q.v.data.1.symm.trans
        (congrArg q.v.z (d.duration hn).symm)))
  have he := SourceInput.compare d.i.curve q.curve d.i.v.duration_pos (d.duration hn) hinput hz.symm
  obtain ⟨k,hk,hder⟩ := d.curvature hl hn
  rw [hder]
  exact mul_pos hk (sub_pos.mpr he)

theorem RayData.source_curvature (d : p.RayData hp m r) (hq : 0 < p.q) (hQ : p.q < 1)
    (hu : p.U < 0) (hv : 0 < p.V) (hd : 0 < p.PH.d)
    (hn : deriv (rayReturn p.field m) r = 1) :
    0 < iteratedDeriv 2 (rayReturn p.field m) r := by
  obtain ⟨hlow,hdecr⟩ := p.high_prop hp hq hQ hu hv hd
  exact d.source_of_shape hu (fun _ h => hlow _ h.1)
    (fun _ _ hx hxy hr => hdecr _ _ hx hxy (hr.imp_left And.left)) hn

theorem LowRayData.source_curvature (d : p.LowRayData hp m r) (hq : 0 < p.q) (hQ : p.q < 1)
    (hu : 0 < p.U) (hv : p.V < 0) (hd : 0 < p.PL.d)
    (hn : deriv (rayReturn p.field m) r = 1) :
    0 < iteratedDeriv 2 (rayReturn p.field m) r := by
  let q := d.o
  have hs : Ioo 0 d.time ⊆ Ioo 0 (Return.EnergyArc.loss d.s.o d.v.E) := by rw [d.duration hn]
  have hi (t : ℝ) (ht : t ∈ Ioo 0 d.time) :
      q.y t ∈ Ioo 1 p.K ∧ q.curve.input t = p.slope (q.y t) := by
    have hv := q.v.X_interior (hs ht)
    rw [q.height] at hv
    have hy : q.y t ∈ Ioo 1 p.K := by
      change 1 < 1 + 1*q.v.X t ∧ 1 + 1*q.v.X t < p.K
      constructor <;> linarith only [hv.1,hv.2,d.cap]
    exact ⟨hy,q.input hp (hs ht) (zero_lt_one.trans hy.1) hy.1.ne' hy.2.ne⟩
  have he (t : ℝ) (ht : t ∈ Ioo 0 d.time) :
      d.i.y t ∈ Ioo 0 1 ∧ d.i.curve.input t = p.slope (d.i.y t) := by
    have hv := d.i.v.X_interior ht
    rw [d.i.height] at hv
    have hy : d.i.y t ∈ Ioo 0 1 := by
      change 0 < 1 + -1*d.i.v.X t ∧ 1 + -1*d.i.v.X t < 1
      constructor <;> linarith only [hv.1,hv.2,d.v.rows.low]
    exact ⟨hy,d.i.input hp ht hy.1 hy.2.ne (hy.2.trans hp.1).ne⟩
  obtain ⟨hlow,hdecr⟩ := p.low_prop hp hq hQ hu hv hd
  have hinput : SourceInput d.time q.curve.input d.i.curve.input := by
    apply SourceInput.of_threshold (p.gamma_lt hp)
    · intro t ht
      rw [(he t ht).2]
      exact hlow _ (he t ht).1
    · intro s hs' t ht hst
      rw [(he t ht).2,(he s hs').2]
      have hy : d.i.y s < d.i.y t := by
        change 1 + -1*d.i.v.X s < 1 + -1*d.i.v.X t
        linarith only [row_decreasing d.i.v hs' ht hst]
      exact hdecr _ _ (he s hs').1.1 hy ((he t ht).1.2.trans hp.1) (.inl (he t ht).1.2)
        (.inl (hlow _ (he t ht).1).le)
    intro s hs' t ht hst he
    rw [(hi t ht).2] at he ⊢
    rw [(hi s hs').2]
    have hy : q.y t < q.y s := by
      change 1 + 1*q.v.X t < 1 + 1*q.v.X s
      linarith only [row_decreasing q.v (hs hs') (hs ht) hst]
    exact hdecr _ _ (zero_lt_one.trans (hi t ht).1.1) hy (hi s hs').1.2 (.inr (hi t ht).1.1)
      (.inr he)

  have hz : d.i.curve.z d.time = q.curve.z d.time := by
    change d.i.v.z (Return.EnergyArc.loss d.s.i d.v.E) = q.v.z d.time
    have hm := d.s.identity.eq_of_nhds
    simp only [Function.comp_apply,d.w.ret.fixed,d.s.initial] at hm
    exact d.i.v.data.1.trans ((congrArg (fun y => Response.z (Real.sqrt (2*d.v.E))
      (Real.sqrt (2*y))) hm).trans (q.v.data.1.symm.trans
        (congrArg q.v.z (d.duration hn).symm)))
  have he := SourceInput.compare d.i.curve q.curve d.i.v.duration_pos (d.duration hn) hinput hz.symm
  exact d.curvature_pos hn he

/-- Uniform separation also covers a zero-trace mark at either damping root. -/
theorem Graph.residues_attract {z : ℝ} (g : Graph p z) (hp : p.regular)
    (hq : 0 < p.q) (hQ : p.q < 1) (hl : 0 < p.L) (hu : 0 ≤ p.U) (hv : 0 ≤ p.V) :
    g.exponent < 0 := by
  have hb (y : ℝ) (hy : 0 < y) (hn : p.A y ≠ 0) : 0 < p.B y := by
    have h₁ := p.b_pos hq hQ hy zero_lt_one (p.away hn).1
    have h₂ := p.b_pos hq hQ hy (zero_lt_one.trans hp.1) (p.away hn).2
    unfold B
    positivity
  have he (y : ℝ) (hy : 0 < y) (ha : 0 < p.A y) : p.slope y < p.γ :=
    p.slope_lt hy (mul_pos ha (hb y hy ha.ne'))
  have hi (y : ℝ) (hy : y ∈ Ioo 1 p.K) : p.γ < p.slope y :=
    p.slope_gt (zero_lt_one.trans hy.1) (mul_neg_of_neg_of_pos (p.A_middle hy)
      (hb y (zero_lt_one.trans hy.1) (p.A_middle hy).ne))
  apply g.exponent_neg hp.1
  · intro c h
    have ho (y : ℝ) (hy : y ∈ Ioo g.l 1) :=
      he y (g.lp.trans hy.1) (p.A_low hp.1 hy.2)
    exact h.attracts_of_contacts hp (fun y hy => (ho y hy).trans (p.gamma_lt hp))
      (fun y hy x hx _ _ => (ho y hy).trans (hi x ⟨hx.1,hx.2.trans_le h.cap⟩))
  intro c h
  have ho (y : ℝ) (hy : y ∈ Ioo p.K g.h) :=
    he y (zero_lt_one.trans (hp.1.trans hy.1)) (p.A_high hp.1 hy.1)
  exact h.attracts_of_contacts hp (fun y hy => (ho y hy).trans (p.gamma_lt hp))
    (fun y hy x hx _ _ => (ho y hy).trans (hi x ⟨h.floor.trans_lt hx.1,hx.2⟩))

theorem positive_neutral (hp : p.regular) (hq : 0 < p.q) (hQ : p.q < 1) (hl : 0 < p.L)
    (he : p.field.eval m = 0) (hm : 0 < m.2) (hr : 0 < r)
    (hh : p.field.FirstHit (markRay m) (launch m r) (launch m r))
    (hn : deriv (rayReturn p.field m) r = 1) :
    0 < iteratedDeriv 2 (rayReturn p.field m) r := by
  obtain ⟨_,g,_,hg⟩ := graph_of_hit hp he hm hr hh
  have hz : g.exponent = 0 := Real.exp_injective (hg.symm.trans (hn.trans Real.exp_zero.symm))
  rcases lt_trichotomy m.2 1 with h | h | h
  · exact ((g.low_repels hp hq hQ h).ne' hz).elim
  · have hu : p.U = 0 := by rw [U,←h,g.R_mark,zero_div]
    rcases lt_or_ge p.V 0 with hv | hv
    · exact ((g.low_negative_repels hp hq hQ (h.trans_lt hp.1) hu.le hv).ne' hz).elim
    exact ((g.residues_attract hp hq hQ hl hu.ge hv).ne hz).elim
  rcases lt_trichotomy p.K m.2 with h' | h' | h'
  · exact ((g.high_repels_of_nonneg hp hq hQ h' hl.le).ne' hz).elim
  · have hv : p.V = 0 := by rw [V,h',g.R_mark,neg_zero,zero_div]
    rcases lt_or_ge p.U 0 with hu | hu
    · exact ((g.high_negative_repels hp hq hQ h hu hv.le).ne' hz).elim
    exact ((g.residues_attract hp hq hQ hl hu hv.ge).ne hz).elim
  rcases lt_or_ge p.U 0 with hu | hu
  · obtain ⟨hv,hd⟩ := g.high_requires hp hq hQ ⟨h,h'⟩ hu
    obtain ⟨d⟩ := p.high_ray_data hp he h (.inr hu.le) hr hh
    exact d.source_curvature hq hQ hu hv hd hn
  rcases lt_or_ge p.V 0 with hv | hv
  · obtain ⟨hu,hd⟩ := g.low_requires hp hq hQ ⟨h,h'⟩ hv
    obtain ⟨d⟩ := p.low_ray_data hp he hm h' hv.le hr hh
    exact d.source_curvature hq hQ hu hv hd hn
  exact ((g.residues_attract hp hq hQ hl hu hv).ne hz).elim

end FourCycles.DoubleParams
