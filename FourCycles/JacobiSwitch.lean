module

public import FourCycles.JacobiCurvature

@[expose] public section

/-!
# The moving-cut comparison (Lemma 15.11)

At an active-branch tie, a smooth upper support of the gap gives a
strict decrease to the right. This proves strict decrease globally
without differentiating a maximum at a tie.
-/

noncomputable section

namespace FourCycles.Jacobi

open Set Filter
open scoped Topology

namespace Cut

/-- Half-flight speed variable `u = n/p`, so `w = u/(1-u)`. -/
def w (u : ℝ) := u / (1-u)

def θ (u : ℝ) := u*(1-u)

/-- Derivative of `θ` with respect to `w`. -/
def χ (u : ℝ) := (1-u)^2*(1-2*u)

/-- A single continuous formula for the oriented extremum. -/
def χ₀ (u v : ℝ) := max (χ (min u (2/3))) (χ (max v (2/3)))

private theorem chi_min {u : ℝ} (hu : u ≤ 1) : χ (2/3) ≤ χ u := by
  have h : χ u - χ (2/3) = (u-2/3)^2*(7/3-2*u) := by unfold χ; ring
  rw [← sub_nonneg, h]
  exact mul_nonneg (sq_nonneg _) (by linarith)

theorem chi_eq {u : ℝ} (h : u ≤ 1) : χ₀ u u = χ u := by
  unfold χ₀
  rcases le_total u (2/3) with hh | hh
  · rw [min_eq_left hh, max_eq_right hh, max_eq_left (chi_min h)]
  · rw [min_eq_right hh, max_eq_left hh, max_eq_right (chi_min h)]

private def sec (u v : ℝ) := (1-u-v)*(1-u)*(1-v)

private theorem sec_gap (u v : ℝ) :
    sec u v - χ u = (v-u)*(1-u)*(2*u+v-2) := by unfold sec χ; ring

private theorem sec_swap (u v : ℝ) : sec u v = sec v u := by unfold sec; ring

private theorem sec_min {u v : ℝ} (hu : u ≤ 1) (hv : v ≤ 1) : χ (2/3) ≤ sec u v := by
  unfold sec χ
  by_cases h : u + v ≤ 1
  · have hp := mul_nonneg (mul_nonneg (show 0 ≤ 1-u-v by linarith) (sub_nonneg.mpr hu))
      (sub_nonneg.mpr hv)
    linarith
  have hs : 0 ≤ 2-u-v := by linarith
  have hp := mul_nonneg (sq_nonneg (3*(2-u-v)-2)) (show 0 ≤ 3*(2-u-v)+1 by linarith)
  have hh := mul_nonneg (show 0 ≤ u+v-1 by linarith) (sq_nonneg (u-v))
  nlinarith only [hp, hh]

/-- The oriented secant inequality used at the switch, including equal speeds. -/
theorem secant {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) :
    θ v - θ u - χ₀ u v * (w v - w u) ≤ 0 := by
  have h₁ : 0 < 1-u := sub_pos.mpr hu.2
  have h₂ : 0 < 1-v := sub_pos.mpr hv.2
  have hid : θ v - θ u - χ₀ u v * (w v - w u) =
      (v-u)*(sec u v - χ₀ u v) / ((1-v)*(1-u)) := by
    unfold θ w sec
    field_simp
    ring
  rw [hid]
  apply div_nonpos_of_nonpos_of_nonneg _ (mul_nonneg h₂.le h₁.le)
  rcases le_total u v with huv | hvu
  · refine mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr huv) (sub_nonpos.mpr ?_)
    rcases le_total (2*u+v) 2 with h | h
    · have hh : u ≤ 2/3 := by linarith
      apply le_trans _ (le_max_left _ _)
      rw [min_eq_left hh, ← sub_nonpos, sec_gap]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sub_nonneg.mpr huv) h₁.le) (by linarith)
    · have hh : 2/3 ≤ v := by linarith
      apply le_trans _ (le_max_right _ _)
      rw [max_eq_left hh, sec_swap, ← sub_nonpos, sec_gap]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr huv) h₂.le) (by linarith)
  · refine mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hvu) (sub_nonneg.mpr ?_)
    apply max_le
    · rcases le_total u (2/3) with h | h
      · rw [min_eq_left h, ← sub_nonneg, sec_gap]
        exact mul_nonneg_of_nonpos_of_nonpos
          (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hvu) h₁.le) (by linarith)
      · rw [min_eq_right h]
        exact sec_min hu.2.le hv.2.le
    · rcases le_total v (2/3) with h | h
      · rw [max_eq_right h]
        exact sec_min hu.2.le hv.2.le
      · rw [max_eq_left h, sec_swap, ← sub_nonneg, sec_gap]
        exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hvu) h₂.le) (by linarith)

/-- The sign of the active-branch bracket. -/
private theorem bracket {u u' : ℝ} (h : u ∈ Ioo (0 : ℝ) 1)
    (horder : (u ≤ 2/3 ∧ u' ≤ 0) ∨ (2/3 ≤ u ∧ -u < u')) :
    0 < θ u - χ u * w u - 2*(1-u)*(2-3*u)*u' := by
  have hu : 0 < 1-u := sub_pos.mpr h.2
  have heq : θ u - χ u * w u - 2*(1-u)*(2-3*u)*u' =
      2*(1-u)*(u^2+(3*u-2)*u') := by
    unfold θ χ w
    field_simp
    ring
  rw [heq]
  refine mul_pos (by positivity) ?_
  rcases horder with ⟨hm, hd⟩ | ⟨hm, hd⟩
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos h.1) (mul_nonneg_of_nonpos_of_nonpos (by linarith) hd)
  · nlinarith only [mul_pos h.1 hu, mul_nonneg (show 0 ≤ 3*u-2 by linarith) (sub_nonneg.mpr hd.le)]

private theorem chi_deriv {u : ℝ → ℝ} {t : ℝ} (hd : DifferentiableAt ℝ u t) :
    HasDerivAt (χ ∘ u) (-2*(1-u t)*(2-3*u t)*deriv u t) t := by
  convert! (((hd.hasDerivAt.const_sub 1).pow 2).mul ((hd.hasDerivAt.const_mul 2).const_sub 1)) using 1
  simp only [Pi.pow_apply]
  ring


/-- At every duration the oriented extremum has a smooth lower support.
This remains true if more than one expression gives the extremum. -/
private theorem active {u v : ℝ → ℝ} {t : ℝ} (hu : u t ∈ Ioo (0:ℝ) 1)
    (hv : v t ∈ Ioo (0:ℝ) 1) (du : DifferentiableAt ℝ u t) (dv : DifferentiableAt ℝ v t)
    (hu' : deriv u t ≤ 0) (hv' : -v t < deriv v t) :
    ∃ H : ℝ → ℝ, DifferentiableAt ℝ H t ∧ H t = χ₀ (u t) (v t) ∧
      (∀ᶠ x in 𝓝 t, H x ≤ χ₀ (u x) (v x)) ∧
      (0 < θ (u t) - H t * w (u t) + deriv H t ∨
       0 < θ (v t) - H t * w (v t) + deriv H t) := by
  have hc : χ (2/3) = χ₀ (u t) (v t) →
      ∃ H : ℝ → ℝ, DifferentiableAt ℝ H t ∧ H t = χ₀ (u t) (v t) ∧
        (∀ᶠ x in 𝓝 t, H x ≤ χ₀ (u x) (v x)) ∧
        (0 < θ (u t) - H t * w (u t) + deriv H t ∨
         0 < θ (v t) - H t * w (v t) + deriv H t) := by
    intro hh
    refine ⟨fun _ => χ (2/3), differentiableAt_const _, hh, .of_forall (fun x => ?_), Or.inl ?_⟩
    · exact (chi_min ((min_le_right _ _).trans (by norm_num))).trans (le_max_left _ _)
    · rw [deriv_const, add_zero]
      have hp : 0 < θ (u t) := mul_pos hu.1 (sub_pos.mpr hu.2)
      have hw : 0 < w (u t) := div_pos hu.1 (sub_pos.mpr hu.2)
      exact sub_pos.mpr ((mul_neg_of_neg_of_pos (by norm_num [χ]) hw).trans hp)
  rcases le_total (χ (max (v t) (2/3))) (χ (min (u t) (2/3))) with h | h
  · have ht : χ₀ (u t) (v t) = χ (min (u t) (2/3)) := max_eq_left h
    rcases lt_or_ge (u t) (2/3) with hlt | hge
    · rw [min_eq_left hlt.le] at ht
      refine ⟨χ ∘ u, (chi_deriv du).differentiableAt, ht.symm, ?_, Or.inl ?_⟩
      · filter_upwards [du.continuousAt.eventually (eventually_lt_nhds hlt)] with x hx
        rw [χ₀, min_eq_left hx.le]
        exact le_max_left _ _
      · rw [(chi_deriv du).deriv, Function.comp_apply]
        linarith only [bracket hu (Or.inl ⟨hlt.le, hu'⟩)]
    · exact hc (by rw [ht, min_eq_right hge])
  · have ht : χ₀ (u t) (v t) = χ (max (v t) (2/3)) := max_eq_right h
    rcases lt_or_ge (2/3) (v t) with hlt | hge
    · rw [max_eq_left hlt.le] at ht
      refine ⟨χ ∘ v, (chi_deriv dv).differentiableAt, ht.symm, ?_, Or.inr ?_⟩
      · filter_upwards [dv.continuousAt.eventually (eventually_gt_nhds hlt)] with x hx
        rw [χ₀, max_eq_left hx.le]
        exact le_max_right _ _
      · rw [(chi_deriv dv).deriv, Function.comp_apply]
        linarith only [bracket hv (Or.inr ⟨hlt.le, hv'⟩)]
    · exact hc (by rw [ht, max_eq_right hge])

/-- The two identities for a column at moving cuts in the ordinary
open flight. No derivative is taken at the singular ends. -/
structure Clock (T : ℝ) where
  u : ℝ → ℝ
  F : ℝ → ℝ
  a : ℝ → ℝ
  uCont : ContinuousOn u (Ioc 0 T)
  fCont : ContinuousOn F (Ioc 0 T)
  aCont : ContinuousOn a (Ioc 0 T)
  speed : ∀ t ∈ Ioc 0 T, u t ∈ Ioo (0:ℝ) 1
  pos : ∀ t ∈ Ioc 0 T, 0 < F t
  diff : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ u t
  fEq : ∀ t ∈ Ioo 0 T, HasDerivAt F (-w (u t) * F t) t
  aEq : ∀ t ∈ Ioo 0 T, HasDerivAt a (-F t * θ (u t)) t

def gap {T : ℝ} (i e : Clock T) (t : ℝ) :=
  i.a t - e.a t - χ₀ (i.u t) (e.u t) * (i.F t - e.F t)

private theorem gap_cont {T : ℝ} (i e : Clock T) : ContinuousOn (gap i e) (Ioc 0 T) := by
  have h : Continuous (fun z : ℝ × ℝ => χ₀ z.1 z.2) := by unfold χ₀ χ; fun_prop
  exact (i.aCont.sub e.aCont).sub ((h.comp_continuousOn (i.uCont.prodMk e.uCont)).mul
    (i.fCont.sub e.fCont))

private theorem gap_falls {T t : ℝ} (i e : Clock T) (ht : t ∈ Ioo 0 T)
    (hu : deriv i.u t ≤ 0) (hv : -e.u t < deriv e.u t) (hF : e.F t < i.F t) :
    ∀ᶠ x in 𝓝[>] t, gap i e x < gap i e t := by
  have ht' : t ∈ Ioc 0 T := Ioo_subset_Ioc_self ht
  obtain ⟨H, hd, heq, hle, hp⟩ := active (i.speed _ ht') (e.speed _ ht')
    (i.diff _ ht) (e.diff _ ht) hu hv
  let G := i.a - e.a - H * (i.F - e.F)
  have hgap : G t = gap i e t := by simp only [G, Pi.sub_apply, Pi.mul_apply, gap, heq]
  have hd' := ((i.aEq t ht).sub (e.aEq t ht)).sub
    (hd.hasDerivAt.mul ((i.fEq t ht).sub (e.fEq t ht)))
  have hs := secant (i.speed _ ht') (e.speed _ ht')
  rw [← heq] at hs
  have hneg : deriv G t < 0 := by
    rw [show deriv G t = _ from hd'.deriv, Pi.sub_apply]
    rcases hp with hr | hr
    · nlinarith only [mul_pos (sub_pos.mpr hF) hr,
        mul_nonpos_of_nonneg_of_nonpos (e.pos _ ht').le hs]
    · nlinarith only [mul_pos (sub_pos.mpr hF) hr,
        mul_nonpos_of_nonneg_of_nonpos (i.pos _ ht').le hs]
  have hh : ∀ᶠ x in 𝓝[>] t, G x < G t := by
    simpa using grows (H := -G) (by simpa using hneg)
  have hFn := ((e.fEq t ht).continuousAt.eventually_lt (i.fEq t ht).continuousAt hF)
  filter_upwards [hh, nhdsWithin_le_nhds hle, nhdsWithin_le_nhds hFn] with x hx hχ hg
  rw [hgap] at hx
  exact lt_of_le_of_lt (sub_le_sub_left (mul_le_mul_of_nonneg_right hχ (sub_nonneg.mpr hg.le)) _) hx


/-- A continuous function which drops immediately to the right of every
point has no interval of increase, even if it is only piecewise smooth. -/
theorem strictAnti_of_right_drop {f : ℝ → ℝ} {T : ℝ}
    (hc : ContinuousOn f (Ioc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, ∀ᶠ x in 𝓝[>] t, f x < f t) :
    StrictAntiOn f (Ioc 0 T) := by
  intro a ha b hb hab
  by_contra! hn
  have hsub : Icc a b ⊆ Ioc (0:ℝ) T := fun _ hx => ⟨ha.1.trans_le hx.1, hx.2.trans hb.2⟩
  obtain ⟨u, hu, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a, le_rfl, hab.le⟩ (hc.mono hsub)
  have hdrop : ∀ t ∈ Ico a b, ∃ x ∈ Icc a b, f x < f t := by
    intro t ht
    obtain ⟨x, h₁, h₂⟩ := ((hd t ⟨ha.1.trans_le ht.1, ht.2.trans_le hb.2⟩).and
      (Ioo_mem_nhdsGT ht.2)).exists
    exact ⟨x, ⟨ht.1.trans h₂.1.le, h₂.2.le⟩, h₁⟩
  obtain ⟨v, hv, hlt⟩ := hdrop a ⟨le_rfl, hab⟩
  have hub : u < b := hu.2.lt_of_ne (by
    intro he
    exact ((hmin hv).trans_lt (hlt.trans_le hn)).ne (congrArg f he))
  obtain ⟨x, hx, hlt'⟩ := hdrop u ⟨hu.1, hub⟩
  exact hlt'.not_ge (hmin hx)

private theorem limit_strict {f : ℝ → ℝ} {T x l : ℝ} (hx : x ∈ Ioc 0 T)
    (hm : StrictAntiOn f (Ioc 0 T)) (hlim : Tendsto f (𝓝[>] 0) (𝓝 l)) : f x < l := by
  obtain ⟨u, hu, hu'⟩ := exists_between hx.1
  have ht : u ∈ Ioc 0 T := ⟨hu, hu'.le.trans hx.2⟩
  refine (hm ht hx hu').trans_le (ge_of_tendsto hlim ?_)
  filter_upwards [Ioo_mem_nhdsGT hu] with y hy
  exact (hm ⟨hy.1, hy.2.le.trans ht.2⟩ ht hy.2).le

private theorem w_lt {u v : ℝ} (hu : u < v) (hv : v < 1) : w u < w v := by
  unfold w
  rw [div_lt_div_iff₀ (sub_pos.mpr (hu.trans hv)) (sub_pos.mpr hv)]
  nlinarith only [hu]

/-- The clocks cross once in speed. Their quotient increases to the
switch point and is nonincreasing after it (Lemma 15.4). -/
structure OneSwitch {T : ℝ} (i e : Clock T) where
  time : ℝ
  atTime : time ∈ Ioo 0 T
  before : ∀ t ∈ Ioo 0 time, i.u t < e.u t
  after : ∀ t ∈ Ioo time T, e.u t ≤ i.u t
  initial : Tendsto (i.F / e.F) (𝓝[>] 0) (𝓝 1)

theorem quotient_deriv {T t : ℝ} (i e : Clock T) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (i.F / e.F) (i.F t / e.F t * (w (e.u t) - w (i.u t))) t := by
  have hn := (e.pos _ (Ioo_subset_Ioc_self ht)).ne'
  convert! (i.fEq t ht).div (e.fEq t ht) hn using 1
  field_simp
  ring

theorem OneSwitch.shape {T : ℝ} {i e : Clock T} (s : OneSwitch i e) :
    StrictMonoOn (i.F / e.F) (Ioc 0 s.time) ∧ AntitoneOn (i.F / e.F) (Icc s.time T) := by
  have hc : ContinuousOn (i.F / e.F) (Ioc 0 T) := i.fCont.div e.fCont (fun t ht => (e.pos t ht).ne')
  constructor
  · have hs : Ioc (0:ℝ) s.time ⊆ Ioc 0 T := fun _ hx => ⟨hx.1, hx.2.trans s.atTime.2.le⟩
    refine strictMonoOn_of_deriv_pos (convex_Ioc _ _) (hc.mono hs) ?_
    rw [interior_Ioc]
    intro x hx
    have hm := hs (Ioo_subset_Ioc_self hx)
    rw [(quotient_deriv i e ⟨hx.1, hx.2.trans s.atTime.2⟩).deriv]
    exact mul_pos (div_pos (i.pos _ hm) (e.pos _ hm)) (sub_pos.mpr (w_lt (s.before x hx) (e.speed x hm).2))
  · have hs : Icc s.time T ⊆ Ioc (0:ℝ) T := fun _ hx => ⟨s.atTime.1.trans_le hx.1, hx.2⟩
    have hd := fun x (hx : x ∈ Ioo s.time T) => quotient_deriv i e ⟨s.atTime.1.trans hx.1, hx.2⟩
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (hc.mono hs)
    · rw [interior_Icc]
      exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro x hx
    have hm := hs (Ioo_subset_Icc_self hx)
    rw [(hd x hx).deriv]
    apply mul_nonpos_of_nonneg_of_nonpos (div_pos (i.pos _ hm) (e.pos _ hm)).le
    rcases eq_or_lt_of_le (s.after x hx) with h | h
    · simp [h]
    · exact sub_nonpos.mpr (w_lt h (i.speed x hm).2).le

theorem OneSwitch.positive {T : ℝ} {i e : Clock T} (s : OneSwitch i e) (hT : e.F T < i.F T)
    {t : ℝ} (ht : t ∈ Ioc 0 T) : e.F t < i.F t := by
  apply (one_lt_div (e.pos t ht)).mp
  obtain ⟨hi, he⟩ := s.shape
  rcases le_total t s.time with hl | hr
  · obtain ⟨u, hu, hu'⟩ := exists_between ht.1
    have hm : u ∈ Ioc 0 s.time := ⟨hu, hu'.le.trans hl⟩
    refine lt_of_le_of_lt ?_ (hi hm ⟨ht.1, hl⟩ hu')
    apply le_of_tendsto s.initial
    filter_upwards [Ioo_mem_nhdsGT hu] with x hx
    exact (hi ⟨hx.1, hx.2.le.trans hm.2⟩ hm hx.2).le
  · have he' := he ⟨hr, ht.2⟩ ⟨s.atTime.2.le, le_rfl⟩ ht.2
    exact ((one_lt_div (e.pos T ⟨ht.1.trans_le ht.2, le_rfl⟩)).mpr hT).trans_le he'


/-- The normalized difference of outgoing and returning speeds. -/
def z (u : ℝ) := (1-u)/(1+u)

/-- A differential version of the exterior clock estimate. Comparing
`τ'` directly to `z'` avoids integration of hyperbolic functions. -/
theorem exterior_clock {T : ℝ} (e : Clock T) (τ : ℝ → ℝ)
    (hT : 0 < T) (hcont : ContinuousOn τ (Ioc 0 T))
    (heq : ∀ t ∈ Ioo 0 T, HasDerivAt τ ((1 - z (e.u t)) / 2) t)
    (he : ∀ t ∈ Ioo 0 T, -e.u t/2 ≤ deriv e.u t)
    (hlim : Tendsto (fun t => z (e.u t) - τ t) (𝓝[>] 0) (𝓝 0)) :
    z (e.u T) < τ T := by
  let f := fun t => z (e.u t) - τ t
  have hc : ContinuousOn f (Ioc 0 T) :=
    ((continuousOn_const.sub e.uCont).div (continuousOn_const.add e.uCont)
      (fun t ht => (show 0 < 1 + e.u t by linarith [(e.speed t ht).1]).ne')).sub hcont
  have hm : StrictAntiOn f (Ioc 0 T) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioc _ _) hc
    rw [interior_Ioc]
    intro t ht
    have h := (e.diff _ ht).hasDerivAt
    have hu := (e.speed t (Ioo_subset_Ioc_self ht)).1
    have ha : HasDerivAt f ((-2*deriv e.u t - e.u t*(1+e.u t))/(1+e.u t)^2) t := by
      convert! ((h.const_sub 1).div (h.const_add 1) (by positivity)).sub (heq t ht) using 1
      unfold z
      field_simp
      ring
    rw [ha.deriv]
    exact div_neg_of_neg_of_pos (by nlinarith only [he t ht, sq_pos_of_pos hu]) (by positivity)
  have hh : f T < 0 := limit_strict ⟨hT, le_rfl⟩ hm hlim
  exact sub_neg.mp hh

theorem exterior_column {u F A C S τ : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (hF : 0 < F)
    (hτ : z u < τ) (hS : τ ≤ S) (hC : 1 ≤ C)
    (hA : A = C/S) (he : F*(1-u)^2 = z u / S^2) : F * χ u < A := by
  have hz : 0 < z u := div_pos (sub_pos.mpr hu.2) (by linarith [hu.1])
  have hs : 0 < S := (hz.trans hτ).trans_le hS
  have hh : z u / S^2 < C/S := by
    rw [div_lt_div_iff₀ (sq_pos_of_pos hs) hs]
    nlinarith only [mul_lt_mul_of_pos_right (hτ.trans_le hS) hs,
      mul_le_mul_of_nonneg_right hC (sq_nonneg S)]
  rw [hA, χ, ← mul_assoc]
  have hg : F * (1-u)^2 * (1-2*u) ≤ F * (1-u)^2 :=
    mul_le_of_le_one_right (by positivity) (by linarith [hu.1])
  exact hg.trans_lt (he.symm ▸ hh)

/-- First inequality of Lemma 15.11. It implies the positive
returning derivative needed by the second envelope test. -/
theorem switch_bound {T : ℝ} (i e : Clock T) (s : OneSwitch i e)
    (hm : i.u T = e.u T) (hT : e.F T < i.F T)
    (hi : ∀ t ∈ Ioo 0 T, deriv i.u t ≤ 0) (he : ∀ t ∈ Ioo 0 T, -e.u t < deriv e.u t)
    (hlim : Tendsto (gap i e) (𝓝[>] 0) (𝓝 0))
    (hcol : e.F T * χ (e.u T) ≤ e.a T) :
    i.a T < i.F T / e.F T * e.a T := by
  have ht : T ∈ Ioc (0:ℝ) T := ⟨s.atTime.1.trans s.atTime.2, le_rfl⟩
  have hanti := strictAnti_of_right_drop (gap_cont i e)
    (fun t h => gap_falls i e h (hi t h) (he t h) (s.positive hT (Ioo_subset_Ioc_self h)))
  have hh := limit_strict ht hanti hlim
  rw [gap, hm, chi_eq (e.speed _ ht).2.le] at hh
  rw [div_mul_eq_mul_div, lt_div_iff₀ (e.pos _ ht)]
  nlinarith only [mul_neg_of_pos_of_neg (e.pos _ ht) hh,
    mul_le_mul_of_nonneg_left hcol (sub_nonneg.mpr hT.le)]


/-! ## Subtracting the affine contribution (Lemma 15.12) -/

/-- In these formulas `b = exp(-t/3)` is the baseline cut speed ratio. -/
def ψ (b u : ℝ) := u*(1-u) - b^3*(1-u)/u^2

def Φ (b u : ℝ) := 3*(1-b)^3 * (w u - w b) - ψ b u

private theorem phi_deriv (b u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (Φ b) (3*(1-b)^3/(1-u)^2 - (1-2*u) - b^3*(2-u)/u^3) u := by
  have h₀ := hu.1.ne'
  have h₁ := (sub_pos.mpr hu.2).ne'
  have h := hasDerivAt_id u
  have h' := h.const_sub 1
  have hw := (h.div h' h₁).sub_const (w b)
  have hp := (h.mul h').sub ((h'.const_mul (b^3)).div (h.pow 2) (pow_ne_zero _ h₀))
  convert! (hw.const_mul (3*(1-b)^3)).sub hp using 1
  simp only [Pi.pow_apply, id_eq]
  field_simp
  ring

/-- The sign of the tangent difference derivative follows directly
by comparing the two cubic powers with their values at `u=b`. -/
theorem phi_shape {b : ℝ} (hb : b ∈ Ioo (0:ℝ) 1) :
    AntitoneOn (Φ b) (Ioc 0 b) ∧ MonotoneOn (Φ b) (Ico b 1) := by
  have hd : ∀ u ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ (Φ b) u :=
    fun u hu => (phi_deriv b u hu).differentiableAt
  constructor
  · have hs : Ioc (0:ℝ) b ⊆ Ioo 0 1 := fun _ hu => ⟨hu.1, hu.2.trans_lt hb.2⟩
    apply antitoneOn_of_deriv_nonpos (convex_Ioc _ _)
      (fun x hx => (hd x (hs hx)).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (hs (interior_subset hx))).differentiableWithinAt)
    rw [interior_Ioc]
    intro u hu
    have hp := hs (Ioo_subset_Ioc_self hu)
    rw [(phi_deriv b u hp).deriv]
    have h₁ : 3*(1-b)^3/(1-u)^2 ≤ 3*(1-u) := by
      rw [div_le_iff₀ (sq_pos_of_pos (sub_pos.mpr hp.2))]
      nlinarith only [pow_le_pow_left₀ (sub_nonneg.mpr hb.2.le) (sub_le_sub_left hu.2.le 1) 3]
    have h₂ : 2-u ≤ b^3*(2-u)/u^3 := by
      rw [le_div_iff₀ (pow_pos hp.1 _), mul_comm (2-u)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.1.le hu.2.le _) (by linarith [hp.2])
    linarith only [h₁, h₂]
  · have hs : Ico b (1:ℝ) ⊆ Ioo 0 1 := fun _ hu => ⟨hb.1.trans_le hu.1, hu.2⟩
    apply monotoneOn_of_deriv_nonneg (convex_Ico _ _)
      (fun x hx => (hd x (hs hx)).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (hs (interior_subset hx))).differentiableWithinAt)
    rw [interior_Ico]
    intro u hu
    have hp := hs (Ioo_subset_Ico_self hu)
    rw [(phi_deriv b u hp).deriv]
    have h₁ : 3*(1-u) ≤ 3*(1-b)^3/(1-u)^2 := by
      rw [le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr hp.2))]
      nlinarith only [pow_le_pow_left₀ (sub_nonneg.mpr hp.2.le) (sub_le_sub_left hu.1.le 1) 3]
    have h₂ : b^3*(2-u)/u^3 ≤ 2-u := by
      rw [div_le_iff₀ (pow_pos hp.1 _), mul_comm (2-u)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.1.le hu.1.le _) (by linarith [hp.2])
    linarith only [h₁, h₂]

theorem phi_min {b u : ℝ} (hb : b ∈ Ioo (0:ℝ) 1) (hu : u ∈ Ioo (0:ℝ) 1) : 0 ≤ Φ b u := by
  have hz : Φ b b = 0 := by
    unfold Φ ψ
    have h := hb.1.ne'
    field_simp
    ring
  rw [← hz]
  rcases le_total u b with h | h
  · exact (phi_shape hb).1 ⟨hu.1, h⟩ ⟨hb.1, le_rfl⟩ h
  · exact (phi_shape hb).2 ⟨le_rfl, hb.2⟩ ⟨h, hu.2⟩ h

def base (t : ℝ) := Real.exp (-t/3)

private theorem base_mem {t : ℝ} (ht : 0 < t) : base t ∈ Ioo (0:ℝ) 1 :=
  ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩

/-- The second column is summarized by the difference `N=a-h`.
The initial asymptotics give the zero limit of the normalized excess. -/
structure CutPair (T : ℝ) extends Clock T where
  N : ℝ → ℝ
  nCont : ContinuousOn N (Ioc 0 T)
  nEq : ∀ t ∈ Ioo 0 T, HasDerivAt N (-F t * ψ (base t) (u t)) t
  initial : Tendsto (fun t => N t + 1/3 - 3*(1-base t)^3 * F t) (𝓝[>] 0) (𝓝 0)

namespace CutPair

variable {T : ℝ} (c : CutPair T)

def energy (t : ℝ) := c.N t + 1/3 - 3*(1-base t)^3 * c.F t

def variation (t : ℝ) := c.F t * Φ (base t) (c.u t)

theorem derivative {t : ℝ} (ht : t ∈ Ioo 0 T) : HasDerivAt c.energy (c.variation t) t := by
  have he : HasDerivAt base (-base t/3) t := by
    convert! (((hasDerivAt_id t).neg.div_const 3).exp) using 1
    simp only [base, Pi.neg_apply, id_eq]
    ring
  have hb := ((he.const_sub 1).pow 3).const_mul 3
  convert! ((c.nEq t ht).add_const (1/3)).sub (hb.mul (c.fEq t ht)) using 1
  simp only [variation, Pi.pow_apply, Φ]
  rw [show w (base t) = base t / (1-base t) from rfl]
  have hn := (sub_pos.mpr (base_mem ht.1).2).ne'
  field_simp
  ring

theorem cont : ContinuousOn c.energy (Ioc 0 T) := by
  have hb : Continuous (fun t : ℝ => 3*(1-base t)^3) := by unfold base; fun_prop
  exact (c.nCont.add continuousOn_const).sub (hb.continuousOn.mul c.fCont)

theorem nonneg {t : ℝ} (ht : t ∈ Ioc 0 T) : 0 ≤ c.variation t :=
  mul_nonneg (c.pos _ ht).le (phi_min (base_mem ht.1) (c.speed _ ht))

end CutPair


private theorem limit_nonneg {f d : ℝ → ℝ} {T : ℝ} (ht : 0 < T) (hc : ContinuousOn f (Ioc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt f (d t) t) (hpos : ∀ t ∈ Ioo 0 T, 0 ≤ d t)
    (hlim : Tendsto f (𝓝[>] 0) (𝓝 0)) : 0 ≤ f T := by
  have hm : MonotoneOn f (Ioc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc _ _) hc
    · rw [interior_Ioc]
      exact fun t h => (hd t h).differentiableAt.differentiableWithinAt
    rw [interior_Ioc]
    exact fun t h => (hd t h).deriv.symm ▸ hpos t h
  apply le_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsGT ht] with x hx
  exact hm (Ioo_subset_Ioc_self hx) ⟨ht, le_rfl⟩ hx.2.le

theorem CutPair.energy_nonneg {T : ℝ} (i : CutPair T) (ht : 0 < T) : 0 ≤ i.energy T :=
  limit_nonneg ht i.cont (fun _ hx => i.derivative hx)
    (fun _ hx => i.nonneg (Ioo_subset_Ioc_self hx)) i.initial

private theorem early_variation {T t : ℝ} (a e : CutPair T) (ht : t ∈ Ioc 0 T)
    (hu : a.u t ≤ e.u t) (hb : e.u t ≤ base t) (hF : e.F t ≤ a.F t) :
    e.variation t ≤ a.variation t := by
  have h := base_mem ht.1
  have hv := (phi_shape h).1 ⟨(a.speed _ ht).1, hu.trans hb⟩ ⟨(e.speed _ ht).1, hb⟩ hu
  exact mul_le_mul hF hv (phi_min h (e.speed _ ht)) (a.pos _ ht).le

/-- Comparison in the portion below the baseline, including the
comparison between two affine deficits in Lemma 15.12. -/
theorem CutPair.energy_le {T : ℝ} (e a : CutPair T) (ht : 0 < T)
    (ho : ∀ t ∈ Ioo 0 T, a.u t ≤ e.u t ∧ e.u t ≤ base t ∧ e.F t ≤ a.F t) :
    e.energy T ≤ a.energy T := by
  have hl : Tendsto (a.energy - e.energy) (𝓝[>] 0) (𝓝 0) := by
    simpa only [sub_zero] using! a.initial.sub e.initial
  apply sub_nonneg.mp
  refine limit_nonneg (f := a.energy - e.energy) ht (a.cont.sub e.cont) (fun _ hx => (a.derivative hx).sub (e.derivative hx)) ?_ hl
  intro x hx
  obtain ⟨h₁, h₂, h₃⟩ := ho x hx
  exact sub_nonneg.mpr (early_variation a e (Ioo_subset_Ioc_self hx) h₁ h₂ h₃)

/-- The first duration derivative mismatch is strictly smaller than
the difference of the excesses. -/
theorem strict_excess {T : ℝ} (i e : CutPair T) (ht : 0 < T) (hf : e.F T < i.F T) :
    e.N T - i.N T < e.energy T - i.energy T := by
  unfold CutPair.energy
  nlinarith only [mul_pos (pow_pos (sub_pos.mpr (base_mem ht).2) 3) (sub_pos.mpr hf)]

/-- Lemma 15.12. Here `a` is the comparison flight at the exterior turn
slope. The speed and column comparisons are used on their respective
sides of the baseline. -/
theorem excess_upper {T : ℝ} (i e a : CutPair T) (s : OneSwitch i.toClock e.toClock)
    (hf : e.F T < i.F T)
    (hpre : ∀ t ∈ Ioo 0 T, e.u t ≤ base t → a.u t ≤ e.u t ∧ e.F t ≤ a.F t)
    (hpost : ∀ t ∈ Ioo 0 T, base t < e.u t → e.u t ≤ i.u t) :
    e.N T - i.N T < a.energy T := by
  have ht := s.atTime.1.trans s.atTime.2
  have hd : ∀ t ∈ Ioo 0 T, e.variation t - i.variation t ≤ a.variation t := by
    intro t ht
    have hm := Ioo_subset_Ioc_self ht
    rcases le_or_gt (e.u t) (base t) with hb | hb
    · obtain ⟨h₁, h₂⟩ := hpre t ht hb
      exact (sub_le_self _ (i.nonneg hm)).trans (early_variation a e hm h₁ hb h₂)
    have h₁ := hpost t ht hb
    have h₂ := (phi_shape (base_mem ht.1)).2
      ⟨hb.le, (e.speed t hm).2⟩ ⟨hb.le.trans h₁, (i.speed t hm).2⟩ h₁
    have h : e.variation t ≤ i.variation t :=
      mul_le_mul (s.positive hf hm).le h₂ (phi_min (base_mem ht.1) (e.speed _ hm)) (i.pos _ hm).le
    exact (sub_nonpos.mpr h).trans (a.nonneg hm)
  have hl : Tendsto (a.energy - (e.energy - i.energy)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [sub_zero] using! a.initial.sub (e.initial.sub i.initial)
  have he := limit_nonneg ht (a.cont.sub (e.cont.sub i.cont))
    (fun _ hx => (a.derivative hx).sub ((e.derivative hx).sub (i.derivative hx)))
    (fun _ hx => sub_nonneg.mpr (hd _ hx)) hl
  exact (strict_excess i e ht hf).trans_le (sub_nonneg.mp he)

/-- In the small-deficit range two ordered affine comparators can be
subtracted as in Lemma 15.14. -/
theorem excess_difference {T : ℝ} (i e a b : CutPair T) (ht : 0 < T) (hf : e.F T < i.F T)
    (he : ∀ t ∈ Ioo 0 T, a.u t ≤ e.u t ∧ e.u t ≤ base t ∧ e.F t ≤ a.F t)
    (hi : ∀ t ∈ Ioo 0 T, i.u t ≤ b.u t ∧ b.u t ≤ base t ∧ b.F t ≤ i.F t) :
    e.N T - i.N T < a.energy T - b.energy T :=
  (strict_excess i e ht hf).trans_le (sub_le_sub (e.energy_le a ht he) (b.energy_le i ht hi))

/-- Infinite-time data for comparison with a flight of constant slope
`1/4 - δ`. -/
structure AffineLimit {T : ℝ} (a : CutPair T) (δ : ℝ) : Prop where
  nonneg : 0 ≤ δ
  nLimit : Tendsto a.N atTop (𝓝 (1/2 - Real.sqrt δ))
  fLimit : Tendsto a.F atTop (𝓝 (1/4 - δ))
  speed : ∀ t, 0 < t → a.u t ∈ Ioo (0:ℝ) 1
  pos : ∀ t, 0 < t → 0 < a.F t
  derivative : ∀ t, 0 < t → HasDerivAt a.energy (a.variation t) t

private theorem upper_of_limit {f d : ℝ → ℝ} {L t : ℝ} (ht : 0 < t)
    (hd : ∀ r, 0 < r → HasDerivAt f (d r) r)
    (hp : ∀ r, 0 < r → 0 ≤ d r) (hlim : Tendsto f atTop (𝓝 L)) : f t ≤ L := by
  apply ge_of_tendsto hlim
  filter_upwards [eventually_gt_atTop t] with x hx
  obtain ⟨r, hr, he⟩ := exists_hasDerivAt_eq_slope f d hx
    (fun y hy => (hd y (ht.trans_le hy.1)).continuousAt.continuousWithinAt)
    (fun y hy => hd y (ht.trans hy.1))
  have h := hp r (ht.trans hr.1)
  rwa [he, le_div_iff₀ (sub_pos.mpr hx), zero_mul, sub_nonneg] at h

theorem AffineLimit.energy_limit {T δ : ℝ} {a : CutPair T} (h : AffineLimit a δ) :
    Tendsto a.energy atTop (𝓝 (3*(1/6 - Real.sqrt δ)^2)) := by
  have hb : Tendsto base atTop (𝓝 0) := by
    have hv : Tendsto (fun t : ℝ => -t/3) atTop atBot := by
      refine tendsto_atBot.2 (fun b => ?_)
      filter_upwards [eventually_ge_atTop (-3*b)] with x hx
      linarith
    exact Real.tendsto_exp_atBot.comp hv
  have hv := (h.nLimit.add_const (1/3)).sub
    ((((hb.const_sub 1).pow 3).const_mul 3).mul h.fLimit)
  convert! hv using 2
  nlinarith only [Real.sq_sqrt h.nonneg]

theorem AffineLimit.energy_bound {T δ : ℝ} {a : CutPair T} (h : AffineLimit a δ) (ht : 0 < T) :
    a.energy T ≤ 3*(1/6 - Real.sqrt δ)^2 :=
  upper_of_limit ht h.derivative (fun x hx =>
    mul_nonneg (h.pos x hx).le (phi_min (base_mem hx) (h.speed x hx))) h.energy_limit

theorem AffineLimit.difference_bound {T δ : ℝ} {a b : CutPair T}
    (ha : AffineLimit a δ) (hb : AffineLimit b (2*δ)) (ht : 0 < T)
    (ho : ∀ t, 0 < t → a.u t ≤ b.u t ∧ b.u t ≤ base t ∧ b.F t ≤ a.F t) :
    a.energy T - b.energy T ≤ (Real.sqrt 2 - 1)*Real.sqrt δ - 3*δ := by
  have hvar : ∀ t, 0 < t → b.variation t ≤ a.variation t := by
    intro t h
    obtain ⟨h₁, h₂, h₃⟩ := ho t h
    have hv := (phi_shape (base_mem h)).1
      ⟨(ha.speed t h).1, h₁.trans h₂⟩ ⟨(hb.speed t h).1, h₂⟩ h₁
    exact mul_le_mul h₃ hv (phi_min (base_mem h) (hb.speed t h)) (ha.pos t h).le
  have hg := upper_of_limit ht (fun x hx => (ha.derivative x hx).sub (hb.derivative x hx))
    (fun x hx => sub_nonneg.mpr (hvar x hx)) (ha.energy_limit.sub hb.energy_limit)
  have he : 3*(1/6 - Real.sqrt δ)^2 - 3*(1/6 - Real.sqrt (2*δ))^2 =
      (Real.sqrt 2 - 1)*Real.sqrt δ - 3*δ := by
    nlinarith only [Real.sq_sqrt ha.nonneg, Real.sq_sqrt hb.nonneg,
      Real.sqrt_mul (show (0:ℝ) ≤ 2 by norm_num) δ]
  rwa [he] at hg

end Cut

variable {tE tiEE teEE : ℝ}

/-- Moving-cut and affine comparison hypotheses for the positive-turn
case of Lemmas 15.11–15.14. The symbols `a` and `b` here denote the
affine comparison flights with deficits `δ` and `2δ`. -/
structure MatchedCuts (i : SingularFlight tE tiEE) (e : SingularFlight tE teEE) where
  inner : Cut.CutPair e.C.t
  outer : Cut.CutPair e.C.t
  a : Cut.CutPair e.C.t
  aLimit : Cut.AffineLimit a e.δ
  crossing : Cut.OneSwitch inner.toClock outer.toClock
  matchSpeed : inner.u e.C.t = outer.u e.C.t
  matchRatio : inner.F e.C.t / outer.F e.C.t = i.J (1/2) / e.J (1/2)
  innerA : inner.a e.C.t = i.aTurn
  outerA : outer.a e.C.t = e.aTurn
  innerN : inner.N e.C.t = -deriv i.J (1/2)
  outerN : outer.N e.C.t = -deriv e.J (1/2)
  decreasing : ∀ t ∈ Ioo 0 e.C.t, deriv inner.u t ≤ 0
  exterior : ∀ t ∈ Ioo 0 e.C.t, -outer.u t < deriv outer.u t
  initial : Tendsto (Cut.gap inner.toClock outer.toClock) (𝓝[>] 0) (𝓝 0)
  endpoint : outer.F e.C.t * Cut.χ (outer.u e.C.t) ≤ outer.a e.C.t
  pre : ∀ t ∈ Ioo 0 e.C.t, outer.u t ≤ Cut.base t → a.u t ≤ outer.u t ∧ outer.F t ≤ a.F t
  post : ∀ t ∈ Ioo 0 e.C.t, Cut.base t < outer.u t → outer.u t ≤ inner.u t
  deltaLo : 1/128 ≤ e.δ
  deltaHi : e.δ < 1/36
  nPos : 0 < -deriv e.J (1/2)
  nBound : -deriv e.J (1/2) < 5/12
  hBound : Real.sqrt (1/128) < e.hTurn
  shortSlope : e.C.t ≤ 8 → e.aTurn ≤ 1/2 + e.δ + 2/e.C.t
  shortExcess : e.C.t ≤ 8 → a.energy e.C.t ≤ min (e.C.t^2/1080) (1/250)
  longSlope : 8 < e.C.t → e.aTurn ≤ 11/20 + e.δ
  longComparison : 8 < e.C.t → e.δ < 9/1000 → ∃ b : Cut.CutPair e.C.t,
    Cut.AffineLimit b (2*e.δ) ∧
    (∀ t, 0 < t → a.u t ≤ b.u t ∧ b.u t ≤ Cut.base t ∧ b.F t ≤ a.F t) ∧
    (∀ t ∈ Ioo 0 e.C.t, a.u t ≤ outer.u t ∧ outer.u t ≤ Cut.base t ∧ outer.F t ≤ a.F t) ∧
    (∀ t ∈ Ioo 0 e.C.t, inner.u t ≤ b.u t ∧ b.u t ≤ Cut.base t ∧ b.F t ≤ inner.F t)

/-- Construction of the switch and excess data from the two moving cuts. -/
theorem MatchedCuts.switch_data {i : SingularFlight tE tiEE} {e : SingularFlight tE teEE}
    (m : MatchedCuts i e) (hp : e.J (1/2) < i.J (1/2)) : SwitchData i e := by
  have h₀ : (1/2 : ℝ) ∈ Ioo 0 1 := by norm_num
  have he := e.rate.pos (Ioo_subset_Icc_self h₀)
  have hf : m.outer.F e.C.t < m.inner.F e.C.t := by
    apply (one_lt_div (m.outer.pos _ ⟨e.C.t_pos, le_rfl⟩)).mp
    rw [m.matchRatio]
    exact (one_lt_div he).mpr hp
  have h₁ : deriv (i.J - e.J) (1/2) = m.outer.N e.C.t - m.inner.N e.C.t := by
    rw [m.innerN, m.outerN, ((i.rate.diff₀ _ h₀).hasDerivAt.sub (e.rate.diff₀ _ h₀).hasDerivAt).deriv]
    ring
  have hsw := Cut.switch_bound m.inner.toClock m.outer.toClock m.crossing m.matchSpeed hf
    m.decreasing m.exterior m.initial m.endpoint
  rw [m.innerA, m.outerA, m.matchRatio] at hsw
  refine ⟨?_, m.nPos, m.nBound, m.hBound, hsw⟩
  have ha₀ : 0 < e.aTurn := by unfold SingularFlight.aTurn; linarith only [m.nPos, he]
  have hd := Cut.excess_upper m.inner m.outer m.a m.crossing hf m.pre m.post
  rw [← h₁] at hd
  refine ⟨ha₀, e.C.t_pos, m.deltaLo, m.deltaHi, hd.trans_le (m.aLimit.energy_bound e.C.t_pos),
    m.shortSlope, fun ht => hd.trans_le (m.shortExcess ht), m.longSlope, ?_⟩
  intro ht hδ
  obtain ⟨b, hlim, hab, h₁', h₂'⟩ := m.longComparison ht hδ
  rw [h₁]
  exact (Cut.excess_difference m.inner m.outer m.a b e.C.t_pos hf h₁' h₂').trans_le
    (m.aLimit.difference_bound hlim e.C.t_pos hab)


namespace Cut

variable {T : ℝ}

/-- Weak speed comparison from the turn gives the opposite order
of the clock factors. -/
theorem Clock.order (i e : Clock T) (hlim : Tendsto (i.F/e.F) (𝓝[>] 0) (𝓝 1))
    {t : ℝ} (ht : t ∈ Ioc 0 T) (hord : ∀ x ∈ Ioo 0 t, e.u x ≤ i.u x) : i.F t ≤ e.F t := by
  have h : Ioc (0:ℝ) t ⊆ Ioc 0 T := fun _ hx => ⟨hx.1, hx.2.trans ht.2⟩
  have hd := fun x (hx : x ∈ Ioo 0 t) => quotient_deriv i e ⟨hx.1, hx.2.trans_le ht.2⟩
  have hm : AntitoneOn (i.F/e.F) (Ioc 0 t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioc _ _)
      ((i.fCont.div e.fCont (fun _ hx => (e.pos _ hx).ne')).mono h)
    · rw [interior_Ioc]
      exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
    rw [interior_Ioc]
    intro x hx
    have hh := h (Ioo_subset_Ioc_self hx)
    change deriv (i.F/e.F) x ≤ 0
    rw [(hd x hx).deriv]
    apply mul_nonpos_of_nonneg_of_nonpos (div_pos (i.pos _ hh) (e.pos _ hh)).le
    rcases eq_or_lt_of_le (hord x hx) with he | he
    · rw [he, sub_self]
    · exact sub_nonpos.mpr (w_lt he (i.speed x hh).2).le
  apply (div_le_one (e.pos _ ht)).mp
  apply ge_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsGT ht.1] with x hx
  exact hm (Ioo_subset_Ioc_self hx) ⟨ht.1, le_rfl⟩ hx.2.le

theorem psi_order {b u v : ℝ} (hu : 0 < u) (hb : u ≤ b) (huv : u ≤ v) (hv : v ≤ 1) :
    ψ b u ≤ 0 ∧ ψ b u ≤ ψ b v := by
  have hh : ∀ r, ψ b r = (1-r)*(r - b^3/r^2) := by intro r; unfold ψ; ring
  have hp : u - b^3/u^2 ≤ 0 := by
    rw [sub_nonpos, le_div_iff₀ (sq_pos_of_pos hu)]
    nlinarith only [pow_le_pow_left₀ hu.le hb 3]
  have hd : u - b^3/u^2 ≤ v - b^3/v^2 := sub_le_sub huv
    (div_le_div_of_nonneg_left (pow_nonneg (hu.le.trans hb) 3) (sq_pos_of_pos hu)
      (pow_le_pow_left₀ hu.le huv 2))
  rw [hh, hh]
  refine ⟨mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (huv.trans hv)) hp, ?_⟩
  exact (mul_le_mul_of_nonpos_right (sub_le_sub_left huv 1) hp).trans
    (mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hv))

/-- Data needed from the affine flight of slope `31/128`. -/
structure StarBound (e : CutPair T) where
  ref : CutPair T
  limit : AffineLimit ref (1/128)
  init : Tendsto (e.F/ref.F) (𝓝[>] 0) (𝓝 1)
  nInit : Tendsto (ref.N-e.N) (𝓝[>] 0) (𝓝 0)
  nEq : ∀ t, 0 < t → HasDerivAt ref.N (-ref.F t * ψ (base t) (ref.u t)) t
  baseline : ∀ t, 0 < t → ref.u t ≤ base t
  order : ∀ t ∈ Ioo 0 T, ref.u t ≤ e.u t

theorem StarBound.bound {e : CutPair T} (a : StarBound e) (ht : 0 < T) : e.N T < 5/12 := by
  have heq : ∀ t ∈ Ioo 0 T, HasDerivAt (a.ref.N-e.N)
      (-a.ref.F t*ψ (base t) (a.ref.u t) - -e.F t*ψ (base t) (e.u t)) t :=
    fun t h => (a.ref.nEq _ h).sub (e.nEq _ h)
  have hh : 0 ≤ (a.ref.N-e.N) T := by
    refine limit_nonneg ht (a.ref.nCont.sub e.nCont) heq ?_ a.nInit
    intro t h
    have hm := Ioo_subset_Ioc_self h
    have hc := e.toClock.order a.ref.toClock a.init hm (fun x hx => a.order _ ⟨hx.1, hx.2.trans h.2⟩)
    obtain ⟨h₁, h₂⟩ := psi_order (a.ref.speed _ hm).1 (a.baseline _ h.1) (a.order _ h) (e.speed _ hm).2.le
    linarith only [mul_le_mul_of_nonpos_right hc h₁, mul_le_mul_of_nonneg_left h₂ (e.pos _ hm).le]
  have hlim : a.ref.N T ≤ 1/2 - Real.sqrt (1/128) := by
    refine upper_of_limit ht a.nEq ?_ a.limit.nLimit
    intro t h
    have hu := a.limit.speed t h
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (a.limit.pos _ h).le)
      (psi_order hu.1 (a.baseline _ h) le_rfl hu.2.le).1
  have hs : 1/12 < Real.sqrt (1/128) := by
    nlinarith only [Real.sq_sqrt (show (0:ℝ) ≤ 1/128 by norm_num), Real.sqrt_nonneg (1/128)]
  exact (sub_nonneg.mp hh).trans_lt (by linarith only [hlim, hs])

end Cut

end FourCycles.Jacobi
