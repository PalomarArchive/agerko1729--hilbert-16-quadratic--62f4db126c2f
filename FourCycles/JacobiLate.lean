module

public import FourCycles.JacobiColumnBounds

@[expose] public section

/-!
# Exclusion of a late switch (Lemma 15.10)

The ratio of the exterior speed to the affine speed can cross one
only upwards. A switch beyond that crossing forces incompatible
orders of the two incoming columns.
-/

noncomputable section

namespace FourCycles.Jacobi

open Set Filter
open scoped Topology

variable {tE tiEE teEE T : ℝ}

private theorem maximum_slope {f : ℝ → ℝ} {x y : ℝ} (h : x < y)
    (hc : ContinuousOn f (Icc x y)) (hv : f x < f y) :
    ∃ z ∈ Ioc x y, f y ≤ f z ∧ 0 ≤ deriv f z := by
  obtain ⟨u, hu, hm⟩ := isCompact_Icc.exists_isMaxOn ⟨x, le_rfl, h.le⟩ hc
  have hl : f y ≤ f u := hm ⟨h.le, le_rfl⟩
  have hu' := hu.1.lt_of_ne (fun he => (hv.trans_le hl).ne (congrArg f he))
  refine ⟨u, ⟨hu', hu.2⟩, hl, ?_⟩
  by_contra! hn
  obtain ⟨r, hr, hr'⟩ := ((falls hn).and (Ioo_mem_nhdsLT hu')).exists
  exact hr.not_ge (hm ⟨hr'.1.le, hr'.2.le.trans hu.2⟩)

namespace Visits

variable {i : SingularFlight tE tiEE} (a : Visits i T)

def shift (t : ℝ) := a.z t*(a.m t+1/3)/4 - 3*(1-a.m t)/(4*a.z t)

theorem shift_neg {t : ℝ} (ht : t ∈ Ioo 0 T) (hm : a.m t < 1/2) : a.shift t < 0 := by
  have hz := a.z_mem (Ioo_subset_Ioc_self ht)
  unfold shift
  rw [sub_neg, lt_div_iff₀ (mul_pos (by norm_num) hz.1)]
  nlinarith only [hm, mul_le_mul_of_nonneg_left hm.le (sq_nonneg (a.z t)),
    pow_lt_one₀ hz.1.le hz.2 (by norm_num : 2 ≠ 0)]

theorem m_eq {t : ℝ} (ht : t ∈ Ioo 0 T) :
    deriv a.m t = a.z t*(a.input t-2/9) + a.shift t*(a.m t-1/3) := by
  have hz := (a.z_mem (Ioo_subset_Ioc_self ht)).1
  rw [(a.m_deriv ht).deriv, shift, input]
  field_simp
  ring

variable (hord : AntitoneOn a.input (Ioo 0 T)) (hbar : ∀ t ∈ Ioo 0 T, a.m t < 1/2)

include hord hbar in
theorem m_early {t : ℝ} (ht : t ∈ Ioo 0 T) (hi : 2/9 < a.input t) : 1/3 < a.m t := by
  have hsub : Ioc (0:ℝ) t ⊆ Ioo 0 T := fun x hx => ⟨hx.1, hx.2.trans_lt ht.2⟩
  have hd : ∀ x ∈ Ioc 0 t, a.m x ≤ 1/3 → deriv (-a.m) x < 0 := by
    intro x hx hm
    have hv := hsub hx
    have hh := hi.trans_le (hord hv ht hx.2)
    rw [((a.m_deriv hv).differentiableAt.hasDerivAt.neg).deriv, neg_neg_iff_pos, a.m_eq hv]
    exact add_pos_of_pos_of_nonneg (mul_pos (a.z_mem (Ioo_subset_Ioc_self hv)).1 (sub_pos.mpr hh))
      (mul_nonneg_of_nonpos_of_nonpos (a.shift_neg hv (hbar _ hv)).le (sub_nonpos.mpr hm))
  by_contra! hn
  obtain ⟨x, hx, hv⟩ := ((falls (hd _ ⟨ht.1, le_rfl⟩ hn)).and (Ioo_mem_nhdsLT ht.1)).exists
  have hl : a.m x < 1/3 := (neg_lt_neg_iff.mp hx).trans_le hn
  obtain ⟨y, hy, hw⟩ := ((a.m_limit.eventually (eventually_gt_nhds hl)).and (Ioo_mem_nhdsGT hv.1)).exists
  have hm : Icc y x ⊆ Ioc 0 t := fun _ hr => ⟨hw.1.trans_le hr.1, hr.2.trans hv.2.le⟩
  obtain ⟨z, hz, hge, hder⟩ := maximum_slope (f := -a.m) hw.2
    (fun r hr => (a.m_deriv (hsub (hm hr))).neg.continuousAt.continuousWithinAt) (neg_lt_neg hy)
  exact (hd _ (hm (Ioc_subset_Icc_self hz)) ((neg_le_neg_iff.mp hge).trans hl.le)).not_ge hder

include hord hbar in
theorem m_order {x y : ℝ} (hx : x ∈ Ioo 0 T) (hy : y ∈ Ioo 0 T) (hxy : x ≤ y)
    (hm : a.m x ≤ 1/3) : a.m y ≤ 1/3 := by
  rcases hxy.eq_or_lt with rfl | hlt
  · exact hm
  have hs : a.input x ≤ 2/9 := le_of_not_gt (fun h => (a.m_early hord hbar hx h).not_ge hm)
  by_contra! hn
  have hi : Icc x y ⊆ Ioo 0 T := fun _ hw => ⟨hx.1.trans_le hw.1, hw.2.trans_lt hy.2⟩
  obtain ⟨z, hz, hv, hd⟩ := maximum_slope hlt
    (fun r hr => (a.m_deriv (hi hr)).continuousAt.continuousWithinAt) (hm.trans_lt hn)
  have hz' := hi (Ioc_subset_Icc_self hz)
  rw [a.m_eq hz'] at hd
  exact (add_neg_of_nonpos_of_neg
    (mul_nonpos_of_nonneg_of_nonpos (a.z_mem (Ioo_subset_Ioc_self hz')).1.le
      (sub_nonpos.mpr ((hord hx hz' hz.1.le).trans hs)))
    (mul_neg_of_neg_of_pos (a.shift_neg hz' (hbar _ hz')) (sub_pos.mpr (hn.trans_le hv)))).not_ge hd

end Visits


namespace Visits

variable {i : SingularFlight tE tiEE} (a : Visits i T)

def relative (t : ℝ) := a.u t * Real.exp (t/3)

theorem relative_pos {t : ℝ} (ht : t ∈ Ioc 0 T) : 0 < a.relative t :=
  mul_pos (a.ratio_mem ht).1 (Real.exp_pos _)

theorem relative_deriv {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt a.relative (a.relative t * (1/3-a.m t)) t := by
  convert! (a.speed_deriv ht).mul ((hasDerivAt_id t).div_const 3).exp using 1
  simp only [relative, id_eq]
  ring

theorem relative_limit : Tendsto a.relative (𝓝[>] 0) (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  simpa only [relative, zero_div, Real.exp_zero, mul_one] using! a.u_limit.mul (h.div_const 3).rexp

theorem relative_base {t : ℝ} : Cut.base t ≤ a.u t ↔ 1 ≤ a.relative t := by
  rw [Cut.base, neg_div, Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
  rfl

variable (hord : AntitoneOn a.input (Ioo 0 T)) (hbar : ∀ t ∈ Ioo 0 T, a.m t < 1/2)

include hord hbar in
/-- If the returning speed is already above the baseline, its
relative growth is nonnegative. -/
theorem m_small {t : ℝ} (ht : t ∈ Ioo 0 T) (h : Cut.base t ≤ a.u t) : a.m t ≤ 1/3 := by
  by_contra! hn
  have hi : Ioc (0:ℝ) t ⊆ Ioo 0 T := fun _ hx => ⟨hx.1, hx.2.trans_lt ht.2⟩
  have hd : StrictAntiOn a.relative (Ioc 0 t) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
      (fun x hx => (a.relative_deriv (hi hx)).continuousAt.continuousWithinAt)
    rw [interior_Ioc]
    intro x hx
    have hx' := hi (Ioo_subset_Ioc_self hx)
    rw [(a.relative_deriv hx').deriv]
    exact mul_neg_of_pos_of_neg (a.relative_pos (Ioo_subset_Ioc_self hx'))
      (sub_neg.mpr (lt_of_not_ge (fun hv => hn.not_ge (a.m_order hord hbar hx' ht hx.2.le hv))))
  obtain ⟨y, hy, hy'⟩ := exists_between ht.1
  have hle : a.relative y ≤ 1 := by
    apply ge_of_tendsto a.relative_limit
    filter_upwards [Ioo_mem_nhdsGT hy] with x hx
    exact (hd ⟨hx.1, (hx.2.trans hy').le⟩ ⟨hy, hy'.le⟩ hx.2).le
  exact ((hd ⟨hy, hy'.le⟩ ⟨ht.1, le_rfl⟩ hy').trans_le hle).not_ge (a.relative_base.mp h)

include hord hbar in
theorem baseline_order {x y : ℝ} (hx : x ∈ Ioo 0 T) (hy : y ∈ Ioo 0 T) (hxy : x ≤ y)
    (hbase : Cut.base x ≤ a.u x) : Cut.base y ≤ a.u y := by
  have hm := a.m_small hord hbar hx hbase
  have hi : Icc x y ⊆ Ioo 0 T := fun _ hw => ⟨hx.1.trans_le hw.1, hw.2.trans_lt hy.2⟩
  have hd : MonotoneOn a.relative (Icc x y) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun _ ht => (a.relative_deriv (hi ht)).continuousAt.continuousWithinAt)
      (fun _ ht => (a.relative_deriv (hi (interior_subset ht))).differentiableAt.differentiableWithinAt)
    intro t ht
    have h := interior_subset ht
    rw [(a.relative_deriv (hi h)).deriv]
    exact mul_nonneg (a.relative_pos (Ioo_subset_Ioc_self (hi h))).le
      (sub_nonneg.mpr (a.m_order hord hbar hx (hi h) h.1 hm))
  exact a.relative_base.mpr ((a.relative_base.mp hbase).trans (hd ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy))

include hbar in
/-- An early switch can occur only at turn slope above `2/9`. -/
theorem input_large {t : ℝ} (ht : t ∈ Ioo 0 T) (he : a.u t < Cut.base t) :
    ∃ x ∈ Ioo 0 T, 2/9 < a.input x := by
  by_contra! hn
  have hm : ∀ x ∈ Ioo 0 T, a.m x ≤ 1/3 := by
    intro x hx
    by_contra! hp
    obtain ⟨y, h₁, h₂⟩ := ((a.m_limit.eventually (eventually_lt_nhds hp)).and (Ioo_mem_nhdsGT hx.1)).exists
    have hi : Icc y x ⊆ Ioo 0 T := fun _ hu => ⟨h₂.1.trans_le hu.1, hu.2.trans_lt hx.2⟩
    obtain ⟨z, hz, hv, hd⟩ := maximum_slope h₂.2
      (fun _ hu => (a.m_deriv (hi hu)).continuousAt.continuousWithinAt) h₁
    have h := hi (Ioc_subset_Icc_self hz)
    rw [a.m_eq h] at hd
    exact (add_neg_of_nonpos_of_neg
      (mul_nonpos_of_nonneg_of_nonpos (a.z_mem (Ioo_subset_Ioc_self h)).1.le (sub_nonpos.mpr (hn _ h)))
      (mul_neg_of_neg_of_pos (a.shift_neg h (hbar _ h)) (sub_pos.mpr (hp.trans_le hv)))).not_ge hd
  have hd : MonotoneOn a.relative (Ioo 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
      (fun _ hs => (a.relative_deriv hs).continuousAt.continuousWithinAt)
      (fun _ hs => (a.relative_deriv (interior_subset hs)).differentiableAt.differentiableWithinAt)
    intro s hs
    rw [(a.relative_deriv (interior_subset hs)).deriv]
    exact mul_nonneg (a.relative_pos (Ioo_subset_Ioc_self (interior_subset hs))).le
      (sub_nonneg.mpr (hm _ (interior_subset hs)))
  apply he.not_ge
  apply a.relative_base.mpr
  apply le_of_tendsto a.relative_limit
  filter_upwards [Ioo_mem_nhdsGT ht.1] with x hx
  exact hd ⟨hx.1, hx.2.trans ht.2⟩ ht hx.2.le

end Visits


namespace Late

/-- Functions of `w = u/(1-u)`. -/
def η (x : ℝ) := (1+x)/x^2
def d (x : ℝ) := -(x+2)/x^3
def c (x : ℝ) := 2*(x+3)/x^4

theorem d_neg {x : ℝ} (hx : 0 < x) : d x < 0 := div_neg_of_neg_of_pos (by linarith) (pow_pos hx _)

theorem d_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt d (c x) x := by
  convert! ((hasDerivAt_id x).add_const 2).neg.div (hasDerivAt_pow 3 x) (pow_ne_zero _ hx.ne') using 1
  simp only [id_eq, Pi.neg_apply, c]
  field_simp
  ring

theorem d_mono : MonotoneOn d (Ioi 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
    (fun x hx => (d_deriv hx).continuousAt.continuousWithinAt)
    (fun x hx => (d_deriv (interior_subset hx)).differentiableAt.differentiableWithinAt)
  intro x hx
  have hp : 0 < x := interior_subset hx
  rw [(d_deriv hp).deriv, c]
  positivity

theorem tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : η y + (x-y)*d y ≤ η x := by
  have he : η x - (η y + (x-y)*d y) = (x-y)^2*(x*y+2*x+y)/(y^3*x^2) := by
    unfold η d
    field_simp
    ring
  rw [← sub_nonneg, he]
  positivity

theorem strict {x m : ℝ} (hx : 0 < x) (hm : m ≤ 1/3 ∨ (3+x)*m < 1+x) :
    0 < η x - (1+x)*d x - c x*(x*(1+x)*m) := by
  have h : η x - (1+x)*d x - c x*(x*(1+x)*m) = 2*(1+x)/x^3*(1+x-(3+x)*m) := by
    unfold η d c
    field_simp
    ring
  rw [h]
  apply mul_pos (by positivity)
  rcases hm with hm | hm
  · linarith only [mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ 3+x), hx]
  · exact sub_pos.mpr hm

/-- The active support gives a strictly negative derivative. -/
theorem gap_sign {x y z m A B : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : y ≤ z)
    (hord : z = y ∨ x ≤ y) (hm : m ≤ 1/3 ∨ (3+z)*m < 1+z) (hf : 0 < B) (hg : B < A) :
    A*((1+x)*d z-η x) - B*((1+y)*d z-η y) + (A-B)*c z*(z*(1+z)*m) < 0 := by
  have hz' := hy.trans_le hz
  have h : (x-y)*d z ≤ (x-y)*d y := by
    rcases hord with rfl | h
    · rfl
    exact mul_le_mul_of_nonpos_left (d_mono hy hz' hz) (sub_nonpos.mpr h)
  have ha : (1+x)*d z-η x ≤ (1+y)*d z-η y := by linarith only [h, tangent hx hy]
  have hb : c z*(z*(1+z)*m) < η y-(1+y)*d z := by linarith only [strict hz' hm, tangent hy hz']
  linarith only [mul_le_mul_of_nonneg_left ha (hf.trans hg).le, mul_lt_mul_of_pos_left hb (sub_pos.mpr hg)]

theorem w_pos {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : 0 < Cut.w x := div_pos hx.1 (sub_pos.mpr hx.2)

theorem w_le {x y : ℝ} (hx : x < 1) (hy : y < 1) (h : x ≤ y) : Cut.w x ≤ Cut.w y := by
  unfold Cut.w
  rw [div_le_div_iff₀ (sub_pos.mpr hx) (sub_pos.mpr hy)]
  nlinarith only [h]

theorem w_eq {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    η (Cut.w x) = (1-x)/x^2 ∧ d (Cut.w x) = (1-x)^2*(x-2)/x^3 := by
  have h := hx.1
  have h' := sub_pos.mpr hx.2
  unfold Cut.w η d
  constructor <;> field_simp <;> ring

theorem w_deriv {f : ℝ → ℝ} {x m : ℝ} (hx : f x < 1) (hd : HasDerivAt f (-m*f x) x) :
    HasDerivAt (Cut.w ∘ f) (-(Cut.w (f x)*(1+Cut.w (f x))*m)) x := by
  have h := sub_pos.mpr hx
  convert! hd.div (hd.const_sub 1) h.ne' using 1
  unfold Cut.w
  field_simp
  ring

theorem base_eq (t : ℝ) : Cut.base t^3 = Real.exp (-t) := by
  rw [Cut.base, ← Real.exp_nat_mul]
  congr 1
  ring

theorem base_deriv (t : ℝ) : HasDerivAt Cut.base (-(1/3)*Cut.base t) t := by
  convert! ((hasDerivAt_id t).neg.div_const 3).exp using 1
  simp only [Cut.base, id_eq, Pi.neg_apply]
  ring

theorem base_mem {t : ℝ} (ht : 0 < t) : Cut.base t ∈ Ioo (0:ℝ) 1 :=
  ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩

end Late


namespace Late

variable {i : SingularFlight tE tiEE} {e : SingularFlight tE teEE}
  (a : Visits i T) (b : Visits e T)

def branch (f : ℝ → ℝ) (t : ℝ) :=
  a.h t - b.h t - (a.F t-b.F t)*Real.exp (-t)*d (Cut.w (f t))

def gap (t : ℝ) := min (branch a b b.u t) (branch a b Cut.base t)

theorem h_deriv {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt a.h (-(Real.exp (-t)*a.F t*η (Cut.w (a.u t)))) t := by
  rw [(w_eq (a.ratio_mem (Ioo_subset_Ioc_self ht))).1, ← base_eq]
  convert! a.h_deriv ht using 1
  ring

theorem branch_cont {f : ℝ → ℝ} (hf : ContinuousOn f (Ioc 0 T))
    (hu : ∀ t ∈ Ioc 0 T, f t ∈ Ioo (0:ℝ) 1) : ContinuousOn (branch a b f) (Ioc 0 T) := by
  have hw : ContinuousOn (Cut.w ∘ f) (Ioc 0 T) :=
    hf.div (continuousOn_const.sub hf) (fun _ ht => (sub_pos.mpr (hu _ ht).2).ne')
  have hc : ContinuousOn d (Ioi 0) := fun _ hx => (d_deriv hx).continuousAt.continuousWithinAt
  exact (a.h_cont.sub b.h_cont).sub (((a.clock.fCont.sub b.clock.fCont).mul continuousOn_id.neg.rexp).mul
    (hc.comp hw (fun _ ht => w_pos (hu _ ht))))

theorem branch_le {f g : ℝ → ℝ} {t : ℝ} (hg : 0 < g t) (hf : f t < 1) (hfg : g t ≤ f t)
    (hF : b.F t ≤ a.F t) : branch a b f t ≤ branch a b g t := by
  have hu : Cut.w (g t) ≤ Cut.w (f t) := w_le (hfg.trans_lt hf) hf hfg
  have hp := w_pos ⟨hg, hfg.trans_lt hf⟩
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (d_mono hp (hp.trans_le hu) hu)
    (mul_nonneg (sub_nonneg.mpr hF) (Real.exp_pos _).le)) _

theorem branch_drop {f : ℝ → ℝ} {t m : ℝ} (ht : t ∈ Ioo 0 T) (hf : f t ∈ Ioo (0:ℝ) 1)
    (hd : HasDerivAt f (-m*f t) t) (hm : m ≤ 1/3 ∨ (3+Cut.w (f t))*m < 1+Cut.w (f t))
    (hle : b.u t ≤ f t) (hs : f t = b.u t ∨ a.u t ≤ b.u t) (hF : b.F t < a.F t) :
    ∀ᶠ x in 𝓝[>] t, branch a b f x < branch a b f t := by
  let u := Cut.w (a.u t)
  let v := Cut.w (b.u t)
  let w := Cut.w (f t)
  have ht' := Ioo_subset_Ioc_self ht
  have hi := a.ratio_mem ht'
  have he := b.ratio_mem ht'
  have h := (((a.F_deriv ht).sub (b.F_deriv ht)).mul (hasDerivAt_id t).neg.exp).mul
    ((d_deriv (w_pos hf)).comp t (w_deriv hf.2 hd))
  have hg : HasDerivAt (branch a b f) (Real.exp (-t) *
      (a.F t*((1+u)*d w-η u) - b.F t*((1+v)*d w-η v) + (a.F t-b.F t)*c w*(w*(1+w)*m))) t := by
    convert! ((h_deriv a ht).sub (h_deriv b ht)).sub h using 1
    simp only [id_eq, Function.comp_apply, Pi.neg_apply, Pi.mul_apply, Pi.sub_apply, u, v, w]
    ring
  have hs' : w = v ∨ u ≤ v := hs.imp (congrArg Cut.w) (w_le hi.2 he.2)
  have hv := gap_sign (w_pos hi) (w_pos he) (w_le he.2 hf.2 hle) hs' hm (b.F_pos ht') hF
  have hpos : 0 < deriv (-branch a b f) t := by
    rw [hg.neg.deriv, neg_pos]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) hv
  filter_upwards [grows hpos] with x hx
  exact neg_lt_neg_iff.mp hx

/-- At equality with the baseline a smooth active support suffices.
No derivative of the minimum of the two supports is needed. -/
theorem decreasing (sw : Cut.OneSwitch a.clock b.clock)
    (hF : b.F T < a.F T) (hlate : Cut.base sw.time ≤ b.u sw.time)
    (hord : AntitoneOn b.input (Ioo 0 T)) (hbar : ∀ t ∈ Ioo 0 T, b.m t < 1/2) :
    StrictAntiOn (gap a b) (Ioc 0 T) := by
  have hbase : ContinuousOn Cut.base (Ioc 0 T) := fun _ _ => (base_deriv _).continuousAt.continuousWithinAt
  have hc' : Continuous (fun z : ℝ × ℝ => min z.1 z.2) := by fun_prop
  have hc : ContinuousOn (gap a b) (Ioc 0 T) := hc'.comp_continuousOn
    ((branch_cont a b b.clock.uCont (fun _ ht => b.ratio_mem ht)).prodMk
      (branch_cont a b hbase (fun _ ht => base_mem ht.1)))
  refine Cut.strictAnti_of_right_drop hc ?_
  intro t ht
  have ht' := Ioo_subset_Ioc_self ht
  have hf : b.F t < a.F t := sw.positive hF ht'
  have hu := b.ratio_mem ht'
  have hb := base_mem ht.1
  rcases le_or_gt (Cut.base t) (b.u t) with h | h
  · have hp := branch_le a b hb.1 hu.2 h hf.le
    have hd := branch_drop a b ht hu (b.speed_deriv ht) (Or.inl (b.m_small hord hbar ht h)) le_rfl (Or.inl rfl) hf
    filter_upwards [hd] with x hx
    exact (min_le_left _ _).trans_lt (hx.trans_eq (min_eq_left hp).symm)
  · have hlt : t < sw.time := lt_of_not_ge fun hx =>
      h.not_ge (b.baseline_order hord hbar sw.atTime ht hx hlate)
    have hp := branch_le a b hu.1 hb.2 h.le hf.le
    have hd := branch_drop a b ht hb (base_deriv _) (Or.inl le_rfl) h.le (Or.inr (sw.before _ ⟨ht.1, hlt⟩).le) hf
    filter_upwards [hd] with x hx
    exact (min_le_right _ _).trans_lt (hx.trans_eq (min_eq_right hp).symm)

end Late


namespace Late

variable {i : SingularFlight tE tiEE} {e : SingularFlight tE teEE}
  (a : Visits i T) (b : Visits e T)

theorem branch_limit : Tendsto (branch a b b.u) (𝓝[>] 0) (𝓝 0) := by
  have h₁ := ((b.u_slope.pow 2).mul (b.u_limit.sub_const 2)).div (b.u_limit.pow 3) (by norm_num)
  have h₂ : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h := (a.column_limits.2.sub b.column_limits.2).sub
    (((a.F₂.sub b.F₂).mul h₂.neg.rexp).mul h₁)
  simp only [sub_self, zero_mul] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT a.duration_pos] with t ht
  have hp := ht.1
  have hu := b.ratio_mem (Ioo_subset_Ioc_self ht)
  have hv := hu.1
  rw [branch, (w_eq hu).2]
  simp only [Pi.div_apply]
  field_simp
  ring

/-- Lemma 15.10 for a strictly positive turn difference. -/
theorem column (sw : Cut.OneSwitch a.clock b.clock)
    (hF : b.F T < a.F T) (hlate : Cut.base sw.time ≤ b.u sw.time)
    (hord : AntitoneOn b.input (Ioo 0 T)) (hbar : ∀ t ∈ Ioo 0 T, b.m t < 1/2) :
    i.hTurn < e.hTurn := by
  have hd := decreasing a b sw hF hlate hord hbar
  have ht : T ∈ Ioc (0:ℝ) T := ⟨a.duration_pos, le_rfl⟩
  have hz := Ioo_subset_Ioc_self sw.atTime
  have hs : gap a b sw.time ≤ 0 := by
    apply ge_of_tendsto (branch_limit a b)
    filter_upwards [Ioo_mem_nhdsGT sw.atTime.1] with x hx
    exact (hd ⟨hx.1, (hx.2.trans_le hz.2).le⟩ hz hx.2).le.trans (min_le_left _ _)
  have hneg := (hd hz ht sw.atTime.2).trans_le hs
  have h : ∀ f : ℝ → ℝ, f T ∈ Ioo (0:ℝ) 1 → i.hTurn-e.hTurn ≤ branch a b f T := by
    intro f hf
    rw [branch, a.terminal.2.1, b.terminal.2.1]
    have hv := mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr hF) (Real.exp_pos (-T))) (d_neg (w_pos hf))
    linarith only [hv]
  exact sub_neg.mp ((le_min (h _ (b.ratio_mem ht)) (h _ (base_mem ht.1))).trans_lt hneg)

end Late

namespace Visits

variable {i : SingularFlight tE tiEE} {e : SingularFlight tE teEE}
  (a : Visits i T) (b : Visits e T)

theorem cap (ext : ∀ r ∈ Ioo (0:ℝ) 1, 0 ≤ e.Z r) (hd : 1/128 ≤ e.δ) :
    ∀ s ∈ Ioo (0:ℝ) e.C.t, e.C.a s ≤ 31/128 := by
  intro s hs
  unfold SingularFlight.δ at hd
  linarith only [hd, slope_max ext hs]

theorem early_incoming (sw : Cut.OneSwitch a.clock b.clock)
    (h₀ : i.C.U 0 = e.C.U 0) (h₁ : i.C.V i.C.t = e.C.V e.C.t)
    (hturn : e.J (1/2) < i.J (1/2)) (ext : ∀ r ∈ Ioo (0:ℝ) 1, 0 ≤ e.Z r) (hd : 1/128 ≤ e.δ)
    (hdec : ∀ t ∈ Ioo 0 T, deriv a.u t ≤ 0) :
    e.hTurn < i.hTurn := by
  have hs := cap ext hd
  have hw : ∀ s ∈ Ioo 0 e.C.τ, e.C.a s ≤ 1/4 :=
    fun s h => (hs s ⟨h.1, h.2.trans e.C.turn.2⟩).trans (by norm_num)
  have hbar := b.m_half hw
  have hex : ∀ t ∈ Ioo 0 T, -b.u t < deriv b.u t := by
    intro t ht
    rw [(b.speed_deriv ht).deriv]
    nlinarith only [mul_lt_mul_of_pos_right (hbar _ ht) (b.ratio_mem (Ioo_subset_Ioc_self ht)).1,
      (b.ratio_mem (Ioo_subset_Ioc_self ht)).1]
  obtain ⟨he, heq⟩ := a.terminal_match b h₀ h₁
  have hj : 0 < e.J (1/2) := e.rate.pos (by norm_num)
  have hr := (one_lt_div hj).mpr hturn
  have hf : b.F T < a.F T := (one_lt_div (b.F_pos ⟨b.duration_pos, le_rfl⟩)).mp (heq.symm ▸ hr)
  have ha : a.A T < a.F T / b.F T * b.A T :=
    Cut.switch_bound a.clock b.clock sw he hf hdec hex (a.gap_limit b) (b.endpoint_bound hw).le
  rw [a.terminal.1, b.terminal.1, heq] at ha
  have hh : e.hTurn < i.hTurn := by
    have hl := b.incoming_bound (fun s h => hs s ⟨e.C.turn.1.trans h.1, h.2⟩)
    have hpos : 0 < e.hTurn := (Real.sqrt_nonneg _).trans_lt hl
    have he' : i.aTurn+i.hTurn = i.J (1/2)/e.J (1/2)*(e.aTurn+e.hTurn) := by
      unfold SingularFlight.aTurn SingularFlight.hTurn
      field_simp
      ring
    linarith only [he', ha, mul_lt_mul_of_pos_right hr hpos]
  exact hh

theorem early (sw : Cut.OneSwitch a.clock b.clock)
    (h₀ : i.C.U 0 = e.C.U 0) (h₁ : i.C.V i.C.t = e.C.V e.C.t)
    (hturn : e.J (1/2) < i.J (1/2)) (ext : ∀ r ∈ Ioo (0:ℝ) 1, 0 ≤ e.Z r) (hd : 1/128 ≤ e.δ)
    (hdec : ∀ t ∈ Ioo 0 T, deriv a.u t ≤ 0) :
    b.u sw.time < Cut.base sw.time ∧ e.δ < 1/36 ∧
      ∀ t ∈ Ioo 0 T, Cut.base t < b.u t → b.u t ≤ a.u t := by
  have hs := cap ext hd
  have hord := b.input_anti ext
  have hw : ∀ s ∈ Ioo 0 e.C.τ, e.C.a s ≤ 1/4 :=
    fun s h => (hs s ⟨h.1, h.2.trans e.C.turn.2⟩).trans (by norm_num)
  have hbar := b.m_half hw
  have hh := a.early_incoming b sw h₀ h₁ hturn ext hd hdec
  have ht := a.terminal_match b h₀ h₁
  have hr := (one_lt_div (e.rate.pos (by norm_num))).mpr hturn
  have hf : b.F T < a.F T := (one_lt_div (b.F_pos ⟨b.duration_pos, le_rfl⟩)).mp (ht.2.symm ▸ hr)
  have h : b.u sw.time < Cut.base sw.time := by
    by_contra! hn
    exact (Late.column a b sw hf hn hord hbar).not_ge hh.le
  refine ⟨h, ?_, ?_⟩
  · obtain ⟨x, hx, hval⟩ := b.input_large hbar sw.atTime h
    unfold input at hval
    unfold SingularFlight.δ
    linarith only [hval, slope_max ext (b.out_mem hx)]
  · intro x hx hc
    have hh : sw.time < x := lt_of_not_ge fun hu =>
      h.not_ge (b.baseline_order hord hbar hx sw.atTime hu hc.le)
    exact sw.after x ⟨hh, hx.2⟩

end Visits


/-- Comparisons with the affine flights of deficits `δ`, `2δ`,
and `1/128`. Only their speed, limit and size data are needed here. -/
structure AffineEstimates {i : SingularFlight tE tiEE} {e : SingularFlight tE teEE}
    (a : Visits i e.C.t) (b : Visits e e.C.t) where
  star : Cut.StarBound b.moving
  outer : Cut.CutPair e.C.t
  limit : Cut.AffineLimit outer e.δ
  initial : Tendsto (b.F/outer.F) (𝓝[>] 0) (𝓝 1)
  order : ∀ t ∈ Ioo 0 e.C.t, outer.u t ≤ b.u t
  shortSlope : e.C.t ≤ 8 → e.aTurn ≤ 1/2 + e.δ + 2/e.C.t
  shortExcess : e.C.t ≤ 8 → outer.energy e.C.t ≤ min (e.C.t^2/1080) (1/250)
  longSlope : 8 < e.C.t → e.aTurn ≤ 11/20 + e.δ
  long : 8 < e.C.t → e.δ < 9/1000 → ∃ inner : Cut.CutPair e.C.t,
    Cut.AffineLimit inner (2*e.δ) ∧ Tendsto (inner.F/a.F) (𝓝[>] 0) (𝓝 1) ∧
    (∀ t, 0 < t → outer.u t ≤ inner.u t ∧ inner.u t ≤ Cut.base t ∧ inner.F t ≤ outer.F t) ∧
    (∀ t ∈ Ioo 0 e.C.t, a.u t ≤ inner.u t)

/-- Derive the switch and cut data from the two visits and the
affine estimates. -/
theorem Visits.matched {i : SingularFlight tE tiEE} {e : SingularFlight tE teEE}
    (a : Visits i e.C.t) (b : Visits e e.C.t)
    (h₀ : i.C.U 0 = e.C.U 0) (h₁ : i.C.V i.C.t = e.C.V e.C.t)
    (hturn : e.J (1/2) < i.J (1/2)) (ext : ∀ r ∈ Ioo (0:ℝ) 1, 0 ≤ e.Z r) (hd : 1/128 ≤ e.δ)
    (hdec : ∀ t ∈ Ioo 0 e.C.t, deriv a.u t ≤ 0) (ho : a.Ordered b) (p : AffineEstimates a b) :
    Nonempty (MatchedCuts i e) := by
  obtain ⟨sw, _⟩ := a.orderSwitch b ho
  obtain ⟨hmatch, hratio⟩ := a.terminal_match b h₀ h₁
  obtain ⟨_, hhi, hpost⟩ := a.early b sw h₀ h₁ hturn ext hd hdec
  have hs := Visits.cap ext hd
  have hw : ∀ s ∈ Ioo 0 e.C.τ, e.C.a s ≤ 1/4 :=
    fun s h => (hs s ⟨h.1, h.2.trans e.C.turn.2⟩).trans (by norm_num)
  have hbar := b.m_half hw
  have hex : ∀ t ∈ Ioo 0 e.C.t, -b.u t < deriv b.u t := by
    intro t ht
    rw [(b.speed_deriv ht).deriv]
    nlinarith only [mul_lt_mul_of_pos_right (hbar _ ht) (b.ratio_mem (Ioo_subset_Ioc_self ht)).1,
      (b.ratio_mem (Ioo_subset_Ioc_self ht)).1]
  have hf : ∀ t ∈ Ioo 0 e.C.t, b.F t ≤ p.outer.F t := by
    intro t ht
    exact b.clock.order p.outer.toClock p.initial (Ioo_subset_Ioc_self ht)
      (fun x hx => p.order _ ⟨hx.1, hx.2.trans ht.2⟩)
  refine ⟨⟨a.moving, b.moving, p.outer, p.limit, sw, hmatch, hratio, a.terminal.1, b.terminal.1,
    a.terminal.2.2, b.terminal.2.2, hdec, hex, a.gap_limit b, (b.endpoint_bound hw).le,
    fun x hx _ => ⟨p.order _ hx, hf _ hx⟩, hpost, hd, hhi, b.N_positive ext,
    b.terminal.2.2.symm.trans_lt (p.star.bound e.C.t_pos),
    b.incoming_bound (fun s h => hs s ⟨e.C.turn.1.trans h.1, h.2⟩),
    p.shortSlope, p.shortExcess, p.longSlope, ?_⟩⟩
  intro ht hδ
  obtain ⟨c, hc, hi, hh, hle⟩ := p.long ht hδ
  refine ⟨c, hc, hh, ?_, ?_⟩
  · intro t h
    have hb : b.u t ≤ Cut.base t := by
      by_contra! hn
      exact hn.not_ge (((hpost t h hn).trans (hle t h)).trans (hh t h.1).2.1)
    exact ⟨p.order _ h, hb, hf _ h⟩
  · intro t h
    exact ⟨hle _ h, (hh _ h.1).2.1, c.toClock.order a.clock hi (Ioo_subset_Ioc_self h)
      (fun x hx => hle _ ⟨hx.1, hx.2.trans h.2⟩)⟩


/-- Inputs for the high-slope proof in terms of actual moving visits.
Analytic section data remain in `SingularFlight`. The force inequalities
and branch split remain in `RootComparison`. The order condition
is the single imbalance switch. -/
structure VisitData (d3 : ℝ) where
  tE : ℝ
  tiEE : ℝ
  teEE : ℝ
  i : SingularFlight tE tiEE
  e : SingularFlight tE teEE
  duration : d3 = Real.exp (-e.C.t) * (tiEE - teEE)
  launch : i.C.U 0 = e.C.U 0
  finish : i.C.V i.C.t = e.C.V e.C.t
  upper : i.δ < 0
  vI : Visits i e.C.t
  vE : Visits e e.C.t
  inner : HeightData i
  outer : HeightData e
  innerEnd : inner.n 0 = i.C.V i.C.t
  outerEnd : outer.n 0 = e.C.V e.C.t
  distinctForces : ∃ x ∈ Ioo 0 (min inner.H outer.H), inner.W x ≠ outer.W x
  sectionForce : vE.W = outer.W
  sectionHeight : vE.Y = outer.Y
  incoming : Incoming
  inForce : incoming.W = outer.W
  inHeight : incoming.H = outer.H
  inTime : ∀ s ∈ Ioo e.C.τ e.C.t, outer.Y s ∈ Ioc 0 incoming.H
  inVelocity : ∀ s ∈ Ioo e.C.τ e.C.t, -e.vel s = incoming.n (outer.Y s)
  roots : RootComparison i e
  ordered : vI.Ordered vE

/-- In the positive-turn case, the final condition excludes
additional stationary points on the outgoing leg. -/
structure VisitComparison (d3 : ℝ) extends VisitData d3 where
  lower : 1/128 ≤ e.δ
  early : e.J (1/2) < i.J (1/2) → (∀ t ∈ Ioo 0 e.C.t, deriv vI.u t ≤ 0) ∧
    Nonempty (AffineEstimates vI vE) ∧ 1/2 ≤ (roots.leg (-1) (Or.inl rfl)).stop

def VisitComparison.flight {d3 : ℝ} (p : VisitComparison d3) : FlightComparison d3 where
  tE := p.tE
  tiEE := p.tiEE
  teEE := p.teEE
  i := p.i
  e := p.e
  duration := p.duration
  time := p.vI.duration.symm
  launch := p.launch
  finish := p.finish
  lower := lt_of_lt_of_le (by norm_num) p.lower
  upper := p.upper
  exterior := p.roots.exterior
  innerHeight := p.inner
  outerHeight := p.outer
  innerEnd := p.innerEnd
  outerEnd := p.outerEnd
  distinctForces := p.distinctForces
  outerPositive := by
    intro x hx
    rw [← p.inHeight] at hx
    rw [← p.inForce]
    exact (p.incoming.positive _ (Ioo_subset_Ioc_self hx)).le
  returning := Classical.choice (p.vI.returnSwitch p.vE p.ordered p.launch p.finish)
  returnDeriv := by
    intro s hs
    rw [← p.sectionForce, ← p.sectionHeight]
    exact p.vE.force s ⟨p.e.C.turn.1.trans hs.1, hs.2⟩
  returnBound := by
    intro s hs
    rw [p.inVelocity _ hs, ← p.inForce]
    linarith only [p.incoming.bound (p.inTime _ hs), p.incoming.positive _ (p.inTime _ hs)]
  comparison := p.roots.comparison
  shape := p.roots.shape
  cuts := by
    intro hp
    obtain ⟨hord, ⟨a⟩, hstop⟩ := p.early hp
    exact ⟨p.vI.matched p.vE p.launch p.finish hp p.roots.exterior p.lower hord p.ordered a, hstop⟩

/-- Conditional Theorem 15.18 from the moving-visit estimates. -/
theorem VisitComparison.sign {d3 : ℝ} (p : VisitComparison d3) : d3 < 0 := p.flight.sign

end FourCycles.Jacobi
