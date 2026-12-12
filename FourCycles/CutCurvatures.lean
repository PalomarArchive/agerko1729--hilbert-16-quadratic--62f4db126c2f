module

public import FourCycles.CutRatio

@[expose] public section

/-!
# Duration comparison from a scaled curvature test

The second derivatives are compared only at equal slopes.
At the unique force switch, slopes below one quarter use
the secant test. Higher slopes give the strict dilation test.
The second flight is allowed to terminate at an equal-speed cut.
-/

namespace FourCycles.Excursion.CutFlight
open Set Filter
open scoped Topology
noncomputable section
variable {W V : ℝ → ℝ} (v : CutFlight W) (w : CutFlight V)

/-- Ordered input speeds cannot both stay above their rivals
throughout the common interval to a rest and a cut. -/
theorem not_ordered (hm : v.n.speed 0 = w.n.speed 0 ∧ v.p.speed 0 = w.p.speed 0)
    (hv : v.n.speed v.h = 0 ∧ v.p.speed v.h = 0) (hw : w.loss w.h = 0) :
    ∃ x ∈ Ioo 0 (min v.h w.h), V x ≤ W x := by
  by_contra! hf
  let b := min v.h w.h
  have hv' : b ≤ v.h := min_le_left _ _
  have hw' : b ≤ w.h := min_le_right _ _
  have h₁ := (w.p.restrict le_rfl hw').compare_after (v.p.restrict le_rfl hv')
    (by norm_num) hm.2.symm hf
  have h₂ := (w.n.restrict le_rfl hw').compare_after (v.n.restrict le_rfl hv') le_rfl hm.1.symm hf
  change ∀ x ∈ Ioo 0 b, w.p.speed x < v.p.speed x at h₁
  change ∀ x ∈ Ioo 0 b, w.n.speed x < v.n.speed x at h₂
  have hl : v.loss v.h = 0 := by simp [loss,hv.1,hv.2]
  rcases le_or_gt w.h v.h with h | h
  · have hb : b = w.h := min_eq_right h
    rw [hb] at h₁ h₂
    have he := rises w.h_pos (w.loss_cont.sub (v.loss_cont.mono (Icc_subset_Icc_right h))) (by
      intro x hx
      change 0 < deriv (w.loss-v.loss) x
      rw [((w.loss_deriv hx).sub (v.loss_deriv ⟨hx.1,hx.2.trans_le h⟩)).deriv]
      linarith only [h₁ x hx,h₂ x hx])
    have hz : v.loss 0 = w.loss 0 := by unfold loss; rw [hm.1,hm.2]
    change w.loss 0-v.loss 0 < w.loss w.h-v.loss w.h at he
    linarith only [he,hw,hz,v.loss_nonneg hl ⟨w.h_pos.le,h⟩]
  have hb : b = v.h := min_eq_left h.le
  rw [hb] at h₁
  have he := nonneg_end v.h_pos (v.p.cont.sub (w.p.cont.mono (Icc_subset_Icc_right h.le)))
    (fun t ht => sub_pos.mpr (h₁ t ht))
  change 0 ≤ v.p.speed v.h-w.p.speed v.h at he
  linarith only [he,hv.2,w.p.pos _ ⟨v.h_pos,h⟩]

/-- Continuity suffices off the zero set of a crossing test. -/
theorem upcrossAt {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hd : ∀ x ∈ Icc a b, ContinuousAt f x)
    (cross : ∀ x ∈ Icc a b, f x = 0 → 0 < deriv f x) (h₀ : 0 ≤ f a) : 0 < f b := by
  have hh : ∀ t ∈ Icc a b, 0 ≤ f t := by
    intro t ht
    by_contra! hn
    let K := {x ∈ Icc a t | 0 ≤ f x}
    have hc : ContinuousOn f (Icc a t) := fun x hx => (hd x (Icc_subset_Icc_right ht.2 hx)).continuousWithinAt
    have hf : IsCompact K := isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_le continuousOn_const hc) (fun _ h => h.1)
    obtain ⟨x,⟨hx,hpos⟩,hmax⟩ := hf.exists_isMaxOn ⟨a,left_mem_Icc.mpr ht.1,h₀⟩ continuousOn_id
    have hxt := hx.2.lt_of_ne (fun he => hn.not_ge (he ▸ hpos))
    have hu := Icc_subset_Icc_right ht.2 hx
    have hp : ∀ᶠ y in 𝓝[>] x, 0 < f y := by
      rcases hpos.eq_or_lt with he | he
      · have hg := eventually_nhdsWithin_sign_eq_of_deriv_pos (cross _ hu he.symm) he.symm
        filter_upwards [hg.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y hy hxy
        rw [sign_pos (sub_pos.mpr hxy),sign_eq_one_iff] at hy
        exact hy
      exact ((hd _ hu).eventually_const_lt he).filter_mono nhdsWithin_le_nhds
    obtain ⟨y,hy,hf⟩ := (hp.and (Ioo_mem_nhdsGT hxt)).exists
    exact hf.1.not_ge (hmax ⟨⟨hx.1.trans hf.1.le,hf.2.le⟩,hy.le⟩)
  have hb := right_mem_Icc.mpr hab.le
  rcases (hh b hb).eq_or_lt with he | he
  · have hi := eventually_nhdsWithin_sign_eq_of_deriv_pos (cross b hb he.symm) he.symm
    have hl : ∀ᶠ x : ℝ in 𝓝[<] b, x ∈ Ioo a b := Ioo_mem_nhdsLT hab
    obtain ⟨x,hx,hx'⟩ := (hl.and (hi.filter_mono nhdsWithin_le_nhds)).exists
    rw [sign_neg (sub_neg.mpr hx.2), sign_eq_neg_one_iff] at hx'
    exact ((hh x ⟨hx.1.le,hx.2.le⟩).not_gt hx').elim
  · exact he

structure Curvatures : Prop where
  wcont : ContinuousAt W 0
  vcont : ContinuousAt V 0
  start : V 0 ≤ W 0
  pos : ∀ x ∈ Ioo 0 v.h, 0 < W x
  wd : ∀ x ∈ Ioo 0 v.h, DifferentiableAt ℝ W x
  vd : ∀ x ∈ Ioo 0 w.h, DifferentiableAt ℝ V x
  wdd : ∀ x ∈ Ioo 0 v.h, DifferentiableAt ℝ (deriv W) x
  vcc : ∀ x ∈ Ioo 0 w.h, ContinuousAt (deriv V) x
  wdown : ∀ x ∈ Ioo 0 v.h, 1/4 ≤ deriv W x → deriv (deriv W) x < 0
  vup : ∀ x ∈ Ioo 0 w.h, 1/4 ≤ deriv V x → 0 < deriv (deriv V) x
  cross : ∀ x ∈ Ioo 0 (min v.h w.h), deriv W x = deriv V x →
    DifferentiableAt ℝ (deriv V) x ∧ deriv (deriv W) x < deriv (deriv V) x

namespace Curvatures
variable {v w} (c : Curvatures v w)
include c

theorem contact {x : ℝ} (hx : x ∈ Ioo 0 (min v.h w.h)) (he : W x = V x) :
    deriv W x < deriv V x := by
  let H := min v.h w.h
  have hv (t : ℝ) (ht : t ∈ Ioo 0 H) : t ∈ Ioo 0 v.h := ⟨ht.1,ht.2.trans_le (min_le_left _ _)⟩
  have hw (t : ℝ) (ht : t ∈ Ioo 0 H) : t ∈ Ioo 0 w.h := ⟨ht.1,ht.2.trans_le (min_le_right _ _)⟩
  have hd (t : ℝ) (ht : t ∈ Ioo 0 H) : HasDerivAt (V-W) (deriv V t-deriv W t) t :=
    (c.vd _ (hw t ht)).hasDerivAt.sub (c.wd _ (hv t ht)).hasDerivAt
  have hf : ContinuousOn (V-W) (Icc 0 x) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | h
    · exact (c.vcont.sub c.wcont).continuousWithinAt
    exact (hd _ ⟨h,ht.2.trans_lt hx.2⟩).continuousAt.continuousWithinAt
  obtain ⟨t,ht,hs⟩ := exists_hasDerivAt_eq_slope (V-W) (deriv V-deriv W) hx.1 hf
    (fun u hu => hd u ⟨hu.1,hu.2.trans hx.2⟩)
  have h₀ : 0 ≤ (deriv V-deriv W) t := by
    rw [hs,Pi.sub_apply,Pi.sub_apply,he]
    exact div_nonneg (by linarith only [c.start]) (by linarith only [hx.1])
  have hu (u : ℝ) (hu : u ∈ Icc t x) : u ∈ Ioo 0 H := ⟨ht.1.trans_le hu.1,hu.2.trans_lt hx.2⟩
  exact sub_pos.mp (upcrossAt (f := deriv V-deriv W) ht.2
    (fun u h => (c.vcc _ (hw u (hu u h))).sub (c.wdd _ (hv u (hu u h))).continuousAt)
    (fun u h he => by
      obtain ⟨h₁,h₂⟩ := c.cross u (hu u h) (sub_eq_zero.mp he).symm
      rw [deriv_sub h₁ (c.wdd _ (hv u (hu u h))),sub_pos]
      exact h₂) h₀)

theorem exterior {x y b : ℝ} (hx : 0 < x) (hy : y < v.h) (h : x < y)
    (hb : 1/4 ≤ b) (hs : deriv W x ≤ b) : deriv W y < b := by
  have hu (t : ℝ) (ht : t ∈ Icc x y) : t ∈ Ioo 0 v.h := ⟨hx.trans_le ht.1,ht.2.trans_lt hy⟩
  let f := fun u => b-deriv W u
  have hd (t : ℝ) (ht : t ∈ Icc x y) : HasDerivAt f (-deriv (deriv W) t) t :=
    (c.wdd _ (hu t ht)).hasDerivAt.const_sub b
  exact sub_pos.mp (upcross (f := f) h (fun t ht => (hd t ht).differentiableAt) (by
    intro t ht he
    rw [(hd t ht).deriv]
    exact neg_pos.mpr (c.wdown t (hu t ht) (hb.trans_eq (sub_eq_zero.mp he)))) (sub_nonneg.mpr hs))

theorem interior {x y b : ℝ} (hx : 0 < x) (hy : y < w.h) (h : x < y)
    (hb : 1/4 ≤ b) (hs : b ≤ deriv V x) : b < deriv V y := by
  have hu (t : ℝ) (ht : t ∈ Icc x y) : t ∈ Ioo 0 w.h := ⟨hx.trans_le ht.1,ht.2.trans_lt hy⟩
  let f := fun u => deriv V u-b
  exact sub_pos.mp (upcrossAt (f := f) h (fun t ht => (c.vcc _ (hu t ht)).sub continuousAt_const) (by
    intro t ht he
    have hh := c.vup t (hu t ht) (hb.trans_eq (sub_eq_zero.mp he).symm)
    have hd := differentiableAt_of_deriv_ne_zero hh.ne'
    rw [(hd.hasDerivAt.sub_const b).deriv]
    exact hh) (sub_nonneg.mpr hs))

theorem duration (hm : v.n.speed 0 = w.n.speed 0 ∧ v.p.speed 0 = w.p.speed 0)
    (hv : v.n.speed v.h = 0 ∧ v.p.speed v.h = 0) (hw : w.loss w.h = 0) :
    w.duration < v.duration := by
  refine v.longer_of_switch w hm hv hw (v.not_ordered w hm hv hw) c.wd c.vd (fun _ h => c.contact h) ?_
  intro x hx he hhi hp hn ha
  have hs := c.contact hx he
  have hh := hx.2.trans_le (min_le_right _ _)
  rcases le_or_gt (deriv W x) (1/4) with hl | hl
  · refine v.secant w ⟨hx.1,hh⟩ hhi hp hn (by rw [hv.1,hv.2,zero_add]) ha ?_
    intro a b ha hab hb
    have hu : Icc a b ⊆ Ioo 0 v.h := fun _ h => ⟨(hx.1.trans ha).trans_le h.1,h.2.trans_lt hb⟩
    obtain ⟨u,h,hder⟩ := exists_hasDerivAt_eq_slope W (deriv W) hab
      (fun t ht => (c.wd t (hu ht)).continuousAt.continuousWithinAt)
      (fun t ht => (c.wd t (hu (Ioo_subset_Icc_self ht))).hasDerivAt)
    have hlt := c.exterior hx.1 (h.2.trans hb) (ha.trans h.1) le_rfl hl
    rw [hder,div_lt_iff₀ (sub_pos.mpr hab)] at hlt
    linarith only [hlt]
  let k := (v.h-x)/(w.h-x)
  have hk : 1 < k := (lt_div_iff₀ (sub_pos.mpr hh)).mpr (by linarith)
  have hkp : 0 < k := zero_lt_one.trans hk
  have hend : stretch x k w.h = v.h := by
    unfold stretch k
    rw [div_mul_cancel₀ _ (sub_pos.mpr hh).ne']
    ring
  have hf (y : ℝ) (hy : y ∈ Ioo x w.h) : W (stretch x k y)/k < V y := by
    let f := fun t => V t-W (stretch x k t)/k
    have hm := stretch_mono (c := x) hkp
    have hu (t : ℝ) (ht : t ∈ Icc x y) : stretch x k t ∈ Ioo 0 v.h :=
      ⟨hx.1.trans_le (by simpa only [stretch_self] using hm.monotone ht.1),
        (hm (ht.2.trans_lt hy.2)).trans_eq hend⟩
    have hd (t : ℝ) (ht : t ∈ Icc x y) :
        HasDerivAt f (deriv V t - deriv W (stretch x k t)) t := by
      have h := (c.vd t ⟨hx.1.trans_le ht.1,ht.2.trans_lt hy.2⟩).hasDerivAt.sub
        (((c.wd _ (hu t ht)).hasDerivAt.comp t (stretch_deriv x k t)).div_const k)
      rwa [mul_div_cancel_right₀ _ hkp.ne'] at h
    have hg := rises hy.1 (fun t ht => (hd t ht).continuousAt.continuousWithinAt) (by
      intro t ht
      have he := Ioo_subset_Icc_self ht
      rw [(hd t he).deriv,sub_pos]
      exact (c.exterior hx.1 (hu t he).2 (by simpa only [stretch_self] using hm ht.1) hl.le le_rfl).trans
        (c.interior hx.1 (ht.2.trans hy.2) ht.1 hl.le hs.le))
    have h₀ : 0 ≤ f x := by
      unfold f
      rw [stretch_self,← he,sub_nonneg]
      exact div_le_self (c.pos x ⟨hx.1,hh.trans hhi⟩).le hk.le
    exact sub_pos.mp (h₀.trans_lt hg)
  have h₁ := (v.p.restrict hx.1.le le_rfl).dilated_longer (w.p.restrict hx.1.le le_rfl)
    hh hkp hend le_rfl hv.2 hf
  have h₂ := (v.n.restrict hx.1.le le_rfl).dilated_longer (w.n.restrict hx.1.le le_rfl)
    hh hkp hend (by norm_num) hv.1 hf
  dsimp only [Leg.restrict] at h₁ h₂
  unfold CutFlight.duration
  linarith only [hp,hn,h₁,h₂]

end Curvatures
end
end FourCycles.Excursion.CutFlight


