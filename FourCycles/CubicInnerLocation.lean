module

public import FourCycles.CubicOuterLocation

@[expose] public section

/-!
# Affine bound for the interior

At matched terminal asymmetry and first response, the increasing
exterior provides a strict reference after any recovery of the
interior input. Only the part of the affine model up to the
testing time is needed.
-/

noncomputable section
namespace FourCycles.Cubic.Ordinary

open Set Filter Response.Order ModelFlight
open scoped Topology

variable {r t s z γ K d μ : ℝ} {p q : Profile r}

theorem backward {f : ℝ → ℝ} (ht : t < r) (hc : ContinuousOn f (Icc t r))
    (hf : f t < f r) (hd : ∀ x ∈ Ico t r, f x ≤ f t → deriv f x < 0) : False := by
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ht.le) hc
  have hu : f x ≤ f t := hm ⟨le_rfl,ht.le⟩
  have hv := hx.2.lt_of_ne (fun he => hf.not_ge (he ▸ hu))
  have h := hd x ⟨hx.1,hv⟩ hu
  have hn : deriv (fun y => f y-f x) x < 0 := by
    rwa [((differentiableAt_of_deriv_ne_zero h.ne).hasDerivAt.sub_const (f x)).deriv]
  have he := eventually_nhdsWithin_sign_eq_of_deriv_neg hn (sub_self (f x))
  obtain ⟨y,hy,hneg⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT hv)
    (he.filter_mono nhdsWithin_le_nhds)).exists
  rw [sign_neg (sub_neg.mpr hy.1),sign_eq_neg_one_iff] at hneg
  exact (sub_neg.mp hneg).not_ge (hm ⟨hx.1.trans hy.1.le,hy.2.le⟩)

theorem positive_before (p : Varying r) (h : 0 < p.T r) (ht : t ∈ Ioc 0 r) : 0 < p.T t := by
  rcases ht.2.eq_or_lt with rfl|hr
  · exact h
  by_contra! hn
  apply backward hr (p.Tcont.mono (fun _ hx => ⟨ht.1.trans_le hx.1,hx.2⟩)) (hn.trans_lt h)
  intro x hx hg
  have hu : x ∈ Ioo 0 r := ⟨ht.1.trans_le hx.1,hx.2⟩
  obtain ⟨hz,hz'⟩ := p.zmem x (Ioo_subset_Ioc_self hu)
  have he : 0 < Response.B x (p.z x) := by
    have hh := sub_pos.mpr hz'
    unfold Response.B
    positivity
  rw [(p.Td x hu).deriv]
  exact sub_neg.mpr ((div_nonpos_of_nonpos_of_nonneg (hg.trans hn) (by positivity)).trans_lt he)

theorem Exterior.positive (e : Exterior p.toWave γ) (ht : t ∈ Ioc 0 r) : 0 < p.T t := by
  have hz := (Strip.endpoints ht.1).1
  exact lt_trans (by unfold TStar; positivity) (e.above ht).2

theorem Exterior.earlier_velocity (e : Exterior p.toWave γ) (ht : t ∈ Ioo 0 r)
    (hz : 0 < z) (hu : z ≤ p.z t) :
    velocity t (p.T t) (p.z t) ≤ velocity t (p.T t) z := by
  have hs := e.above (Ioo_subset_Ioc_self ht)
  have hp := p.zmem t (Ioo_subset_Ioc_self ht)
  have h := coefficient_pos hz hu hp.2 (hu.trans hs.1.le) hs.2.le
  have he : velocity t (p.T t) z-velocity t (p.T t) (p.z t) =
      (p.z t-z)*(dd (Response.B t) z (p.z t)+p.T t/(2*z*p.z t)) := by
    have hh := dd_mul (Response.B t) z (p.z t)
    unfold velocity
    field_simp [hp.1.ne']
    linear_combination -2*z*p.z t*hh
  exact sub_nonneg.mp (he.symm ▸ mul_nonneg (sub_nonneg.mpr hu) h.le)

theorem Exterior.earlier_first (e : Exterior p.toWave γ) (u : Interior q.toWave γ K d)
    (hz : q.z r ≤ p.z r) (he : q.T r ≤ p.T r) (ht : t ∈ Ioo 0 r) : q.T t ≤ p.T t := by
  by_cases hu : ∃ s ∈ Ico t r, p.z s < q.z s
  · obtain ⟨s,hs,hu⟩ := hu
    apply ((Profile.below e.low |>.barrier p.toVarying).compare p.toVarying q.toVarying
      (Ioo_subset_Ioc_self ht) ?_).1
    exact fun _ hx => ((e.lines u).order.earlier hx.1 (hx.2.trans_le hs.1) hs.2 le_rfl hz hu).le
  push Not at hu
  by_contra! hn
  have hc : ContinuousOn (p.T-q.T) (Icc t r) :=
    (p.Tcont.sub q.Tcont).mono (fun _ hx => ⟨ht.1.trans_le hx.1,hx.2⟩)
  apply backward ht.2 hc ((sub_neg.mpr hn).trans_le (sub_nonneg.mpr he))
  intro x hx hg
  have hx' : x ∈ Ioo 0 r := ⟨ht.1.trans_le hx.1,hx.2⟩
  have hh : p.T x < q.T x := sub_neg.mp (hg.trans_lt (sub_neg.mpr hn))
  have hv := (q.zmem x (Ioo_subset_Ioc_self hx')).1
  rw [(p.toVarying.gap_deriv q.toVarying hx').deriv]
  apply sub_neg.mpr
  exact lt_of_le_of_lt (e.earlier_velocity hx' hv (hu x hx))
    (sub_lt_sub_right ((div_lt_div_iff_of_pos_right (mul_pos two_pos hv)).mpr hh) _)

/-- After loss and recovery of a constant input, the interior
cannot drop below both that constant and the section floor. -/
theorem Interior.recovery (u : Interior q.toWave γ K d) {x y : ℝ}
    (hx : 0 < x) (hxy : x < y) (hy : y < r) (ha : q.input x < μ) (hb : μ < q.input y) :
    ∀ s ∈ Ico y r, min γ μ ≤ q.input s := by
  have hx' : x ∈ Ioo 0 r := ⟨hx,hxy.trans hy⟩
  have hy' : y ∈ Ioo 0 r := ⟨hx.trans hxy,hy⟩
  have hux := q.toWave.Umem hx'
  have huy := q.toWave.Umem hy'
  have hu := q.toWave.falling (Ioo_subset_Icc_self hx') (Ioo_subset_Icc_self hy') hxy
  rw [q.value _ hx'] at ha
  rw [q.value _ hy'] at hb
  have hd : q.U y < d := by
    by_contra! hn
    exact (ha.trans hb).not_ge (u.rising ⟨hn,huy.2.le⟩ ⟨hn.trans hu.le,hux.2.le⟩ hu).le
  intro s hs
  have hs' : s ∈ Ioo 0 r := ⟨hy'.1.trans_le hs.1,hs.2⟩
  rcases le_total (q.U s) K with hk | hk
  · exact (min_le_left γ μ).trans (u.input hs' hk)
  have he := q.toWave.falling.antitoneOn (Ioo_subset_Icc_self hy') (Ioo_subset_Icc_self hs') hs.1
  rw [q.value _ hs']
  exact (min_le_right γ μ).trans (hb.le.trans
    (u.falling.antitoneOn ⟨hk,he.trans (le_min hd.le huy.2.le)⟩
      ⟨hk.trans he,le_min hd.le huy.2.le⟩ he))

theorem regained {a b : ℝ} (v w : Curve t) (ha : 0 < a) (hab : a < b) (hb : b < t)
    (h₁ : w.z a ≤ v.z a) (h₂ : v.z b < w.z b) :
    ∃ s ∈ Ioc a b, v.z s < w.z s ∧ v.a s ≤ w.a s := by
  let f := w.x-v.x
  have hc : ContinuousOn f (Icc a b) :=
    (w.xcont.sub v.xcont).mono (fun _ hx => ⟨ha.trans_le hx.1,hx.2.trans hb.le⟩)
  obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hc
  have hlow : f a ≤ 0 := sub_nonpos.mpr ((w.x_le v ⟨ha,(hab.trans hb).le⟩).mpr h₁)
  have hhigh : 0 < f b :=
    sub_pos.mpr (lt_of_not_ge (fun h => h₂.not_ge ((w.x_le v ⟨ha.trans hab,hb.le⟩).mp h)))
  have hs₀ := hhigh.trans_le (hm (right_mem_Icc.mpr hab.le))
  have has := hs.1.lt_of_ne (fun h => hs₀.not_ge (h ▸ hlow))
  have ht : s ∈ Ioo 0 t := ⟨ha.trans has,hs.2.trans_lt hb⟩
  have hi := Ioo_subset_Ioc_self ht
  have hlt : v.z s < w.z s :=
    lt_of_not_ge (fun h => (sub_pos.mp hs₀).not_ge ((w.x_le v hi).mpr h))
  refine ⟨s,⟨has,hs.2⟩,hlt,?_⟩
  by_contra! hn
  have hd : deriv (fun x => f x-f s) s < 0 := by
    rw [(((w.xd ht).sub (v.xd ht)).sub_const (f s)).deriv]
    linarith only [Hanti (v.zmem s hi) (w.zmem s hi) hlt,hn]
  have he := eventually_nhdsWithin_sign_eq_of_deriv_neg hd (sub_self (f s))
  obtain ⟨x,hx,he⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT has)
    (he.filter_mono nhdsWithin_le_nhds)).exists
  rw [sign_pos (sub_pos.mpr hx.2),sign_eq_one_iff] at he
  exact (sub_pos.mp he).not_ge (hm ⟨hx.1.le,hx.2.le.trans hs.2⟩)

theorem strict_sample {a b : ℝ} (v w : Curve t) (ha : 0 ≤ a) (hb : b ∈ Ioo a t)
    (h₀ : 0 < a → w.Below v a) (h₁ : v.z b < w.z b) :
    ∃ x ∈ Ioc a b, v.input x < w.input x := by
  by_contra! hn
  exact h₁.not_ge (w.forward v ha hb h₀ hn).1

theorem Interior.affine_test (u : Interior q.toWave γ K d) (e : Exterior p.toWave γ)
    (hz : q.z r ≤ p.z r) (he : q.T r ≤ p.T r) (ht : t ∈ Ioo 0 r) (v : Varying t)
    (hc : ∀ s ∈ Ioo 0 t, v.input s = μ) (hT : v.T t = q.T t) :
    q.z t ≤ v.z t := by
  let hb := Ioo_subset_Ioc_self ht
  let w := (q.take hb).toVarying
  let a := (p.take hb).toVarying
  have hg : p.z t < v.z t := lt_of_not_ge (fun h =>
    (e.affine hb v hc h).not_ge (hT.le.trans (e.earlier_first u hz he ht)))
  by_contra! hn
  have hw : ∀ᶠ x in 𝓝[<] t, v.z x < w.z x := by
    have hs : 𝓝[<] t ≤ 𝓝[Ioc 0 t] t := le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT ht.1) Ioo_subset_Ioc_self))
    exact ((v.zcont t ⟨ht.1,le_rfl⟩).mono_left hs).eventually_lt
      ((w.zcont t ⟨ht.1,le_rfl⟩).mono_left hs) hn
  have hfall : ∃ x ∈ Ioo 0 t, w.z x < v.z x := by
    by_contra! hh
    obtain ⟨x,hx,hxy⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT ht.1) hw).exists
    exact hT.not_gt (((constant_barrier v hc).compare v w ⟨ht.1,le_rfl⟩ hh).2 ⟨x,hx,hxy⟩)
  obtain ⟨x,hx,hx'⟩ := hfall
  obtain ⟨y,hy,hy',hy''⟩ := v.toCurve.earlier w.toCurve hx hx'
  have hyt := hy.2.trans_lt hx.2
  obtain ⟨b,hb',hgt⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT hyt) hw).exists
  obtain ⟨c,hc',hc₁,hc₂⟩ := regained v.toCurve w.toCurve hy.1 hb'.1 hb'.2 hy'.le hgt
  have hct : c ∈ Ioo 0 t := ⟨hy.1.trans hc'.1,hc'.2.trans_lt hb'.2⟩
  obtain ⟨j,hj,hj'⟩ := strict_sample w.toCurve v.toCurve le_rfl ⟨hy.1,hyt⟩ (by simp) hy'
  obtain ⟨k,hk,hk'⟩ := strict_sample v.toCurve w.toCurve hy.1.le ⟨hc'.1,hct.2⟩
    (fun _ => ⟨hy'.le,hy''.le⟩) hc₁
  rw [hc _ ⟨hj.1,hj.2.trans_lt hyt⟩] at hj'
  rw [hc _ ⟨hy.1.trans hk.1,hk.2.trans_lt hct.2⟩] at hk'
  have hlast := u.recovery hj.1 (hj.2.trans_lt hk.1) ((hk.2.trans_lt hct.2).trans ht.2) hj' hk'
  rcases le_total γ μ with hμ | hμ
  · have hlow := a.toCurve.forward v.toCurve le_rfl hct (by simp) (by
      intro l hl
      rw [hc _ ⟨hl.1,hl.2.trans_lt hct.2⟩]
      exact (e.input ⟨hl.1,(hl.2.trans_lt hct.2).trans ht.2⟩).le.trans hμ)
    have hh : p.toCurve.Below q.toCurve c := ⟨hlow.1.trans hc₁.le,hlow.2.trans hc₂⟩
    rw [min_eq_left hμ] at hlast
    apply hz.not_gt (p.toCurve.strict_forward q.toCurve hct.1.le ⟨hct.2.trans ht.2,le_rfl⟩
      (fun _ => hh) ?_)
    exact fun l hl => (e.input ⟨hct.1.trans hl.1,hl.2⟩).trans_le (hlast l ⟨hk.2.trans hl.1.le,hl.2⟩)
  rw [min_eq_right hμ] at hlast
  have ha : ∃ j ∈ Ioo 0 t, a.z j < v.z j := by
    by_contra! h
    exact hg.not_ge (v.toCurve.terminal_le a.toCurve le_rfl ⟨ht.1,le_rfl⟩ h)
  obtain ⟨j,hj,hj'⟩ := ha
  obtain ⟨i,hi,hi'⟩ := strict_sample a.toCurve v.toCurve le_rfl hj (by simp) hj'
  rw [hc _ ⟨hi.1,hi.2.trans_lt hj.2⟩] at hi'
  obtain ⟨l,hl,hlt⟩ := exists_between (max_lt hct.2 hj.2)
  have hcl := (le_max_left _ _).trans_lt hl
  have hjl := (le_max_right _ _).trans_lt hl
  have hlr := hlt.trans ht.2
  have he' := v.toCurve.after_switch a.toCurve (e.switch hb v.toCurve hc) hj hj' l ⟨hjl.le,hlt.le⟩
  have hu := v.toCurve.forward w.toCurve hct.1.le ⟨hcl,hlt⟩ (fun _ => ⟨hc₁.le,hc₂⟩) (by
    intro s hs
    rw [hc _ ⟨hct.1.trans hs.1,hs.2.trans_lt hlt⟩]
    exact hlast s ⟨hk.2.trans hs.1.le,hs.2.trans_lt hlr⟩)
  have hh : p.toCurve.Below q.toCurve l := ⟨he'.1.le.trans hu.1,(he'.2 hlt).trans hu.2⟩
  apply hz.not_gt (p.toCurve.strict_forward q.toCurve (hct.1.trans hcl).le ⟨hlr,le_rfl⟩
    (fun _ => hh) ?_)
  intro s hs
  have hi'' : i ∈ Ioo 0 r := ⟨hi.1,(hi.2.trans_lt hjl).trans hlr⟩
  have hs' : s ∈ Ioo 0 r := ⟨(hct.1.trans hcl).trans hs.1,hs.2⟩
  exact ((e.decreasing hi'' hs' ((hi.2.trans_lt hjl).trans hs.1)).trans hi').trans_le
    (hlast _ ⟨hk.2.trans (hcl.trans hs.1).le,hs.2⟩)

/-- The one parameter affine family covers every positive first
response. The unique neutral value uses the explicit degree-zero
defect profile. -/
theorem affine_exists (ht : 0 < t) {T : ℝ} (hT : 0 < T) :
    ∃ (v : Varying t) (μ : ℝ), (∀ s ∈ Ioo 0 t, v.input s = μ) ∧
      v.z t = Strip.affineInverse (t,T) ∧ v.T t = T := by
  by_cases he : T = TStar t
  · subst T
    exact ⟨Neutral.varying t,2/9,fun _ _ => rfl,(Strip.affineInverse_star t).symm,rfl⟩
  have h : Affine.Hit t (Strip.affineInverse (t,T)) T := by
    rcases lt_or_gt_of_ne he with hl|hu
    · obtain ⟨hs,heq⟩ := Strip.low_spec ht ⟨hT,hl⟩
      have hh := (Strip.reflected_hits ht hs).1
      rwa [heq] at hh
    rw [Strip.high_spec hu.le]
    obtain ⟨hs,heq⟩ := Strip.inv_spec .affine ht hu
    change Strip.Ta t (Strip.za t T) = T at heq
    have hh := (Strip.ordinary_hits ht hs).1
    change Affine.Hit t (Strip.za t T) (Strip.Ta t (Strip.za t T)) at hh
    rwa [heq] at hh
  obtain ⟨m,hm⟩ := Model.affine h
  obtain ⟨μ,hc⟩ := Model.constant_input hm
  exact ⟨m.varying,μ,hc,m.readings.1,m.readings.2.1⟩

theorem Interior.before_affine (u : Interior q.toWave γ K d) (e : Exterior p.toWave γ)
    (hz : q.z r ≤ p.z r) (he : q.T r ≤ p.T r) (ht : t ∈ Ioo 0 r) (hT : 0 < q.T t) :
    q.z t ≤ Strip.affineInverse (t,q.T t) := by
  obtain ⟨v,μ,hc,hv,hT⟩ := affine_exists ht.1 hT
  exact (u.affine_test e hz he ht v hc hT).trans_eq hv

end FourCycles.Cubic.Ordinary
