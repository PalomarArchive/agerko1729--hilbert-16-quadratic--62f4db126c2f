module

public import FourCycles.ResponseComponent

@[expose] public section

/-!
# A second dilation at a bad crossing (Lemma 11.1)

Maximize the ratio of the two positions on the compact set
where Y(w)/w ≥ X(v)/v. This avoids taking inverses and does not
require analyticity at the first zero.
-/
noncomputable section
open Set Filter
open scoped Topology
namespace FourCycles.Response.Order

theorem left_second {a b c : ℝ} {f g : ℝ → ℝ} (hab : a < b)
    (hd : ∀ u ∈ Icc a b, HasDerivAt f (g u) u) (hc : HasDerivAt g c b)
    (hmax : ∀ u ∈ Icc a b, f u ≤ f b) (hg : g b ≤ 0) : g b = 0 ∧ c ≤ 0 := by
  have hn : ¬ ∀ᶠ t in 𝓝[<] b, g t < 0 := by
    intro hh
    obtain ⟨x,hx,h⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hh
    let d := max a x
    have hd' : d < b := max_lt hab hx
    have hs : Icc d b ⊆ Icc a b := Icc_subset_Icc_left (le_max_left _ _)
    have hf : StrictAntiOn f (Icc d b) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (fun u hu => (hd u (hs hu)).continuousAt.continuousWithinAt)
      rw [interior_Icc]
      intro u hu
      rw [(hd u (hs (Ioo_subset_Icc_self hu))).deriv]
      exact h ⟨(le_max_right a x).trans_lt hu.1,hu.2⟩
    exact (hf ⟨le_rfl,hd'.le⟩ ⟨hd'.le,le_rfl⟩ hd').not_ge (hmax _ ⟨le_max_left _ _,hd'.le⟩)
  have he : g b = 0 := hg.eq_or_lt.resolve_right
    (fun h => hn ((hc.continuousAt.eventually (eventually_lt_nhds h)).filter_mono nhdsWithin_le_nhds))
  refine ⟨he,le_of_not_gt fun h => hn ?_⟩
  have ht := eventually_nhdsWithin_sign_eq_of_deriv_pos (hc.deriv.symm ▸ h) he
  filter_upwards [ht.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with u hu hu'
  rwa [sign_neg (sub_neg.mpr hu'),sign_eq_neg_one_iff] at hu

theorem rescale_max {X Y : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hx : ContinuousOn X (Icc a b)) (hy : ContinuousOn Y (Icc a b))
    (hst : Y a ≤ X a) (hend : X b = Y b) (hpos : 0 < Y b)
    (hm : AntitoneOn Y (Icc a b)) (hmin : ∀ v ∈ Icc a b, Y b ≤ X v) :
    ∃ k v, 1 ≤ k ∧ a < v ∧ k*v ≤ b ∧ (k*v < b ∨ k = 1 ∧ v = b) ∧
      Y (k*v) = k*X v ∧ ∀ x ∈ Icc a b, k*x ≤ b → Y (k*x) ≤ k*X x := by
  let S := Icc a b ×ˢ Icc a b
  let gap := fun z : ℝ × ℝ => z.2*X z.1-z.1*Y z.2
  let T := S ∩ gap ⁻¹' Iic 0
  let f := fun z : ℝ × ℝ => z.2/z.1
  have hbc : b ∈ Icc a b := ⟨hab.le,le_rfl⟩
  have hbb : (b,b) ∈ T := ⟨⟨hbc,hbc⟩,by simp [gap,hend]⟩
  have hg : ContinuousOn gap S := by
    exact (continuous_snd.continuousOn.mul (hx.comp continuous_fst.continuousOn (fun _ h => h.1))).sub
      (continuous_fst.continuousOn.mul (hy.comp continuous_snd.continuousOn (fun _ h => h.2)))
  have ht : IsCompact T :=
    hg.lowerSemicontinuousOn.isCompact_inter_preimage_Iic (isCompact_Icc.prod isCompact_Icc) _
  have hf : ContinuousOn f T := continuous_snd.continuousOn.div continuous_fst.continuousOn
    (fun z hz => (ha.trans_le hz.1.1.1).ne')
  obtain ⟨z,hz,hh⟩ := ht.exists_isMaxOn ⟨(b,b),hbb⟩ hf
  let k := f z
  let v := z.1
  have hv : v ∈ Icc a b := hz.1.1
  have hv' := ha.trans_le hv.1
  have he : k*v = z.2 := div_mul_cancel₀ _ hv'.ne'
  have hvk : k*v ∈ Icc a b := he.symm ▸ hz.1.2
  have hk : 1 ≤ k := by
    have h : b/b ≤ k := hh hbb
    rwa [div_self (ha.trans hab).ne'] at h
  have hl : k*X v ≤ Y (k*v) := by
    apply (mul_le_mul_iff_left₀ hv').mp
    have h : z.2*X v-v*Y z.2 ≤ 0 := hz.2
    rw [←he] at h
    linarith only [h]
  have hkx (x : ℝ) (h : x ∈ Icc a b) (h' : k*x ≤ b) : Y (k*x) ≤ k*X x := by
    have hx' := ha.trans_le h.1
    have hk' := le_mul_of_one_le_left hx'.le hk
    by_contra! hn
    have hs : Icc (k*x) b ⊆ Icc a b := Icc_subset_Icc_left (h.1.trans hk')
    let L := fun y => y*X x-x*Y y
    have hc : ContinuousOn L (Icc (k*x) b) :=
      (continuousOn_id.mul continuousOn_const).sub (continuousOn_const.mul (hy.mono hs))
    have hL : L (k*x) < 0 := by unfold L; linarith only [mul_lt_mul_of_pos_left hn hx']
    have hU : 0 ≤ L b := by
      unfold L
      exact sub_nonneg.mpr (mul_le_mul h.2 (hmin _ h) hpos.le (ha.trans hab).le)
    obtain ⟨y,hy,he⟩ := intermediate_value_Icc h' hc ⟨hL.le,hU⟩
    have ht : (x,y) ∈ T := ⟨⟨h,hs hy⟩,he.le⟩
    have hy' : y/x ≤ k := hh ht
    have h₁ := le_antisymm ((div_le_iff₀ hx').mp hy') hy.1
    rw [h₁] at he
    exact hL.ne he
  rcases hk.eq_or_lt with heq | hbig
  · refine ⟨1,b,le_rfl,hab,by simp,.inr ⟨rfl,rfl⟩,by simp [hend],?_⟩
    rwa [←heq] at hkx
  have hpx := hpos.trans_le (hmin _ hv)
  have hY : X v < Y (k*v) := (lt_mul_of_one_lt_left hpx hbig).trans_le hl
  have ha' : a < v := hv.1.lt_of_ne fun h => by
    rw [←h] at hY
    have h₁ := hm (left_mem_Icc.mpr hab.le) hvk hvk.1
    rw [←h] at h₁
    exact hY.not_ge (h₁.trans hst)
  have hb' : k*v < b := hvk.2.lt_of_ne fun h => hY.not_ge (h.symm ▸ hmin _ hv)
  exact ⟨k,v,hk,ha',hb'.le,.inl hb',le_antisymm (hkx _ hv hvk.2) hl,hkx⟩

theorem rescale_deriv {X Y U V I J : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hx : ∀ t ∈ Icc a b, HasDerivAt X (U t) t) (hy : ∀ t ∈ Icc a b, HasDerivAt Y (V t) t)
    (hu : ∀ t ∈ Icc a b, HasDerivAt U (I t) t) (hv : ∀ t ∈ Icc a b, HasDerivAt V (J t) t)
    (hst : Y a ≤ X a) (hend : X b = Y b) (hs : V b ≤ U b) (hpos : 0 < Y b)
    (hm : AntitoneOn Y (Icc a b)) (hmin : ∀ v ∈ Icc a b, Y b ≤ X v) :
    ∃ k t, 1 ≤ k ∧ a < t ∧ k*t ≤ b ∧ Y (k*t) = k*X t ∧ V (k*t) = U t ∧ k*J (k*t) ≤ I t ∧
      ∀ x ∈ Icc a t, Y (k*x) ≤ k*X x := by
  obtain ⟨k,t,hk,ht,hkb,hbnd,he,hge⟩ := rescale_max ha hab
    (fun u h => (hx u h).continuousAt.continuousWithinAt)
    (fun u h => (hy u h).continuousAt.continuousWithinAt) hst hend hpos hm hmin
  have hk' := zero_lt_one.trans_le hk
  have htk := le_mul_of_one_le_left (ha.trans ht).le hk
  have hc : t ∈ Icc a b := ⟨ht.le,htk.trans hkb⟩
  have hc' : k*t ∈ Icc a b := ⟨ht.le.trans htk,hkb⟩
  let f := fun x => Y (k*x)/k-X x
  let g := fun x => V (k*x)-U x
  have h₀ : f t = 0 := by unfold f; rw [he,mul_div_cancel_left₀ _ hk'.ne',sub_self]
  have hm' (x : ℝ) (h : x ∈ Icc a b) (h' : k*x ≤ b) : f x ≤ f t := by
    rw [h₀]
    unfold f
    rw [sub_nonpos,div_le_iff₀ hk',mul_comm (X x) k]
    exact hge _ h h'
  have hkt (x : ℝ) (h : x ∈ Icc a t) := (mul_le_mul_of_nonneg_left h.2 hk'.le).trans hkb
  have hf (x : ℝ) (h : x ∈ Icc a t) : HasDerivAt f (g x) x := by
    have h' : x ∈ Icc a b := ⟨h.1,h.2.trans hc.2⟩
    have h'' : k*x ∈ Icc a b :=
      ⟨h.1.trans (le_mul_of_one_le_left (ha.trans_le h.1).le hk),hkt _ h⟩
    apply ((((hy _ h'').comp x ((hasDerivAt_id x).const_mul k)).div_const k).sub
      (hx x h')).congr_deriv
    unfold g
    field_simp
  have hg : HasDerivAt g (k*J (k*t)-I t) t := by
    apply (((hv _ hc').comp t ((hasDerivAt_id t).const_mul k)).sub (hu _ hc)).congr_deriv
    ring
  have hd : g t ≤ 0 := by
    rcases hbnd with hb | ⟨rfl,rfl⟩
    · have hmax : IsLocalMax f t := by
        have hb' : t < b/k := (lt_div_iff₀ hk').mpr (by linarith only [hb])
        filter_upwards [Ioo_mem_nhds ht (htk.trans_lt hb),eventually_lt_nhds hb'] with x h h'
        exact hm' _ (Ioo_subset_Icc_self h) (by linarith only [(lt_div_iff₀ hk').mp h'])
      exact (hmax.hasDerivAt_eq_zero (hf _ ⟨ht.le,le_rfl⟩)).le
    simpa only [g,one_mul,sub_nonpos] using hs
  obtain ⟨h₁,h₂⟩ := left_second ht hf hg
    (fun x h => hm' _ ⟨h.1,h.2.trans hc.2⟩ (hkt _ h)) hd
  exact ⟨k,t,hk,ht,hkb,he,sub_eq_zero.mp h₁,sub_nonpos.mp h₂,
    fun x h => hge _ ⟨h.1,h.2.trans hc.2⟩ (hkt _ h)⟩

theorem falls_below {U I : ℝ → ℝ} {a b c : ℝ} (hab : a < b)
    (h : ∀ t ∈ Icc a b, HasDerivAt U (I t) t)
    (hd : ∀ t ∈ Icc a b, U t = c → I t < 0) (ha : U a ≤ c) : U b < c := by
  have h' : 0 < (fun t => c-U t) b := by
    refine Excursion.upcross (f := fun t => c-U t) hab (fun t ht => ((h _ ht).const_sub c).differentiableAt) ?_
      (sub_nonneg.mpr ha)
    intro t ht he
    rw [((h _ ht).const_sub c).deriv,neg_pos]
    exact hd _ ht (sub_eq_zero.mp he).symm
  exact sub_pos.mp h'

theorem second_dilation {X Y U V I J : ℝ → ℝ} {a b γ : ℝ} (ha : 0 < a) (hab : a < b)
    (hx : ∀ t ∈ Icc a b, HasDerivAt X (U t) t) (hy : ∀ t ∈ Icc a b, HasDerivAt Y (V t) t)
    (hu : ∀ t ∈ Icc a b, HasDerivAt U (I t) t) (hv : ∀ t ∈ Icc a b, HasDerivAt V (J t) t)
    (hst : Y a ≤ X a) (hend : X b = Y b) (hs : V b ≤ U b) (hpos : 0 < Y b)
    (hm : MonotoneOn V (Icc a b)) (hγ : 0 ≤ γ) (hle : V b ≤ γ)
    (hc : ∀ t ∈ Icc a b, U t ∈ Icc 0 γ → I t < 0) :
    ∃ k t, 1 ≤ k ∧ a < t ∧ k*t ≤ b ∧ Y (k*t) = k*X t ∧ V (k*t) = U t ∧
      U t < 0 ∧ k*J (k*t) ≤ I t ∧ ∀ x ∈ Icc a t, Y (k*x) ≤ k*X x := by
  have hf {x y c : ℝ} (hl : a ≤ x) (hr : y ≤ b) (hxy : x < y) (hh : c ∈ Icc 0 γ)
      (hh' : U x ≤ c) : U y < c := by
    have he := Icc_subset_Icc hl hr
    exact falls_below hxy (fun t ht => hu t (he ht)) (fun t ht h => hc t (he ht) (h.symm ▸ hh)) hh'
  have hd (t : ℝ) (ht : t ∈ Icc a b) := (hy t ht).sub (hx t ht)
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (Y-X) (V-U) hab
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hab.le
  have he' : U z ≤ V z := by
    apply sub_nonneg.mp
    change 0 ≤ (V-U) z
    rw [he]
    exact div_nonneg (by simp only [Pi.sub_apply]; linarith only [hend,hst]) (sub_pos.mpr hab).le
  have hn : V b < 0 := by
    by_contra! hn
    exact hs.not_gt (hf hz.1.le le_rfl hz.2 ⟨hn,hle⟩
      (he'.trans (hm (Ioo_subset_Icc_self hz) hb hz.2.le)))
  have hV (x : ℝ) (h : x ∈ Icc a b) := (hm h hb h.2).trans_lt hn
  have hY : StrictAntiOn Y (Icc a b) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun t ht => (hy t ht).continuousAt.continuousWithinAt)
    intro t ht
    rw [(hy _ (interior_subset ht)).deriv]
    exact hV _ (interior_subset ht)
  have hXa : Y b < X a := (hY (left_mem_Icc.mpr hab.le) hb hab).trans_le hst
  have hmin (x : ℝ) (h : x ∈ Icc a b) : Y b ≤ X x := by
    by_contra! hbad
    have h₁ := h.1.lt_of_ne (fun he => (he ▸ hXa).not_ge hbad.le)
    have h₂ := h.2.lt_of_ne (fun he => hend.not_lt (he ▸ hbad))
    have hsub : Icc a x ⊆ Icc a b := Icc_subset_Icc_right h.2
    obtain ⟨u,ht,ht'⟩ := exists_hasDerivAt_eq_slope X U h₁
      (fun _ h => (hx _ (hsub h)).continuousAt.continuousWithinAt)
      (fun _ h => hx _ (hsub (Ioo_subset_Icc_self h)))
    have hu' : U u ≤ 0 := by
      rw [ht']
      exact (div_neg_of_neg_of_pos (sub_neg.mpr (hbad.trans hXa)) (sub_pos.mpr h₁)).le
    have hdec : StrictAntiOn X (Icc x b) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (fun _ h' => (hx _ ⟨h.1.trans h'.1,h'.2⟩).continuousAt.continuousWithinAt)
      rw [interior_Icc]
      intro t hh
      rw [(hx _ ⟨h.1.trans hh.1.le,hh.2.le⟩).deriv]
      exact hf ht.1.le hh.2.le (ht.2.trans hh.1) ⟨le_rfl,hγ⟩ hu'
    exact hbad.not_ge (hend ▸ (hdec (left_mem_Icc.mpr h₂.le) (right_mem_Icc.mpr h₂.le) h₂).le)
  obtain ⟨k,t,hk,ht,hb',hW,hS,hC,hdom⟩ :=
    rescale_deriv ha hab hx hy hu hv hst hend hs hpos hY.antitoneOn hmin
  have h₀ := ht.le.trans (le_mul_of_one_le_left (ha.trans ht).le hk)
  exact ⟨k,t,hk,ht,hb',hW,hS,hS ▸ hV _ ⟨h₀,hb'⟩,hC,hdom⟩

end FourCycles.Response.Order
