module

public import FourCycles.ParabolicModels

@[expose] public section

/-!
# Differential injectivity of the parabolic model

Slope variations of the sampled force propagate through the two
cooperative columns. The one-switch rule implies a monotone ratio
of the two speed derivatives, even on the boundary of the permitted
parameter quadrant. The duration response then separates the columns.
-/

namespace FourCycles.Quarter

open Set Filter
open scoped Topology ContDiff

noncomputable section

namespace Parabolic
open Response.Order

@[simp] theorem move_fst (u d : Data) (s : ℝ) (hd : d.1 = 0) : (move u d s).1 = u.1 := by
  simp [move,hd]

theorem M_column {x y : ℝ → ℝ} {b : ℝ}
    (hx : HasDerivAt x b 0) (hy : HasDerivAt y 0 0) (h : x 0 ∈ Ioo 0 1) :
    HasDerivAt (fun t => M (x t) (y t)) (Mz (x 0) (y 0) * b) 0 := by
  have hd := (hy.neg.sub ((jd h.1).comp _ hx))
  have hF := ((hx.pow 2).const_sub 1).mul (((hx.const_mul 2).mul hd).const_sub (1/2))
  have hm := (((((hx.pow 2).const_mul 3).const_add 1).mul (hd.pow 2)).sub
    (hx.mul hd)).sub (((ud h.1).comp _ hx).mul hF)
  convert! hm using 1
  dsimp [Mz,V]
  have hn := h.1.ne'
  field_simp
  ring

namespace Family

variable (f : Family) {u : Data} {k : Plane} {t : ℝ}

theorem X_column (hu : u ∈ f.region) (d : Data) :
    vary f.X d u = Xz (f.z u) * vary f.z d u := by
  have hd := push d ((f.z_smooth u hu).differentiableAt (by norm_num))
  exact (push d ((f.X_smooth hu).differentiableAt (by norm_num))).unique
    ((Xd (f.zrange hu)).comp_of_eq 0 hd (by simp))

theorem X_rate (hu : u ∈ f.region) (d : Data) :
    HasDerivAt (fun t => vary f.X d (t,u.2))
      (Hz (f.z u)*vary f.z d u + vary f.A d u) u.1 := by
  have hz := push d ((f.z_smooth u hu).differentiableAt (by norm_num))
  have ha := push d ((f.A_smooth u hu).differentiableAt (by norm_num))
  have hx := ((Hd (f.zrange hu).1).comp_of_eq 0 hz (by simp)).add ha
  have he := hx.congr_of_eventuallyEq (f₁ := vary f.X e₀ ∘ move u d)
    (((move_lim u d).eventually (f.open_region.mem_nhds hu)).mono fun _ h => (f.rates h).1)
  rw [←he.deriv]
  exact temporal d (f.X_smooth hu)

theorem A_rate (hu : u ∈ f.region) (d : Data) (hv : vary f.A d u = 0) :
    HasDerivAt (fun t => vary f.A d (t,u.2))
      (Mz (f.z u) (f.A u)*vary f.z d u + vary f.input d u / 4) u.1 := by
  have hz := push d ((f.z_smooth u hu).differentiableAt (by norm_num))
  have ha := push d ((f.A_smooth u hu).differentiableAt (by norm_num))
  rw [hv] at ha
  have hm := M_column hz ha (by simpa using f.zrange hu)
  have hi := push d (f.input_smooth u hu)
  have he := (hm.add (hi.div_const 4)).congr_of_eventuallyEq (f₁ := vary f.A e₀ ∘ move u d)
    (((move_lim u d).eventually (f.open_region.mem_nhds hu)).mono fun _ h => (f.rates h).2.1)
  simp only [Function.comp_apply,move_start] at he
  rw [←he.deriv]
  exact temporal d (f.A_smooth _ hu)

def weight (u : Data) := f.T u / (2*f.z u^2) + deriv (Response.B u.1) (f.z u)

theorem weight_pos (hu : u ∈ f.domain) : 0 < f.weight u := by
  let r := (1+f.z u)/(1-f.z u)
  let a := Real.exp (u.1/2)/r
  have ht := f.pos u hu.1
  have hb := f.quarter hu
  have hz := f.zrange hu.1
  have hn := sub_pos.mpr hz.2
  have hr : 1 < r := (lt_div_iff₀ hn).mpr (by linarith only [hz.1])
  have ha : 1 < a := (one_lt_div (by linarith : 0 < r)).mpr (hb.1.trans_lt (rStar_lt ht))
  have he : Real.exp (u.1/2) = a*r := (div_mul_cancel₀ _ (by linarith : r ≠ 0)).symm
  have h := (algebraic_bounds hr ha ((TStar_lower ht hr hb.1 he).le.trans hb.2)).1
  have hh := (transport_coefficients hr ha he).1
  have hez : Quarter.z r = f.z u := by
    rw [Quarter.z,div_eq_iff (by linarith : r+1 ≠ 0)]
    dsimp [r]
    field_simp
    ring
  rw [hez] at hh
  rw [←hh] at h
  have hn' := hz.1.ne'
  have he' : f.weight u * (f.z u)^2 = f.T u / 2 + f.z u^2 * deriv (Response.B u.1) (f.z u) := by
    unfold weight
    field_simp
  exact pos_of_mul_pos_left (he'.symm ▸ h) (sq_nonneg _)

theorem T_rate (hu : u ∈ f.region) (d : Data) (hd : d.1 = 0) :
    HasDerivAt (fun t => vary f.T d (t,u.2))
      (vary f.T d u / (2*f.z u) - f.weight u * vary f.z d u) u.1 := by
  have hz := push d ((f.z_smooth u hu).differentiableAt (by norm_num))
  have hT := push d ((f.T_smooth u hu).differentiableAt (by norm_num))
  have hp := f.zrange hu
  have hb := (B_deriv u.1 hp.1 hp.2).differentiableAt.hasDerivAt.comp_of_eq 0 hz (by simp)
  have hh := (hT.div (hz.const_mul 2) (by simp [hp.1.ne'])).sub hb
  have he := hh.congr_of_eventuallyEq (f₁ := vary f.T e₀ ∘ move u d)
    (((move_lim u d).eventually (f.open_region.mem_nhds hu)).mono fun s h => by
      have hx := (f.rates h).2.2
      rw [move_fst _ _ _ hd] at hx
      exact hx)
  have hh := temporal d (f.T_smooth _ hu)
  rw [he.deriv] at hh
  simp only [Function.comp_apply,move_start] at hh
  convert! hh using 1
  have hn := hp.1.ne'
  unfold weight
  field_simp
  ring

def increasing := ∀ u ∈ f.domain, 0 < vary f.input e₁ u

theorem zlimits (k : Plane) :
    Tendsto (fun t => vary f.z e₁ (t,k) / t^3) (𝓝[>] 0) (𝓝 (1/180)) ∧
    Tendsto (fun t => vary f.z e₂ (t,k) / t^5) (𝓝[>] 0) (𝓝 (-1/3360)) :=
  (f.zexp k).some.limits

theorem Tlimits (k : Plane) :
    Tendsto (fun t => vary f.T e₁ (t,k) / t^4) (𝓝[>] 0) (𝓝 (-4/45)) ∧
    Tendsto (fun t => vary f.T e₂ (t,k) / t^6) (𝓝[>] 0) (𝓝 (1/630)) :=
  (f.Texp k).some.limits

theorem signed_limit {g : ℝ → ℝ} {n : ℕ} {a : ℝ}
    (h : Tendsto (fun t => g t / t^n) (𝓝[>] 0) (𝓝 a)) (ha : 0 < a) :
    ∀ᶠ t in 𝓝[>] 0, 0 < g t := by
  filter_upwards [h.eventually (Ioi_mem_nhds ha),self_mem_nhdsWithin] with t h ht
  exact (div_pos_iff_of_pos_right (pow_pos ht n)).mp h

theorem Xlimit (hu : (t,k) ∈ f.domain) :
    Tendsto (fun a => vary f.X e₁ (a,k)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨R,hR,p,_,h⟩ := f.model hu
  have ht : 0 < t := f.pos _ hu.1
  have hz : Tendsto (fun a => f.z (a,k)/a) (𝓝[>] 0) (𝓝 (1/6)) := by
    apply p.zlim.congr'
    filter_upwards [Ioo_mem_nhdsGT ht] with a ha
    rw [(h _ ⟨ha.1,ha.2.trans hR⟩).1]
  have hs : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hh := ((hs.pow 2).mul (f.zlimits k).1).div
    ((hz.const_mul 2).mul (((hz.mul hs).pow 2).const_sub 1)) (by norm_num)
  simp only [zero_pow (by decide : 2 ≠ 0),zero_mul,zero_div] at hh
  apply hh.congr'
  filter_upwards [Ioo_mem_nhdsGT ht] with a ha
  have hv := (f.back hu (Ioo_subset_Ioc_self ha)).1
  have hp := f.zrange hv
  rw [f.X_column hv]
  have h₀ := ha.1.ne'
  have hn : 1-f.z (a,k)^2 ≠ 0 := by nlinarith only [hp.1,hp.2]
  have hx := hp.1.ne'
  dsimp [Xz]
  field_simp

theorem initial (hu : (t,k) ∈ f.domain) : ∃ a ∈ Ioo 0 t,
    0 < vary f.X e₁ (a,k) ∧ 0 < vary f.A e₁ (a,k) := by
  let Y := fun x => vary f.X e₁ (x,k)
  have ht : 0 < t := f.pos _ hu.1
  have hl := signed_limit (f.zlimits k).1 (by norm_num)
  obtain ⟨r,hr,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hl
  obtain ⟨b,hb,hb'⟩ := exists_between (lt_min hr ht)
  have hpos (x) (hx : x ∈ Ioc 0 b) : 0 < vary f.z e₁ (x,k) :=
    hh ⟨hx.1,hx.2.trans_lt (lt_of_lt_of_le hb' (min_le_left _ _))⟩
  have hbt : b < t := hb'.trans_le (min_le_right _ _)
  have hv (x) (hx : x ∈ Ioc 0 b) : (x,k) ∈ f.region := (f.back hu ⟨hx.1,hx.2.trans hbt.le⟩).1
  have hp (x) (hx : x ∈ Ioc 0 b) : 0 < Y x := by
    unfold Y
    rw [f.X_column (hv _ hx)]
    exact mul_pos (Xz_pos (f.zrange (hv _ hx))) (hpos _ hx)
  have he := (f.Xlimit hu).eventually (Iio_mem_nhds (hp b ⟨hb,le_rfl⟩))
  obtain ⟨c,hc,hcb⟩ := (he.and (Ioo_mem_nhdsGT hb)).exists
  have hd (a) (ha : a ∈ Icc c b) : DifferentiableAt ℝ Y a :=
    (f.X_rate (hv _ ⟨hcb.1.trans_le ha.1,ha.2⟩) e₁).differentiableAt
  obtain ⟨a,ha,hd'⟩ := exists_deriv_eq_slope Y hcb.2
    (fun a h => (hd a h).continuousAt.continuousWithinAt)
    (fun a h => (hd a (Ioo_subset_Icc_self h)).differentiableWithinAt)
  have ha' : a ∈ Ioc 0 b := ⟨hcb.1.trans ha.1,ha.2.le⟩
  refine ⟨a,⟨ha'.1,ha.2.trans hbt⟩,hp _ ha',?_⟩
  have hh : 0 < deriv Y a := hd'.symm ▸ div_pos (sub_pos.mpr hc) (sub_pos.mpr hcb.2)
  have hz := f.zrange (hv _ ha')
  have hz' := (zu_bounds hz).2
  have hn : Hz (f.z (a,k)) ≤ 0 := by
    rw [Hz,sub_nonpos,le_div_iff₀ (by have hh := hz.1; positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hz'.le hz.1.le,hz.2]
  rw [show deriv Y a = _ from (f.X_rate (hv _ ha') e₁).deriv] at hh
  linarith only [hh,mul_nonpos_of_nonpos_of_nonneg hn (hpos _ ha').le]

theorem column_positive (h : f.increasing) (hu : (t,k) ∈ f.domain) :
    0 < vary f.z e₁ (t,k) ∧ 0 < vary f.A e₁ (t,k) := by
  obtain ⟨a,ha,hx,hy⟩ := f.initial hu
  let x := fun s => vary f.X e₁ (s,k)
  let y := fun s => vary f.A e₁ (s,k)
  let g := fun s => min (x s) (y s)
  have hv (s) (hs : s ∈ Icc a t) : (s,k) ∈ f.domain := f.back hu ⟨ha.1.trans_le hs.1,hs.2⟩
  have hc : ContinuousOn g (Icc a t) := by
    intro s hs
    have hu := hv _ hs
    exact (show ContinuousAt g s from (f.X_rate hu.1 e₁).continuousAt.min
      (temporal e₁ (f.A_smooth _ hu.1)).continuousAt).continuousWithinAt
  have hg : 0 < g a := lt_min hx hy
  have hh : 0 < g t := by
    by_contra! hn
    let S := Icc a t ∩ g ⁻¹' Iic 0
    have hs : IsCompact S := hc.lowerSemicontinuousOn.isCompact_inter_preimage_Iic isCompact_Icc 0
    obtain ⟨b,hb,hmin⟩ := hs.exists_isLeast (show S.Nonempty from ⟨t,⟨ha.2.le,le_rfl⟩,hn⟩)
    have hab := hb.1.1.lt_of_ne (by rintro rfl; exact hg.not_ge hb.2)
    have he : g b = 0 := by
      obtain ⟨q,hq,hq'⟩ := intermediate_value_Icc' hab.le (hc.mono (Icc_subset_Icc_right hb.1.2))
        ⟨hb.2,hg.le⟩
      have hm := hmin ⟨⟨hq.1,hq.2.trans hb.1.2⟩,hq'.le⟩
      rwa [le_antisymm hq.2 hm] at hq'
    have hi : ∀ s ∈ Ioo a b, 0 < g s := by
      intro s hs
      by_contra! hn
      exact hs.2.not_ge (hmin ⟨⟨hs.1.le,hs.2.le.trans hb.1.2⟩,hn⟩)
    have no (w : ℝ → ℝ) (hw : ∀ s, g s ≤ w s) (h0 : w b = 0) (hd : 0 < deriv w b) : False := by
      have hsg := eventually_nhdsWithin_sign_eq_of_deriv_pos hd h0
      obtain ⟨s,hs,hd⟩ := ((show ∀ᶠ s in 𝓝[<] b, s ∈ Ioo a b from Ioo_mem_nhdsLT hab).and (hsg.filter_mono nhdsWithin_le_nhds)).exists
      rw [sign_pos ((hi s hs).trans_le (hw s)),sign_neg (sub_neg.mpr hs.2)] at hd
      exact (by decide : (1:SignType) ≠ -1) hd
    have hb' := hv b hb.1
    have hz := f.zrange hb'.1
    have he' : x b = Xz (f.z (b,k))*vary f.z e₁ (b,k) := f.X_column hb'.1 e₁
    have hp : 0 ≤ x b := he.symm.trans_le (min_le_left _ _)
    rw [he'] at hp
    have hp := nonneg_of_mul_nonneg_right hp (Xz_pos hz)
    have hy : 0 < y b := by
      refine lt_of_le_of_ne (he.symm.trans_le (min_le_right _ _)) ?_
      intro hn
      apply no y (fun _ => min_le_right _ _) hn.symm
      rw [show deriv y b = _ from (f.A_rate hb'.1 e₁ hn.symm).deriv]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (Mz_pos hz _).le hp) (div_pos (h _ hb') (by norm_num))
    have he : x b = 0 := by
      cases min_choice (x b) (y b) with
      | inl hl => exact hl.symm.trans he
      | inr hl => exact (hy.ne' (hl.symm.trans he)).elim
    apply no x (fun _ => min_le_left _ _) he
    have hn := (mul_eq_zero.mp (he'.symm.trans he)).resolve_left (Xz_pos hz).ne'
    rw [show deriv x b = _ from (f.X_rate hb'.1 e₁).deriv,hn,mul_zero,zero_add]
    exact hy
  have hx : 0 < vary f.X e₁ (t,k) := hh.trans_le (min_le_left _ _)
  rw [f.X_column hu.1] at hx
  exact ⟨pos_of_mul_pos_right hx (Xz_pos (f.zrange hu.1)).le,hh.trans_le (min_le_right _ _)⟩

def ratio (u : Data) := vary f.z e₂ u / vary f.z e₁ u

theorem ratio_limit (k : Plane) :
    Tendsto (fun t => f.ratio (t,k)) (𝓝[>] 0) (𝓝 0) ∧
    ∀ᶠ t in 𝓝[>] 0, f.ratio (t,k) < 0 := by
  have ht : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  obtain ⟨ha,hb⟩ := f.zlimits k
  have hh := ((ht.pow 2).mul hb).div ha (by norm_num)
  simp only [zero_pow (by decide : 2 ≠ 0),zero_mul,zero_div] at hh
  have hp := signed_limit ha (by norm_num)
  constructor
  · apply hh.congr'
    filter_upwards [hp,self_mem_nhdsWithin] with a he h
    dsimp [ratio]
    have h₀ := he.ne'
    have h₁ : a ≠ 0 := (show 0 < a from h).ne'
    field_simp
  · filter_upwards [hp,self_mem_nhdsWithin,hb.eventually (Iio_mem_nhds (by norm_num : -1/3360 < (0:ℝ)))]
      with a ha ht hb
    exact div_neg_of_neg_of_pos ((div_lt_iff₀ (pow_pos ht 5)).mp hb |>.trans_eq (zero_mul _)) ha

theorem nearby (hu : (t,k) ∈ f.domain) {b : ℝ} (hb : b < 0) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), (t,(k.1+b*h,k.2)) ∈ f.domain ∧ (t,(k.1,k.2+h)) ∈ f.domain := by
  have ha : Tendsto (fun h => (t,(k.1+b*h,k.2))) (𝓝 0) (𝓝 (t,k)) := by
    simpa using (show ContinuousAt (fun h => (t,(k.1+b*h,k.2))) 0 by fun_prop).tendsto
  have hc : Tendsto (fun h => (t,(k.1,k.2+h))) (𝓝 0) (𝓝 (t,k)) := by
    simpa using (show ContinuousAt (fun h => (t,(k.1,k.2+h))) 0 by fun_prop).tendsto
  have hr := f.open_region.mem_nhds hu.1
  filter_upwards [(ha.eventually hr).filter_mono nhdsWithin_le_nhds,
    (hc.eventually hr).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with h ha hc hh
  have hk := hu.2
  exact ⟨⟨ha,(add_le_of_nonpos_right (mul_neg_of_neg_of_pos hb hh).le).trans hk.1,hk.2⟩,
    ⟨hc,hk.1,add_nonneg hk.2 (show 0 < h from hh).le⟩⟩

theorem variation_sign (h : f.increasing) (hu : (t,k) ∈ f.domain) (b : ℝ) :
    (b < f.ratio (t,k) → ∀ᶠ s in 𝓝[>] (0:ℝ), f.z (t,k.1+b*s,k.2) < f.z (t,k.1,k.2+s)) ∧
    (f.ratio (t,k) < b → ∀ᶠ s in 𝓝[>] (0:ℝ), f.z (t,k.1,k.2+s) < f.z (t,k.1+b*s,k.2)) := by
  let g := fun s => f.z (t,k.1,k.2+s) - f.z (t,k.1+b*s,k.2)
  have hd := (f.z_smooth _ hu.1).differentiableAt (by norm_num)
  have hv := (push e₂ hd).sub (push (b • e₁) hd)
  have hg : HasDerivAt g (vary f.z e₂ (t,k) - b*vary f.z e₁ (t,k)) 0 := by
    convert! hv using 1
    · ext s
      cases k
      simp [g,move,e₁,e₂,smul_eq_mul,mul_comm]
    · rw [show vary f.z (b • e₁) (t,k) = b*vary f.z e₁ (t,k) from map_smul _ b _]
  have h0 : g 0 = 0 := by simp [g]
  have hi := (f.column_positive h hu).1
  have hh (w : ℝ → ℝ) (h0 : w 0 = 0) (hw : 0 < deriv w 0) : ∀ᶠ t in 𝓝[>] 0, 0 < w t := by
    have hp := eventually_nhdsWithin_sign_eq_of_deriv_pos hw h0
    filter_upwards [hp.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hp
    rwa [sub_zero,sign_pos (show 0 < t from hp),sign_eq_one_iff] at ht
  constructor
  · intro hb
    have hp := (lt_div_iff₀ hi).mp hb
    exact (hh g h0 (hg.deriv.symm ▸ sub_pos.mpr hp)).mono fun _ ht => sub_pos.mp ht
  · intro hb
    have hp := (div_lt_iff₀ hi).mp hb
    exact (hh (-g) (by simp [h0]) (hg.neg.deriv.symm ▸ neg_pos.mpr (sub_neg.mpr hp))).mono
      fun _ ht => sub_neg.mp (neg_pos.mp ht)

theorem ratio_le (h : f.increasing) (hu : (t,k) ∈ f.domain) {s : ℝ}
    (hs : s ∈ Ioo 0 t) (hn : f.ratio (s,k) < 0) : f.ratio (t,k) ≤ f.ratio (s,k) := by
  by_contra! hh
  obtain ⟨b,hb,hb'⟩ := exists_between (lt_min hn hh)
  have hb0 := hb'.trans_le (min_le_left _ _)
  have hbt := hb'.trans_le (min_le_right _ _)
  obtain ⟨a,ha,ha'⟩ := (((f.ratio_limit k).1.eventually (Ioi_mem_nhds hb0)).and
    (Ioo_mem_nhdsGT hs.1)).exists
  have hv := f.back hu (Ioo_subset_Ioc_self hs)
  have hw := f.back hv (Ioo_subset_Ioc_self ha')
  obtain ⟨r,⟨hr,hr'⟩,hx,hy,hz⟩ := ((f.nearby hu hb0).and
    (((f.variation_sign h hw b).1 ha).and (((f.variation_sign h hv b).2 hb).and
      ((f.variation_sign h hu b).1 hbt)))).exists
  exact hz.not_gt (f.single_switch hr hr' ha'.1 ha'.2 hs.2 hx.le hy)

theorem ratio_neg (h : f.increasing) (hu : (t,k) ∈ f.domain) : f.ratio (t,k) < 0 := by
  obtain ⟨s,hn,hs⟩ := ((f.ratio_limit k).2.and (Ioo_mem_nhdsGT (f.pos _ hu.1))).exists
  exact (f.ratio_le h hu hs hn).trans_lt hn

theorem antitone (h : f.increasing) (hu : (t,k) ∈ f.domain) :
    AntitoneOn (fun s => f.ratio (s,k)) (Ioc 0 t) := by
  intro a ha b hb hab
  rcases hab.eq_or_lt with rfl|hl
  · rfl
  exact f.ratio_le h (f.back hu hb) ⟨ha.1,hl⟩ (f.ratio_neg h (f.back hu ha))

theorem advance {g : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (h₀ : ∀ᶠ a in 𝓝[>] 0, 0 < g a) (hc : ContinuousOn g (Ioc 0 t))
    (hr : ∀ a ∈ Ioo 0 t, 0 < g a → 0 < deriv g a) : 0 < g t := by
  obtain ⟨a,ha,ha'⟩ := (h₀.and (Ioo_mem_nhdsGT ht)).exists
  obtain ⟨b,hb,hb'⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ha'.2.le)
    (hc.mono fun _ h => ⟨ha'.1.trans_le h.1,h.2⟩)
  have hp := ha.trans_le (hb' (left_mem_Icc.mpr ha'.2.le))
  rcases hb.2.eq_or_lt with rfl|hl
  · exact hp
  have hd := hr b ⟨ha'.1.trans_le hb.1,hl⟩ hp
  have hsg := eventually_nhdsWithin_sign_eq_of_deriv_pos (f := fun s => g s-g b)
    (by rwa [deriv_sub_const]) (by simp)
  obtain ⟨s,hs,hh⟩ := ((hsg.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hl)).exists
  rw [sign_pos (sub_pos.mpr hh.1),sign_eq_one_iff] at hs
  exact (hs.not_ge (sub_nonpos.mpr (hb' ⟨hb.1.trans hh.1.le,hh.2.le⟩))).elim

theorem duration_pos (hu : (t,k) ∈ f.domain) (d : Data) (hd : d.1 = 0)
    (h₀ : ∀ᶠ a in 𝓝[>] 0, 0 < vary f.T d (a,k))
    (hv : ∀ a ∈ Ioo 0 t, vary f.z d (a,k) ≤ 0) : 0 < vary f.T d (t,k) := by
  refine advance (f.pos _ hu.1) h₀ ?_ ?_
  · exact fun a ha => (f.T_rate (f.back hu ha).1 d hd).continuousAt.continuousWithinAt
  intro a ha hp
  have he := f.back hu (Ioo_subset_Ioc_self ha)
  have hh := (f.T_rate he.1 d hd).deriv
  change 0 < deriv (fun a => vary f.T d (a,k)) a
  rw [show deriv (fun a => vary f.T d (a,k)) a = _ from hh]
  exact sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos (f.weight_pos he).le (hv a ha)).trans_lt
    (div_pos hp (mul_pos (by norm_num) (f.zrange he.1).1)))

theorem curvature (h : f.increasing) (hu : (t,k) ∈ f.domain) : 0 < vary f.T e₂ (t,k) := by
  refine f.duration_pos hu e₂ rfl (signed_limit (f.Tlimits k).2 (by norm_num)) ?_
  intro a ha
  have he := f.back hu (Ioo_subset_Ioc_self ha)
  have hh := (div_lt_iff₀ (f.column_positive h he).1).mp (f.ratio_neg h he)
  exact (hh.trans_eq (zero_mul _)).le

theorem combo (g : Data → ℝ) (v : Data) (b : ℝ) :
    vary g (b • e₁ - e₂) v = b * vary g e₁ v - vary g e₂ v := by
  unfold vary
  rw [map_sub,map_smul,smul_eq_mul]

theorem fixed (h : f.increasing) (hu : (t,k) ∈ f.domain) :
    0 < vary f.T (f.ratio (t,k) • e₁ - e₂) (t,k) := by
  let b := f.ratio (t,k)
  have hb : b < 0 := f.ratio_neg h hu
  let d := b • e₁ - e₂
  have hd : d.1 = 0 := by simp [d,e₁,e₂]
  have ht := f.pos _ hu.1
  refine f.duration_pos hu d hd ?_ ?_
  · obtain ⟨ha,hc⟩ := f.Tlimits k
    have hi : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hp := (ha.const_mul b).sub ((hi.pow 2).mul hc)
    simp only [zero_pow (by decide : 2 ≠ 0),zero_mul,sub_zero] at hp
    have hh : Tendsto (fun a => vary f.T d (a,k) / a^4) (𝓝[>] 0) (𝓝 (b * (-4/45))) := by
      apply hp.congr'
      filter_upwards [self_mem_nhdsWithin] with a ha
      have hn := (show 0 < a from ha).ne'
      change _ = vary f.T (b • e₁ - e₂) (a,k) / _
      rw [combo]
      field_simp
    exact signed_limit hh (mul_pos_of_neg_of_neg hb (by norm_num))
  intro a ha
  have he := f.back hu (Ioo_subset_Ioc_self ha)
  have hh := f.antitone h hu (Ioo_subset_Ioc_self ha) ⟨ht,le_rfl⟩ ha.2.le
  have hv := (le_div_iff₀ (f.column_positive h he).1).mp hh
  change vary f.z (b • e₁ - e₂) (a,k) ≤ 0
  rw [combo,sub_nonpos]
  exact hv

theorem jacobian (h : f.increasing) (hu : u ∈ f.domain) :
    vary f.z e₁ u * vary f.T e₂ u - vary f.z e₂ u * vary f.T e₁ u < 0 := by
  obtain ⟨t,k⟩ := u
  have hp := (f.column_positive h hu).1
  have hh := f.fixed h hu
  rw [combo,sub_pos,ratio,div_mul_eq_mul_div,lt_div_iff₀ hp] at hh
  exact sub_neg.mpr (by rwa [mul_comm])

def proper := ∀ K : Set Data, IsCompact K → (∀ v ∈ K, 0 < v.1 ∧ 0 < v.2.1) →
    IsCompact {u ∈ f.domain | f.read u ∈ K}

def affine := ∀ (t : ℝ) (k : Plane), 0 < t → k.1 ≤ 1/4 → k.2 = 0 → (t,k) ∈ f.region

def models (h : f.increasing) (p : f.proper) : Models where
  domain := f.domain
  z := f.z
  T := f.T
  G := f.G
  earlier := fun _ hu _ ht => f.back hu ht
  shape := fun _ hu => ⟨f.pos _ hu.1,(f.zrange hu.1).1,hu.2⟩
  interior := f.interior
  z_smooth := fun _ hu => f.z_smooth _ hu.1
  T_smooth := fun _ hu => f.T_smooth _ hu.1
  G_smooth := fun _ hu => f.G_smooth _ hu.1
  unique := f.injective
  det := fun _ hu => f.jacobian h hu
  curve := fun u hu => f.curvature h (show (u.1,u.2) ∈ f.domain from hu)
  compact := p
  first := fun _ hu => (f.rates hu.1).2.2
  second := fun _ hu => f.second _ hu.1

theorem realization (h : f.increasing) (p : f.proper) (a : f.affine) :
    (f.models h p).Realization := by
  constructor
  · intro u hu
    obtain ⟨R,hR,q,hq,hr⟩ := f.model hu
    have ht : u.1 ∈ Ioo 0 R := ⟨f.pos _ hu.1,hR⟩
    refine ⟨⟨R,hR,q,hq,?_,(hr _ ht).2⟩⟩
    filter_upwards [isOpen_Ioo.mem_nhds ht] with t ht
    exact (hr _ ht).1
  · intro u hu hc r hr
    have ht := f.pos u hu.1
    have hv : (r,u.2) ∈ f.domain := ⟨a _ _ (ht.trans_le hr) hu.2.1 hc,hu.2⟩
    obtain ⟨R,hR,q,hq,hh⟩ := f.model hv
    have hw : r ∈ Ioc 0 R := ⟨ht.trans_le hr,hR.le⟩
    refine ⟨q.take hw,⟨hu.2.1,le_rfl,?_⟩,hh _ ⟨ht,hr.trans_lt hR⟩⟩
    intro x hx
    change q.S (x+q.U r) = _
    rw [hq.slope _ (Profile.inside hw hx)]
    simp [hc]
  · intro k _ _
    refine ⟨?_,f.short_z k,f.short_T k,f.short_G k,?_⟩
    · filter_upwards [f.short_region k] with u hu ht hx
      exact ⟨hu ht,hx.1.le,hx.2.le⟩
    refine Eventually.of_forall fun v => ?_
    obtain ⟨b,hb,hc,hv⟩ := f.reference v
    exact ⟨⟨b,hb,hc,hv⟩⟩

end Family
end Parabolic

end
end FourCycles.Quarter
