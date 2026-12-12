module

public import FourCycles.ParabolicDirection

@[expose] public section

/-!
# Directional increase of the asymmetry

At an interior zero of the speed variation the nonincreasing
column ratio controls all earlier signs. The companion
variation is then strictly positive by scalar comparison.
-/

namespace FourCycles.Quarter.Parabolic.Dirichlet

open Set Filter
open scoped Topology ContDiff

noncomputable section

variable {u : Data} {a : Phase} {s : ℝ}

def Rising (u w : Data) : Prop := w.1=0 ∧ ∀ s ∈ Ioo 0 u.1, 0 < δ w point (s,u)

theorem Good.alpha (h : Good u) : Rising u (α u) := ⟨α_time _,fun _ hs => h.α_interior hs⟩
theorem Good.beta (h : Good u) : Rising u (β u) := ⟨β_time _,fun _ hs => h.β_pos hs⟩

theorem by_columns (g : Data → ℝ) (w : Data) (hw : w.1=0) (u : Data) :
    vary g w u = w.2.1*vary g e₁ u+w.2.2*vary g e₂ u := by
  have hi : w=w.2.1 • e₁+w.2.2 • e₂ := by ext <;> simp [e₁,e₂,hw]
  unfold vary
  nth_rw 1 [hi]
  simp only [map_add,map_smul,smul_eq_mul]

namespace Rising
variable {w : Data} (h : Good u) (hs : Rising u w)
include h hs

theorem peak : 0 < w.2.1 := (hs.2 _ h.mid).trans_eq (h.vary_peak _)

def adj (s : ℝ) := w.2.1+w.2.2 * family.ratio (s,u.2)

theorem linear (ht : s ∈ Ioc 0 u.1) :
    vary z w (s,u.2) = adj (u := u) (w := w) s * vary z e₁ (s,u.2) := by
  have hp : 0 < vary z e₁ (s,u.2) := (family.column_positive increasing (h.back ht).1).1
  rw [by_columns z _ hs.1]
  change _ = (w.2.1+w.2.2*(vary z e₂ (s,u.2)/vary z e₁ (s,u.2))) * vary z e₁ (s,u.2)
  field_simp

theorem early :
    Tendsto (fun t => vary family.X w (t,u.2)) (𝓝[>] 0) (𝓝 0) ∧
    ∀ᶠ t in 𝓝[>] 0, 0 < vary z w (t,u.2) := by
  have ha := (((family.ratio_limit u.2).1.const_mul w.2.2).const_add w.2.1)
  rw [mul_zero,add_zero] at ha
  have hh := ha.mul (family.Xlimit (show (u.1,u.2) ∈ family.domain from h.1))
  rw [mul_zero] at hh
  constructor
  · apply hh.congr'
    filter_upwards [Ioo_mem_nhdsGT h.Tpos] with t ht
    have hu := h.back (Ioo_subset_Ioc_self ht)
    rw [family.X_column hu.1.1,family.X_column hu.1.1]
    change _ * (_* vary z e₁ _) = _ * vary z w _
    rw [linear h hs (Ioo_subset_Ioc_self ht)]
    unfold adj
    ring
  filter_upwards [ha.eventually (Ioi_mem_nhds (peak h hs)),Ioo_mem_nhdsGT h.Tpos] with t ha ht
  rw [linear h hs (Ioo_subset_Ioc_self ht)]
  exact mul_pos ha (family.column_positive increasing (h.back (Ioo_subset_Ioc_self ht)).1).1

theorem before (ht : s ∈ Ioc 0 u.1) (he : vary z w (s,u.2)=0) :
    ∀ t ∈ Ioc 0 s, 0 ≤ vary z w (t,u.2) := by
  have hv := (h.back ht).1
  rw [linear h hs ht] at he
  have ha := (mul_eq_zero.mp he).resolve_right (family.column_positive increasing hv).1.ne'
  have hn := family.ratio_neg increasing hv
  have hc : 0 < w.2.2 := by unfold adj at ha; nlinarith only [hn,ha,peak h hs]
  intro t ht'
  have hb : t ∈ Ioc 0 u.1 := ⟨ht'.1,ht'.2.trans ht.2⟩
  rw [linear h hs hb]
  apply mul_nonneg _ (family.column_positive increasing (h.back hb).1).1.le
  have hr := family.antitone increasing hv ht' ⟨ht.1,le_rfl⟩ ht'.2
  exact ha.symm.trans_le (add_le_add_right (mul_le_mul_of_nonneg_left hr hc.le) _)

theorem cross (ht : s ∈ Ioo 0 u.1) (he : vary family.X w (s,u.2)=0) :
    0 < deriv (fun t => vary family.X w (t,u.2)) s := by
  let Y := fun t => vary family.X w (t,u.2)
  let Z := fun t => vary family.A w (t,u.2)
  have reg (t) (ht' : t ∈ Ioc 0 s) := h.back ⟨ht'.1,ht'.2.trans ht.2.le⟩
  have hstop := reg s ⟨ht.1,le_rfl⟩
  rw [family.X_column hstop.1.1] at he
  have hz : vary z w (s,u.2)=0 := (mul_eq_zero.mp he).resolve_left
    (Response.Order.Xz_pos (zmem hstop.1.1)).ne'
  have hpos := before h hs (Ioo_subset_Ioc_self ht) hz
  obtain ⟨b,hb,hb'⟩ := ((early h hs).2.and (Ioo_mem_nhdsGT ht.1)).exists
  have he : 0 < Y b := by
    unfold Y
    rw [family.X_column (reg b (Ioo_subset_Ioc_self hb')).1.1]
    exact mul_pos (Response.Order.Xz_pos (zmem (reg b (Ioo_subset_Ioc_self hb')).1.1)) hb
  obtain ⟨a,ha,ha'⟩ := (((early h hs).1.eventually (Iio_mem_nhds he)).and (Ioo_mem_nhdsGT hb'.1)).exists
  have hd (t) (hx : t ∈ Icc a b) : DifferentiableAt ℝ Y t :=
    (family.X_rate (reg t ⟨ha'.1.trans_le hx.1,hx.2.trans hb'.2.le⟩).1.1 w).differentiableAt
  obtain ⟨c,hc,hc'⟩ := exists_deriv_eq_slope Y ha'.2 (fun _ ht => (hd _ ht).continuousAt.continuousWithinAt)
    (fun _ ht => (hd _ (Ioo_subset_Icc_self ht)).differentiableWithinAt)
  have hc0 := ha'.1.trans hc.1
  have hcs := hc.2.trans hb'.2
  have hcont (t) (hx : t ∈ Icc c s) : DifferentiableAt ℝ Z t :=
    (temporal w (family.A_smooth _ (reg t ⟨hc0.trans_le hx.1,hx.2⟩).1.1)).differentiableAt
  have hc : 0 < Z c := by
    have hv := reg c ⟨hc0,hcs.le⟩
    have hp : 0 < deriv Y c := hc'.symm ▸ div_pos (sub_pos.mpr ha) (sub_pos.mpr ha'.2)
    rw [show deriv Y c = _ from (family.X_rate hv.1.1 w).deriv] at hp
    have hr := family.zrange hv.1.1
    have hn : Response.Order.Hz (family.z (c,u.2)) ≤ 0 := by
      rw [Response.Order.Hz,sub_nonpos,le_div_iff₀ (by have he := hr.1; positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left (Response.Order.zu_bounds hr).2.le hr.1.le,hr.2]
    exact lt_of_lt_of_le hp (add_le_of_nonpos_left
      (mul_nonpos_of_nonpos_of_nonneg hn (hpos _ ⟨hc0,hcs.le⟩)))
  have hj : 0 < Z s := by
    refine positive_of_upcrossing hcs (fun _ ht => (hcont _ ht).continuousAt.continuousWithinAt)
      (fun _ ht => hcont _ (Ico_subset_Icc_self ht)) hc ?_
    intro t he hh
    have hb := hc0.trans_le he.1
    have hi := reg t ⟨hb,he.2⟩
    rw [show deriv Z t = _ from (family.A_rate hi.1.1 w hh).deriv]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (Response.Order.Mz_pos (zmem hi.1.1) _).le
      (hpos _ ⟨hb,he.2⟩)) (div_pos (h.sample ⟨hb,he.2.trans_lt ht.2⟩ w hs.1 hs.2) (by norm_num))
  rw [(family.X_rate hstop.1.1 w).deriv,show vary family.z w _ = 0 from hz,mul_zero,zero_add]
  exact hj

theorem zpos (ht : s ∈ Ioo 0 u.1) : 0 < vary z w (s,u.2) := by
  obtain ⟨a,ha,ha'⟩ := ((early h hs).2.and (Ioo_mem_nhdsGT ht.1)).exists
  have hv (t) (ht' : t ∈ Icc a s) := h.back ⟨ha'.1.trans_le ht'.1,ht'.2.trans ht.2.le⟩
  have ha0 := hv a (left_mem_Icc.mpr ha'.2.le)
  have he : 0 < vary family.X w (a,u.2) := by
    rw [family.X_column ha0.1.1]
    exact mul_pos (Response.Order.Xz_pos (zmem ha0.1.1)) ha
  have hp := positive_of_upcrossing (f := fun t => vary family.X w (t,u.2)) ha'.2
    (fun t hx => (family.X_rate (hv t hx).1.1 w).continuousAt.continuousWithinAt)
    (fun t hx => (family.X_rate (hv t (Ico_subset_Icc_self hx)).1.1 w).differentiableAt) he
    (fun t hx he => cross h hs ⟨ha'.1.trans_le hx.1,hx.2.trans_lt ht.2⟩ he)
  have hb := h.back (Ioo_subset_Ioc_self ht)
  change 0 < vary family.X w (s,u.2) at hp
  rw [family.X_column hb.1.1] at hp
  exact pos_of_mul_pos_right hp (Response.Order.Xz_pos (zmem hb.1.1)).le

theorem endpoint : 0 ≤ vary z w u := by
  have hd := (temporal w (family.z_smooth _ h.1.1)).continuousAt
  apply ge_of_tendsto (hd.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio u.1)))
  filter_upwards [Ioo_mem_nhdsLT h.Tpos] with s ht
  exact (zpos h hs ht).le

theorem rpos : 0 ≤ vary r w u := by
  have hh := variation (z_s h.1.1) w
  have hn : 1-z u ≠ 0 := (sub_pos.mpr (zmem h.1.1).2).ne'
  have hd := (hh.const_add 1).div (hh.const_sub 1) (by simpa using hn)
  have he := (variation (r_s h.1.1) w).unique (hd.congr_of_eventuallyEq
    (((move_lim u w).eventually h.beyond).mono fun _ hv => rQ hv.1.1))
  simp only [Function.comp_apply,move_start] at he
  rw [he]
  exact div_nonneg (by nlinarith only [endpoint h hs]) (sq_nonneg _)

theorem Tneg : vary T w u < 0 := by
  have hd : (-w).1=0 := by simp [hs.1]
  have hi : ∀ᶠ s in 𝓝[>] 0, 0 < vary T (-w) (s,u.2) := by
    have hp := family.Tlimits u.2
    have ha : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hq := (hp.1.const_mul (-w).2.1).add (((ha.pow 2).mul hp.2).const_mul (-w).2.2)
    simp only [zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero,add_zero] at hq
    have hlim : Tendsto (fun t => vary T (-w) (t,u.2)/t^4) (𝓝[>] 0) (𝓝 ((-w).2.1*(-4/45))) := by
      apply hq.congr'
      filter_upwards [self_mem_nhdsWithin] with a ha
      have hn := (show 0<a from ha).ne'
      rw [by_columns T _ hd]
      change _ * (vary T e₁ _ / _) + _ * (_ * (vary T e₂ _ / _)) = _
      field_simp
    exact Family.signed_limit hlim (mul_pos_of_neg_of_neg (neg_neg_of_pos (peak h hs)) (by norm_num))
  have hz : ∀ t ∈ Ioo 0 u.1, vary z (-w) (t,u.2) ≤ 0 := by
    intro t ht
    rw [vary,map_neg]
    exact neg_nonpos.mpr (zpos h hs ht).le
  have ht := family.duration_pos (show (u.1,u.2) ∈ family.domain from h.1) (-w) hd hi hz
  rw [vary,map_neg] at ht
  exact neg_pos.mp ht

end Rising

end
end FourCycles.Quarter.Parabolic.Dirichlet
