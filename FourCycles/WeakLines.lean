module

public import FourCycles.WeakPower

@[expose] public section

/-! # Test on lines for the weak-focus profiles -/

namespace FourCycles.Saddle.WeakPower
open Set
noncomputable section

variable {p : Params} {w : Shape p} (hw : CubicWeak w) (hp : LimitBounds p)

def V (w : Shape p) (y : ℝ) := P w (z y)
def valid (w : Shape p) (y : ℝ) := 0 < y ∧ (z y < w.b ∨ p.p < z y)

variable {u v y : ℝ}

include hp in
theorem Apos : 0 < p.A := by linarith [hp.A]
include hp in
theorem region : p.saddleRange := Params.range_of_angular hp.angular (Apos hp)
include hp in
theorem gain : 0 < p.β/(1+p.A) :=
  div_pos (hp.angular.2.2.2.trans hp.β_gt) (by linarith [hp.A])

include hw in
theorem normal (hy : valid w y) : y ≠ p.A := by
  rintro rfl
  rcases hy.2 with h|h
  · exact (lt_irrefl p.p) (h.trans hw.low)
  · exact (lt_irrefl p.p) h

include hp in
theorem high (hy : p.A < y) : valid w y :=
  ⟨(Apos hp).trans hy,.inr (z_order (Apos hp) hy)⟩

include hw in
theorem Vd (hy : valid w y) : HasDerivAt (V w) (Q w y*heightD p y) y := by
  have h := heightD_ne p hy.1 (normal hw hy)
  have hh := hy.1
  convert! (Pd hw (z_mem hh) hy.2).comp y (z_deriv hh) using 1
  unfold Q B
  field_simp

include hw hp

omit hp in
theorem mean_range (H : p.saddleRange) (huv : u < v) (hf : ∀ t ∈ Icc u v, valid w t) :
    ∃ t ∈ Ioo u v, (height p v-height p u)*Q w t = V w v-V w u := by
  have he (t : ℝ) (ht : t ∈ Icc u v) := Vd hw (hf t ht)
  have hh (t : ℝ) (ht : t ∈ Icc u v) := height_derivative p H (hf t ht).1
  obtain ⟨t,ht,hm⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (V w)
    (fun t => Q w t*heightD p t) huv (fun t h => (he t h).continuousAt.continuousWithinAt)
    (fun t h => he t (Ioo_subset_Icc_self h)) (height p) (heightD p)
    (fun t h => (hh t h).continuousAt.continuousWithinAt) (fun t h => hh t (Ioo_subset_Icc_self h))
  have hv := hf t (Ioo_subset_Icc_self ht)
  exact ⟨t,ht,mul_right_cancel₀ (heightD_ne p hv.1 (normal hw hv)) (by simpa only [mul_assoc] using hm)⟩

theorem mean (huv : u < v) (hf : ∀ t ∈ Icc u v, valid w t) :
    ∃ t ∈ Ioo u v, (height p v-height p u)*Q w t = V w v-V w u :=
  mean_range hw (region hp) huv hf

omit hp in
theorem outerQ_range (hA : 0 < p.A) (hq : Range p) (hy : p.A < y) : 0 < Q w y ∧ deriv (Q w) y < 0 := by
  have h := hA.trans hy
  obtain ⟨hd,hk⟩ := outside_range hw hq (z_mem h) (z_order hA hy)
  have hb : 0 < B p y := mul_pos (by positivity) (heightD_right p h hy)
  have ht : 0 < η p*P w (z y) := mul_pos (hq.pos) (Real.exp_pos _)
  refine ⟨?_,?_⟩
  · rw [Q,neg_mul]
    exact div_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos ht) hd) hb
  · rw [(Qd hw hA h hy.ne' (.inr (z_order hA hy))).deriv]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ht hk) (by positivity)

theorem outerQ (hy : p.A < y) : 0 < Q w y ∧ deriv (Q w) y < 0 :=
  outerQ_range hw (Apos hp) (range_of_angular hp.angular) hy

omit hp in
theorem outerAnti_range (hA : 0 < p.A) (hq : Range p) : StrictAntiOn (Q w) (Ioi p.A) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
    (fun y hy => (Qd hw hA (hA.trans hy) hy.ne'
      (.inr (z_order hA hy))).continuousAt.continuousWithinAt)
  rw [interior_Ioi]
  exact fun y hy => (outerQ_range hw hA hq hy).2

theorem outerAnti : StrictAntiOn (Q w) (Ioi p.A) :=
  outerAnti_range hw (Apos hp) (range_of_angular hp.angular)

omit hp in
theorem innerD : StrictAntiOn (D w) (Ioo 0 w.b) := by
  have hd (t : ℝ) (ht : t ∈ Ioo 0 w.b) :=
    Dd ⟨ht.1,ht.2.trans w.one⟩ (ht.2.trans hw.low).ne ht.2.ne
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
  rw [interior_Ioo]
  intro t ht
  rw [(hd t ht).deriv,D']
  exact sub_neg.mpr ((g'_neg ⟨ht.1,ht.2.trans w.one⟩).trans (r'_pos hw ht.2))

omit hw hp in
theorem z_le (hu : 0 < u) (h : u ≤ v) : z u ≤ z v := by
  rcases h.eq_or_lt with rfl|h
  · exact le_rfl
  · exact (z_order hu h).le

omit hp in
theorem innerAnti_range (hA : 0 < p.A) (hq : Range p) (hu : 0 < u) (h : u < v) (hv : v < p.A) (hb : z v < w.b)
    (hQ : 0 < Q w v) : Q w v < Q w u := by
  have hv' := hu.trans h
  have ht : 0 < η p*P w (z v) := mul_pos (hq.pos) (Real.exp_pos _)
  have hneg : B p v < 0 := mul_neg_of_pos_of_neg (by positivity) (heightD_left p hv' hv)
  have hD : 0 < D w (z v) := by
    by_contra! hn
    rw [Q,neg_mul] at hQ
    exact hQ.not_ge (div_nonpos_of_nonneg_of_nonpos
      (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr ht.le) hn) hneg.le)
  have hr (y : ℝ) (hy : y ∈ Icc u v) :=
    Qd hw hA (hu.trans_le hy.1) (hy.2.trans_lt hv).ne
      (.inl ((z_le (hu.trans_le hy.1) hy.2).trans_lt hb))
  have ha : StrictAntiOn (Q w) (Icc u v) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun y hy => (hr y hy).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro y hy
    rw [(hr y (Ioo_subset_Icc_self hy)).deriv]
    have hy' := hu.trans hy.1
    have hz := z_order hy' hy.2
    have hd := innerD hw ⟨(z_mem hy').1,hz.trans hb⟩ ⟨(z_mem hv').1,hb⟩ hz
    have hk := inside_range hw hq (z_mem hy') (hz.trans hb) (hD.trans hd).le
    have hB : B p y < 0 := mul_neg_of_pos_of_neg (by positivity)
      (heightD_left p hy' (hy.2.trans hv))
    exact div_neg_of_pos_of_neg (mul_pos (mul_pos (hq.pos) (Real.exp_pos _)) hk)
      (mul_neg_of_pos_of_neg (by positivity) hB)
  exact ha ⟨le_rfl,h.le⟩ ⟨h.le,le_rfl⟩ h

theorem innerAnti (hu : 0 < u) (h : u < v) (hv : v < p.A) (hb : z v < w.b)
    (hQ : 0 < Q w v) : Q w v < Q w u :=
  innerAnti_range hw (Apos hp) (range_of_angular hp.angular) hu h hv hb hQ

omit hw hp
/-- The index and residue hypotheses for the smooth weak profile. -/
structure Profile (p : Params) : Prop where
  reg : p.saddleRange
  range : Range p
  beta : 0 < p.β

def profile (h : LimitBounds p) : Profile p :=
  ⟨region h,range_of_angular h.angular,h.angular.2.2.2.trans h.β_gt⟩

variable (H : Profile p) (hα : p.α = 0)

theorem Profile.gain (H : Profile p) : 0 < p.β/(1+p.A) := div_pos H.beta (by linarith [H.reg.1])

theorem Profile.high (H : Profile p) (hy : p.A < y) : valid w y :=
  ⟨H.reg.1.trans hy,.inr (z_order H.reg.1 hy)⟩

include hw H hα

theorem slope_lt_profile (hu : valid w u) (hv : valid w v) :
    slope p u < slope p v ↔ V w u < V w v := by
  have ha := (signs hw (z_mem hu.1) hu.2).1
  have hb := (signs hw (z_mem hv.1) hv.2).1
  rw [slope_deficit hw (H.reg.1) hα hu.1 (normal hw hu),
    slope_deficit hw (H.reg.1) hα hv.1 (normal hw hv), sub_lt_sub_iff_left,
    mul_lt_mul_iff_of_pos_left (H.gain)]
  unfold V P
  rw [Real.exp_lt_exp,neg_mul,neg_mul,neg_lt_neg_iff,mul_lt_mul_iff_of_pos_left (H.range.pos)]
  exact (Real.strictMonoOn_log.lt_iff_lt hb ha).symm

theorem exterior_profile (hy : p.A < y) : slope p y < p.γ := by
  have hv := H.high (w := w) hy
  rw [slope_deficit hw (H.reg.1) hα hv.1 hy.ne']
  exact sub_lt_self _ (mul_pos (H.gain) (signs hw (z_mem hv.1) hv.2).1)

theorem interior_profile (hy : 0 < y) (hi : y < p.A) (hz : w.b ≤ z y) :
    p.γ ≤ slope p y := by
  have hr := z_order hy hi
  have hh := (z_mem hy).2.trans hw.c
  have hx : Z w (z y) ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hh.le)) (sub_nonneg.mpr hz))
      (sub_nonpos.mpr hr.le)
  rw [slope_deficit hw (H.reg.1) hα hy hi.ne]
  linarith only [mul_nonpos_of_nonneg_of_nonpos (H.gain).le hx]

theorem monotone_profile : StrictMonoOn (slope p) (Ioi p.A) := by
  intro u hu v hv h
  change p.A < u at hu
  change p.A < v at hv
  have hu' := H.high (w := w) hu
  have hv' := H.high (w := w) hv
  rw [slope_lt_profile hw H hα hu' hv',←sub_pos]
  obtain ⟨t,ht,he⟩ := mean_range hw H.reg h (fun t ht => H.high (hu.trans_le ht.1))
  rw [← he]
  exact mul_pos (sub_pos.mpr (height_mono p (H.reg) hu.le hv.le h))
    (outerQ_range hw H.reg.1 H.range (hu.trans ht.1)).1

omit hw H hα in
private theorem increments {ν a b i₁ i₂ e₁ e₂ c d e f : ℝ} (hν : 0 < ν)
    (ha : 0 < a) (hb : 0 < b) (he : 0 < e₁) (h₁ : e₂ < e₁)
    (h₂ : 0 < i₁ → i₁ < i₂) (hc : c < e)
    (hi : c = a*e₁) (hj : e = ν*a*i₁) (hk : d = b*e₂) (hl : f = ν*b*i₂) : d < f := by
  have hh : e₁ < ν*i₁ := (mul_lt_mul_iff_of_pos_left ha).mp (by nlinarith only [hc,hi,hj])
  have hq := pos_of_mul_pos_right (he.trans hh) hν.le
  have H := h₁.trans (hh.trans (mul_lt_mul_of_pos_left (h₂ hq) hν))
  rw [hk,hl]
  linarith only [mul_lt_mul_of_pos_left H hb]

/-- After a negative sample, every nonnegative gap is followed by
strictly positive gaps along the whole line towards the turns. -/
theorem line_profile {ν i j k a b c : ℝ} (hν : 0 < ν) (hk : 0 < k) (hkj : k < j)
    (hji : j < i) (hi : i < p.A) (ha : p.A < a) (hab : a < b) (hbc : b < c)
    (h₁ : height p j-height p i = ν*(height p b-height p a))
    (h₂ : height p k-height p j = ν*(height p c-height p b))
    (h₀ : slope p i < slope p a) (hs : slope p b ≤ slope p j) : slope p c < slope p k := by
  have hj := hk.trans hkj
  have hi' := hj.trans hji
  have hb := ha.trans hab
  have hc := hb.trans hbc
  have hzi : z i < w.b := lt_of_not_ge fun hn =>
    (h₀.trans (exterior_profile hw H hα ha)).not_ge (interior_profile hw H hα hi' hi hn)
  have hin {t : ℝ} (ht : 0 < t) (ht' : t ≤ i) : valid w t :=
    ⟨ht,.inl ((z_le ht ht').trans_lt hzi)⟩
  have hout {t : ℝ} (ht : p.A < t) := H.high (w := w) ht
  rw [slope_lt_profile hw H hα (hin hi' le_rfl) (hout ha)] at h₀
  rw [←not_lt,slope_lt_profile hw H hα (hin hj hji.le) (hout hb),not_lt] at hs
  rw [slope_lt_profile hw H hα (hout hc) (hin hk (hkj.trans hji).le)]
  obtain ⟨u,hu,hu'⟩ := mean_range hw H.reg hab (fun _ ht => hout (ha.trans_le ht.1))
  obtain ⟨v,hv,hv'⟩ := mean_range hw H.reg hbc (fun _ ht => hout (hb.trans_le ht.1))
  obtain ⟨s,hss,hs'⟩ := mean_range hw H.reg hji (fun _ ht => hin (hj.trans_le ht.1) ht.2)
  obtain ⟨t,ht,ht'⟩ := mean_range hw H.reg hkj (fun _ ht => hin (hk.trans_le ht.1) (ht.2.trans hji.le))
  have hum := ha.trans hu.1
  have hvm := hb.trans hv.1
  have hm := height_mono p (H.reg)
  have hqa := outerAnti_range hw H.reg.1 H.range hum hvm (hu.2.trans hv.1)
  have hqb := innerAnti_range hw H.reg.1 H.range (hk.trans ht.1) (ht.2.trans hss.1) (hss.2.trans hi)
    ((z_order (hj.trans hss.1) hss.2).trans hzi)
  have hds : V w j-V w i = ν*(height p b-height p a)*Q w s := by
    rw [←h₁]; linarith only [hs']
  have hdt : V w k-V w j = ν*(height p c-height p b)*Q w t := by
    rw [←h₂]; linarith only [ht']
  have hh := increments hν (sub_pos.mpr (hm ha.le hb.le hab)) (sub_pos.mpr (hm hb.le hc.le hbc))
    (outerQ_range hw H.reg.1 H.range hum).1 hqa hqb (by linarith only [h₀,hs]) hu'.symm hds hv'.symm hdt
  linarith only [hh,hs]

omit H
include hp

theorem slope_lt (hu : valid w u) (hv : valid w v) :
    slope p u < slope p v ↔ V w u < V w v :=
  slope_lt_profile hw (profile hp) hα hu hv

theorem exterior (hy : p.A < y) : slope p y < p.γ :=
  exterior_profile hw (profile hp) hα hy

theorem interior (hy : 0 < y) (hi : y < p.A) (hz : w.b ≤ z y) :
    p.γ ≤ slope p y :=
  interior_profile hw (profile hp) hα hy hi hz

theorem monotone : StrictMonoOn (slope p) (Ioi p.A) :=
  monotone_profile hw (profile hp) hα

theorem line {ν i j k a b c : ℝ} (hν : 0 < ν) (hk : 0 < k) (hkj : k < j)
    (hji : j < i) (hi : i < p.A) (ha : p.A < a) (hab : a < b) (hbc : b < c)
    (h₁ : height p j-height p i = ν*(height p b-height p a))
    (h₂ : height p k-height p j = ν*(height p c-height p b))
    (h₀ : slope p i < slope p a) (hs : slope p b ≤ slope p j) : slope p c < slope p k :=
  line_profile hw (profile hp) hα hν hk hkj hji hi ha hab hbc h₁ h₂ h₀ hs

end
end FourCycles.Saddle.WeakPower
