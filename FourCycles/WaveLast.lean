module

public import FourCycles.WaveRescale

@[expose] public section

/-!
# The last equality of synchronized speeds (§§10.4 and 11)

The derivative of the logarithmic speed ratio separates the two
asymmetries near the section. The potential estimate uses the
smaller kinetic energy, without integrating the singular force.
-/
noncomputable section
open Set Filter
open scoped Topology
namespace FourCycles.Response.Order.Wave

variable {r l t : ℝ} (p q : Wave r)

def logRatio (t : ℝ) := Real.log (p.p t/p.n t)
def damping (t : ℝ) := p.speed t*(1-p.z t^2)/4

theorem damping_pos (ht : t ∈ Ioc 0 r) : 0 < p.damping t := by
  obtain ⟨h,h'⟩ := p.zmem _ ht
  exact div_pos (mul_pos (p.speed_pos ht) (by nlinarith only [h,h'])) (by norm_num)

theorem negative_damping (ht : t ∈ Ioo 0 r) : HasDerivAt p.U (-p.damping t) t := by
  exact (p.Ud' ht).congr_deriv (by unfold damping; ring)

theorem speed_deriv (ht : t ∈ Ioo 0 r) : HasDerivAt p.speed (p.W (p.U t)) t := by
  apply ((p.pd _ ht).add (p.nd _ ht)).congr_deriv
  have hh : p.p t+p.n t ≠ 0 := (p.speed_pos (Ioo_subset_Ioc_self ht)).ne'
  field_simp
  ring

theorem logRatio_d (ht : t ∈ Ioo 0 r) :
    HasDerivAt p.logRatio (1-p.W (p.U t)*((p.p t-p.n t)/(p.p t*p.n t))) t := by
  obtain ⟨h,h'⟩ := p.speeds _ (Ioo_subset_Ioc_self ht)
  have hv := h.trans h'
  apply (((p.pd _ ht).div (p.nd _ ht) h.ne').log (div_pos hv h).ne').congr_deriv
  simp only [Pi.div_apply]
  field_simp
  ring

theorem logRatio_lt (ht : t ∈ Ioc 0 r) (hh : p.logRatio t < q.logRatio t) : p.z t < q.z t := by
  have hp := p.ppos ht
  have hq := q.ppos ht
  have hn := (p.speeds _ ht).1
  have hm := (q.speeds _ ht).1
  unfold logRatio at hh
  rw [Real.log_lt_log_iff (div_pos hp hn) (div_pos hq hm),div_lt_div_iff₀ hn hm] at hh
  rw [p.ratio _ ht,q.ratio _ ht,div_lt_div_iff₀ (add_pos hp hn) (add_pos hq hm)]
  linarith only [hh]

structure Joined : Prop where
  pos : 0 < r
  plus : p.p r = q.p r
  minus : p.n r = q.n r
  negative : ∀ᶠ t in 𝓝[<] r, p.W (p.U t) ≤ 0
  positive : ∀ x ∈ Ioc 0 (q.U 0), 0 < q.W x
  stays : ∀ x ∈ Ioo 0 (p.U 0), 0 < p.W x → ∀ y ∈ Ioc x (p.U 0), 0 < p.W y

variable {p q}
theorem Joined.end_eq (h : p.Joined q) : p.z r = q.z r := by
  rw [p.ratio _ ⟨h.pos,le_rfl⟩,q.ratio _ ⟨h.pos,le_rfl⟩,h.plus,h.minus]

theorem Joined.near (h : p.Joined q) : ∀ᶠ t in 𝓝[<] r, p.z t < q.z t ∧ q.speed t < p.speed t := by
  obtain ⟨u,hu,hs⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp h.negative
  filter_upwards [Ioo_mem_nhdsLT (max_lt h.pos hu)] with t ht
  have ht' : t ∈ Ioo 0 r := ⟨(le_max_left _ _).trans_lt ht.1,ht.2⟩
  have hsub : Icc t r ⊆ Icc 0 r := Icc_subset_Icc_left ht'.1.le
  have hc (v : Wave r) : ContinuousOn v.logRatio (Icc t r) := by
    have hv : ∀ x ∈ Icc t r, 0 < v.n x ∧ 0 < v.p x := by
      intro x hx
      obtain ⟨h₁,h₂⟩ := v.speeds _ ⟨ht'.1.trans_le hx.1,hx.2⟩
      exact ⟨h₁,h₁.trans h₂⟩
    exact ((v.pc.mono hsub).div (v.nc.mono hsub) (fun x hx => (hv x hx).1.ne')).log
      (fun x hx => (div_pos (hv x hx).2 (hv x hx).1).ne')
  have hm (x : ℝ) (hx : x ∈ Ioo t r) : p.W (p.U x) ≤ 0 ∧ 0 < q.W (q.U x) :=
    ⟨hs ⟨((le_max_right _ _).trans_lt ht.1).trans hx.1,hx.2⟩,
      h.positive _ (Ioo_subset_Ioc_self (q.Umem ⟨ht'.1.trans hx.1,hx.2⟩))⟩
  constructor
  · apply p.logRatio_lt q (Ioo_subset_Ioc_self ht')
    have he := Excursion.rises (f := p.logRatio-q.logRatio) ht.2 ((hc p).sub (hc q)) (by
      intro x hx
      have hx' : x ∈ Ioo 0 r := ⟨ht'.1.trans hx.1,hx.2⟩
      rw [((p.logRatio_d hx').sub (q.logRatio_d hx')).deriv]
      have hv (v : Wave r) : 0 < (v.p x-v.n x)/(v.p x*v.n x) := by
        obtain ⟨h₁,h₂⟩ := v.speeds _ (Ioo_subset_Ioc_self hx')
        exact div_pos (sub_pos.mpr h₂) (mul_pos (h₁.trans h₂) h₁)
      linarith only [mul_pos (hm _ hx).2 (hv q),
        mul_nonpos_of_nonpos_of_nonneg (hm _ hx).1 (hv p).le])
    have hh : p.logRatio r = q.logRatio r := by rw [logRatio,logRatio,h.plus,h.minus]
    simp only [Pi.sub_apply,hh,sub_self,sub_neg] at he
    exact he
  have he := Excursion.rises (f := q.speed-p.speed) ht.2
    (((q.pc.add q.nc).sub (p.pc.add p.nc)).mono hsub) (by
      intro x hx
      have hx' : x ∈ Ioo 0 r := ⟨ht'.1.trans hx.1,hx.2⟩
      rw [((q.speed_deriv hx').sub (p.speed_deriv hx')).deriv]
      exact sub_pos.mpr ((hm _ hx).1.trans_lt (hm _ hx).2))
  have hh : p.speed r = q.speed r := by rw [speed,speed,h.plus,h.minus]
  simpa only [Pi.sub_apply,hh,sub_self,sub_neg] using he

theorem last_zero {f : ℝ → ℝ} (hc₀ : ContinuousOn f (Icc l r)) (hl : l < r)
    (he : ∀ᶠ t in 𝓝[<] r, 0 < f t) (hn : f l ≤ 0) :
    ∃ u ∈ Ico l r, f u = 0 ∧ ∀ s ∈ Ioo u r, 0 < f s := by
  obtain ⟨x,hx,hx'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp he
  obtain ⟨t,ht,htr⟩ := exists_between (max_lt hl hx)
  have hlt := (le_max_left l x).trans_lt ht
  have hxt := (le_max_right l x).trans_lt ht
  have hc : ContinuousOn f (Icc l t) := hc₀.mono (Icc_subset_Icc_right htr.le)
  have hp : 0 < f t := hx' ⟨hxt,htr⟩
  let S := Icc l t ∩ f ⁻¹' Iic 0
  have hs : IsCompact S := hc.lowerSemicontinuousOn.isCompact_inter_preimage_Iic isCompact_Icc 0
  obtain ⟨u,hu,hm⟩ := hs.exists_isGreatest (show S.Nonempty from ⟨l,⟨le_rfl,hlt.le⟩,hn⟩)
  have heq : f u = 0 := by
    obtain ⟨a,ha,hz⟩ := intermediate_value_Icc hu.1.2
      (hc.mono (Icc_subset_Icc_left hu.1.1)) ⟨hu.2,hp.le⟩
    have ha' : a ≤ u := hm ⟨⟨hu.1.1.trans ha.1,ha.2⟩,hz.le⟩
    rw [le_antisymm ha' ha.1] at hz
    exact hz
  refine ⟨u,⟨hu.1.1,hu.1.2.trans_lt htr⟩,heq,?_⟩
  intro s hset
  rcases le_or_gt s t with hst|hts
  · by_contra! hs
    exact hset.1.not_ge (hm ⟨⟨hu.1.1.trans hset.1.le,hst⟩,hs⟩)
  · exact hx' ⟨hxt.trans hts,hset.2⟩
variable {ν : ℝ}

structure Last (p q : Wave r) (l ν : ℝ) : Prop extends p.Joined q where
  mem : l ∈ Ioo 0 r
  nu : 0 < ν
  join : p.z l = q.z l
  scale : p.speed l = ν*q.speed l
  gap : ∀ t ∈ Ioo l r, p.z t < q.z t

theorem Joined.last (h : p.Joined q) (ht : t ∈ Ioo 0 r) (he : q.z t ≤ p.z t) :
    ∃ l ν, p.Last q l ν := by
  obtain ⟨l,hl,hz,hg⟩ := last_zero ((q.zc.sub p.zc).mono (Icc_subset_Icc_left ht.1.le)) ht.2
    (h.near.mono (fun _ h => sub_pos.mpr h.1)) (sub_nonpos.mpr he)
  have hl' : l ∈ Ioo 0 r := ⟨ht.1.trans_le hl.1,hl.2⟩
  have hq := q.speed_pos (Ioo_subset_Ioc_self hl')
  exact ⟨l,p.speed l/q.speed l,h,hl',div_pos (p.speed_pos (Ioo_subset_Ioc_self hl')) hq,
    (sub_eq_zero.mp hz).symm,(div_mul_cancel₀ _ hq.ne').symm,fun x hx => sub_pos.mp (hg _ hx)⟩

theorem smaller (p : Wave r) (ht : t ∈ Ioc 0 r) :
    2*p.n t = p.speed t*(1-p.z t) := by
  rw [p.ratio _ ht]
  have := p.speed_pos ht
  unfold speed at *
  field_simp
  ring

theorem both (ht : t ∈ Ioc 0 r) (hs : ν*q.speed t < p.speed t) (hz : p.z t ≤ q.z t) :
    ν*q.n t < p.n t ∧ ν*q.damping t < p.damping t := by
  have hp := p.zmem _ ht
  have hq := q.zmem _ ht
  have h₁ := mul_lt_mul hs (sub_le_sub_left hz 1) (sub_pos.mpr hq.2) (p.speed_pos ht).le
  have h₂ := mul_lt_mul hs (sub_le_sub_left ((sq_le_sq₀ hp.1.le hq.1.le).mpr hz) 1)
    (show 0 < 1-q.z t^2 by nlinarith only [hq.1,hq.2]) (p.speed_pos ht).le
  constructor
  · linarith only [h₁,p.smaller ht,congrArg (fun x => ν*x) (q.smaller ht)]
  unfold damping
  linarith only [h₂]

namespace Last
variable (h : p.Last q l ν)
include h

theorem greater (ht : t ∈ Ioc l r) : ν*q.speed t < p.speed t := by
  have hl := Ioo_subset_Ioc_self h.mem
  have hr : t ∈ Ioc 0 r := ⟨h.mem.1.trans ht.1,ht.2⟩
  have he : p.loss l = ν^2*q.loss l := by rw [p.lost hl,q.lost hl,h.scale,h.join];ring
  have ho := p.loss_anti q h.mem.1 le_rfl h.gap (left_mem_Icc.mpr h.mem.2.le) (Ioc_subset_Icc_self ht) ht.1
  change q.loss t/p.loss t < q.loss l/p.loss l at ho
  rw [div_lt_div_iff₀ (p.loss_pos hr) (p.loss_pos hl),he] at ho
  have hh : ν^2*q.loss t < p.loss t :=
    (mul_lt_mul_iff_left₀ (q.loss_pos hl)).mp (by linarith only [ho])
  have hz : p.z t ≤ q.z t := by
    rcases ht.2.eq_or_lt with rfl | hb
    · exact h.toJoined.end_eq.le
    exact (h.gap _ ⟨ht.1,hb⟩).le
  rw [p.lost hr,q.lost hr] at hh
  apply (sq_lt_sq₀ (mul_pos h.nu (q.speed_pos hr)).le (p.speed_pos hr).le).mp
  apply (mul_lt_mul_iff_left₀ (p.zmem _ hr).1).mp
  linarith only [hh,mul_le_mul_of_nonneg_left hz (sq_nonneg (ν*q.speed t))]

theorem nu_lt : ν < 1 := by
  have he := h.greater ⟨h.mem.2,le_rfl⟩
  have hh : p.speed r = q.speed r := by rw [speed,speed,h.plus,h.minus]
  rw [hh] at he
  exact (mul_lt_mul_iff_left₀ (q.speed_pos ⟨h.pos,le_rfl⟩)).mp (by simpa using he)

theorem force : ν*q.W (q.U l) ≤ p.W (p.U l) := by
  have hv : q.speed l = ν⁻¹*p.speed l := by rw [h.scale,inv_mul_cancel_left₀ h.nu.ne']
  have ha := p.toCurve.left_order q.toCurve h.mem le_rfl h.join.symm h.gap
  have he := p.force_le q h.mem h.join.symm hv (inv_pos.mpr h.nu) ha
  rwa [←div_eq_inv_mul,le_div_iff₀ h.nu,mul_comm] at he

theorem positive_after {y : ℝ} (hy : y ∈ Icc (p.U l) (p.U 0)) : 0 < p.W y := by
  have h₁ := (mul_pos h.nu (h.positive _ (Ioo_subset_Ioc_self (q.Umem h.mem)))).trans_le h.force
  rcases hy.1.eq_or_lt with rfl | hl
  · exact h₁
  exact h.stays _ (p.Umem h.mem) h₁ y ⟨hl,hy.2⟩

theorem rates (ht : t ∈ Ioo l r) : ν*q.n t < p.n t ∧ ν*q.damping t < p.damping t :=
  both ⟨h.mem.1.trans ht.1,ht.2.le⟩ (h.greater (Ioo_subset_Ioc_self ht)) (h.gap _ ht).le

theorem line : StrictAntiOn (fun t => p.U t-ν*q.U t) (Icc l r) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    ((p.Uc.sub (continuousOn_const.mul q.Uc)).mono (Icc_subset_Icc_left h.mem.1.le))
  rw [interior_Icc]
  intro t ht
  have ht' : t ∈ Ioo 0 r := ⟨h.mem.1.trans ht.1,ht.2⟩
  change deriv (p.U-(fun t => ν*q.U t)) t < 0
  rw [((p.negative_damping ht').sub ((q.negative_damping ht').const_mul ν)).deriv]
  linarith only [(h.rates ht).2]

theorem offset : 0 < p.U l-ν*q.U l := by
  have he := h.line (left_mem_Icc.mpr h.mem.2.le) (right_mem_Icc.mpr h.mem.2.le) h.mem.2
  simpa only [p.zero,q.zero,mul_zero,sub_self] using he

end Last

theorem Last.sample (h : p.Last q l ν) :
    ∃ t ∈ Ioo l r, q.U t < p.U t ∧ q.W (q.U t) < p.W (p.U t) := by
  have hl := h.mem
  have hinit : p.speed l ≤ q.speed l := by
    rw [h.scale]
    exact (mul_le_of_le_one_left (q.speed_pos (Ioo_subset_Ioc_self hl)).le h.nu_lt.le)
  let f := p.speed-q.speed
  have hc : ContinuousOn f (Icc l r) :=
    (((p.pc.add p.nc).sub (q.pc.add q.nc)).mono (Icc_subset_Icc_left hl.1.le))
  obtain ⟨u,hu,hz,hg⟩ := last_zero hc hl.2
    (h.toJoined.near.mono (fun _ h => sub_pos.mpr h.2)) (sub_nonpos.mpr hinit)
  have hs : StrictAntiOn (p.U-q.U) (Icc u r) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      ((p.Uc.sub q.Uc).mono (Icc_subset_Icc_left (hl.1.le.trans hu.1)))
    rw [interior_Icc]
    intro t ht
    have ht' : t ∈ Ioo l r := ⟨hu.1.trans_lt ht.1,ht.2⟩
    have ht'' : t ∈ Ioo 0 r := ⟨hl.1.trans ht'.1,ht.2⟩
    have hv : 1*q.speed t < p.speed t := by rw [one_mul];exact sub_pos.mp (hg t ht)
    have hh := both (Ioo_subset_Ioc_self ht'') hv (h.gap t ht').le
    change deriv (p.U-q.U) t < 0
    rw [((p.negative_damping ht'').sub (q.negative_damping ht'')).deriv]
    linarith only [hh.2]
  obtain ⟨v,huv,hvr⟩ := exists_between hu.2
  let g := fun t => p.W (p.U t)-q.W (q.U t)
  have hd (t : ℝ) (ht : t ∈ Ioo u v) : HasDerivAt f (g t) t := by
    have ht' : t ∈ Ioo 0 r := ⟨hl.1.trans (hu.1.trans_lt ht.1),ht.2.trans hvr⟩
    exact (p.speed_deriv ht').sub (q.speed_deriv ht')
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f g huv (hc.mono (Icc_subset_Icc hu.1 hvr.le)) hd
  have htr := ht.2.trans hvr
  have hv := hs ⟨ht.1.le,htr.le⟩ (right_mem_Icc.mpr hu.2.le) htr
  simp only [Pi.sub_apply,p.zero,q.zero,sub_self,sub_pos] at hv
  have he' : 0 < g t := by rw [he,hz,sub_zero]; exact div_pos (hg v ⟨huv,hvr⟩) (sub_pos.mpr huv)
  exact ⟨t,⟨hu.1.trans_lt ht.1,htr⟩,hv,sub_pos.mp he'⟩

structure Primitive (v : Wave r) (K : ℝ → ℝ) : Prop where
  zero : K 0 = 0
  cont : ContinuousOn K (Icc 0 (v.U 0))
  diff : ∀ x ∈ Ioo 0 (v.U 0), HasDerivAt K (v.W x) x

def work (v : Wave r) (K : ℝ → ℝ) (t : ℝ) := K (v.U t)+v.n t^2/2

variable {K L : ℝ → ℝ}

theorem Primitive.work_c (h : p.Primitive K) : ContinuousOn (p.work K) (Icc 0 r) := by
  have hm : MapsTo p.U (Icc 0 r) (Icc 0 (p.U 0)) := by
    intro t ht
    have hv := ht.1.trans ht.2
    exact ⟨p.zero ▸ p.falling.antitoneOn ht (right_mem_Icc.mpr hv) ht.2,
      p.falling.antitoneOn (left_mem_Icc.mpr hv) ht ht.1⟩
  exact (h.cont.comp p.Uc hm).add ((p.nc.pow 2).div_const 2)

theorem Primitive.work_d (h : p.Primitive K) (ht : t ∈ Ioo 0 r) :
    HasDerivAt (p.work K) (-p.n t*p.damping t) t := by
  apply (((h.diff _ (p.Umem ht)).comp t (p.Ud _ ht)).add (((p.nd _ ht).pow 2).div_const 2)).congr_deriv
  have he := (p.Ud _ ht).unique (p.negative_damping ht)
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  linear_combination p.n t*he

theorem Last.potential (h : p.Last q l ν) (hK : p.Primitive K) (hL : q.Primitive L) :
    ν^2*L (q.U l) < K (p.U l) := by
  have hs : StrictAntiOn (fun t => p.work K t-ν^2*q.work L t) (Icc l r) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      ((hK.work_c.sub (continuousOn_const.mul hL.work_c)).mono (Icc_subset_Icc_left h.mem.1.le))
    rw [interior_Icc]
    intro t ht
    have ht' : t ∈ Ioo 0 r := ⟨h.mem.1.trans ht.1,ht.2⟩
    change deriv (p.work K-(fun t => ν^2*q.work L t)) t < 0
    rw [((hK.work_d ht').sub ((hL.work_d ht').const_mul (ν^2))).deriv]
    obtain ⟨hn,hd⟩ := h.rates ht
    have he := mul_lt_mul hn hd.le (mul_pos h.nu (q.damping_pos (Ioo_subset_Ioc_self ht')))
      (p.speeds _ (Ioo_subset_Ioc_self ht')).1.le
    linarith only [he]
  have ht := hs (left_mem_Icc.mpr h.mem.2.le) (right_mem_Icc.mpr h.mem.2.le) h.mem.2
  have hn := (q.match_speed p (Ioo_subset_Ioc_self h.mem) h.join h.scale).2
  dsimp only [work] at ht
  rw [p.zero,q.zero,hK.zero,hL.zero,h.minus,hn] at ht
  have hν : ν^2 ≤ 1 := by nlinarith only [h.nu,h.nu_lt]
  linarith only [ht,mul_le_mul_of_nonneg_right hν (sq_nonneg (q.n r))]

end FourCycles.Response.Order.Wave
