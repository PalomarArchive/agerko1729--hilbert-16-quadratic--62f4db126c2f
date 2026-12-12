module

public import FourCycles.ComparisonProfiles

@[expose] public section

/-!
# Exclusion of affine fits at a contact

The exterior input falls strictly, so comparison with a constant
input has at most one switch. After the common interior and
exterior contact, compare a candidate affine profile all the
way to the terminal time.
-/

namespace FourCycles.Response.Order

open Set Filter
open scoped Topology

noncomputable section

variable {r t : ℝ}

namespace Curve

theorem identical {p q : Curve r} (ht : t ∈ Ioo 0 r) (h : p.z =ᶠ[𝓝 t] q.z) :
    p.input t = q.input t := by
  have hh : p.a =ᶠ[𝓝 t] q.a := by
    filter_upwards [isOpen_Ioo.mem_nhds ht,h,h.eventually_nhds] with s hs he hh
    have hx : p.x =ᶠ[𝓝 s] q.x := (show p.z =ᶠ[𝓝 s] q.z from hh).mono fun _ h => congrArg X h
    have hd := (p.xd hs).unique ((q.xd hs).congr_of_eventuallyEq hx)
    rw [he] at hd
    exact add_left_cancel hd
  have hd := (p.ad ht).unique ((q.ad ht).congr_of_eventuallyEq hh)
  rw [hh.eq_of_nhds,h.eq_of_nhds] at hd
  linarith only [hd]

end Curve

namespace Profile

variable {p q : Profile r}

private theorem rises {f : ℝ → ℝ} {d : ℝ} (hd : HasDerivAt f d t) (hp : 0 < d) :
    ∀ᶠ s in 𝓝[>] t, f t < f s := by
  have hh := eventually_nhdsWithin_sign_eq_of_deriv_pos (f := fun s => f s-f t)
    ((hd.sub_const (f t)).deriv.symm ▸ hp) (by simp)
  filter_upwards [self_mem_nhdsWithin,hh.filter_mono nhdsWithin_le_nhds] with s hs he
  rw [sign_pos (sub_pos.mpr (show t < s from hs)),sign_eq_one_iff] at he
  exact sub_pos.mp he

theorem Test.T_le (h : Test p q) (hz : q.z r = p.z r) (hT : q.T r = p.T r)
    (ht : t ∈ Ioc 0 r) : q.T t ≤ p.T t := by
  have hp := below h.low
  by_contra! hn
  have hi : ∃ u ∈ Ioo 0 t, q.z u < p.z u := by
    by_contra! he
    exact hn.not_ge ((Varying.Barrier.compare p.toVarying q.toVarying
      (hp.barrier p.toVarying) ht he).1)
  obtain ⟨u,hu,hi⟩ := hi
  let f := q.T-p.T
  have hc : ContinuousOn f (Icc t r) :=
    (q.Tcont.sub p.Tcont).mono (fun _ he => ⟨ht.1.trans_le he.1,he.2⟩)
  obtain ⟨a,ha,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht.2) hc
  have hf : 0 < f a := (sub_pos.mpr hn).trans_le (hmax (left_mem_Icc.mpr ht.2))
  have he : a < r := ha.2.lt_of_ne (by intro e; simp [f,e,hT] at hf)
  have ha' : a ∈ Ioo 0 r := ⟨ht.1.trans_le ha.1,he⟩
  have hv := Ioo_subset_Ioc_self ha'
  have hj : q.z a ≤ p.z a := by
    by_contra! hgt
    exact hi.not_gt (h.earlier hu.1 (hu.2.trans_le ha.1) he le_rfl le_rfl hz.le hgt)
  have horder := (p.toVarying.of_above_star hv (hp.T_le p.toVarying hv)).antitoneOn
    (q.zmem a hv) (p.zmem a hv) hj
  have hd : 0 < q.toVarying.difference p.toVarying a := by
    have hh : 0 < (q.T a-p.T a)/(2*q.z a) := div_pos hf (mul_pos zero_lt_two (q.zmem _ hv).1)
    change 0 < velocity a (q.T a) (q.z a)-velocity a (p.T a) (p.z a)
    change velocity a (p.T a) (p.z a) ≤ velocity a (p.T a) (q.z a) at horder
    unfold velocity at *
    rw [sub_div] at hh
    linarith only [hh,horder]
  have h' := rises (q.toVarying.gap_deriv p.toVarying ha') hd
  obtain ⟨x,hx,hv⟩ := (h'.and (show ∀ᶠ x in 𝓝[>] a, x ∈ Ioc a r from Ioc_mem_nhdsGT he)).exists
  exact hx.not_ge (hmax ⟨ha.1.trans hv.1.le,hv.2⟩)

theorem Outer.anti (h : p.Outer) : StrictAntiOn p.input (Ioo 0 r) := by
  intro a ha b hb hab
  rw [p.value _ ha,p.value _ hb]
  exact h.increases (Ioo_subset_Ioc_self (p.toWave.Umem hb)) (Ioo_subset_Ioc_self (p.toWave.Umem ha))
    (p.toWave.falling (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb) hab)

theorem Parabola.constant {L : ℝ} (h : q.Parabola L 0) (ht : t ∈ Ioo 0 r) : q.input t = L := by
  rw [q.value _ ht,h.slope _ (Ioo_subset_Ioc_self (q.toWave.Umem ht)),zero_mul,add_zero]

theorem Outer.different {L : ℝ} (h : p.Outer) (hc : q.Parabola L 0) (ht : t ∈ Ioc 0 r) :
    ∃ x ∈ Ioo 0 t, q.z x ≠ p.z x := by
  by_contra! he
  have hd (u : ℝ) (hu : u ∈ Ioo 0 t) : p.input u = L := by
    have hr := Ioo_subset_Ioo_right ht.2 hu
    rw [←hc.constant hr]
    exact (Curve.identical hr ((show ∀ᶠ v in 𝓝 u, v ∈ Ioo 0 t from isOpen_Ioo.mem_nhds hu).mono
      fun v hv => he v hv)).symm
  obtain ⟨x,hx,hxt⟩ := exists_between ht.1
  obtain ⟨y,hxy,hyt⟩ := exists_between hxt
  have hh := h.anti ⟨hx,hxt.trans_le ht.2⟩ ⟨hx.trans hxy,hyt.trans_le ht.2⟩ hxy
  rw [hd y ⟨hx.trans hxy,hyt⟩,hd x ⟨hx,hxt⟩] at hh
  exact (lt_irrefl _ hh)

theorem Outer.affine {L : ℝ} (h : p.Outer) (hc : q.Parabola L 0) (ht : t ∈ Ioc 0 r)
    (hT : q.T t ≤ p.T t) {b} (hb : b ∈ Icc t r) : p.z b < q.z b := by
  have hswitch : q.toCurve.Upward p.toCurve := by
    intro a b ha hab hb he
    have ha' : a ∈ Ioo 0 r := ⟨ha,hab.trans hb⟩
    have hb' : b ∈ Ioo 0 r := ⟨ha.trans hab,hb⟩
    rw [hc.constant ha'] at he
    rw [hc.constant hb']
    exact ((h.anti ha' hb' hab).trans he).le
  by_contra! hn
  have hi := q.toCurve.before_switch p.toCurve hswitch ⟨ht.1.trans_le hb.1,hb.2⟩ hn
  have hz (s : ℝ) (hs : s ∈ Ioo 0 t) : q.z s ≤ p.z s := hi s ⟨hs.1,hs.2.le.trans hb.1⟩
  obtain ⟨x,hx,he⟩ := h.different hc ht
  exact hT.not_gt ((Varying.Barrier.compare q.toVarying p.toVarying
    ((below hc.bounded).barrier q.toVarying) ht hz).2 ⟨x,hx,(hz x hx).lt_of_ne he⟩)

theorem not_affine {K θ L : ℝ} {c : Profile r} (he : p.Outer) (hi : q.Inner K θ)
    (g : Wave.Guide q.toWave K) (hc : c.Parabola L 0) (hz : q.z r = p.z r) (hT : q.T r = p.T r)
    (ht : t ∈ Ioc 0 r) :
    (c.z t ≠ p.z t ∨ c.T t ≠ p.T t) ∧ (c.z t ≠ q.z t ∨ c.T t ≠ q.T t) := by
  constructor
  · by_contra! h
    exact (he.affine hc ht h.2.le ⟨le_rfl,ht.2⟩).ne' h.1
  by_contra! h
  have horder := (pair_test he hi g).T_le hz hT ht
  have hend : q.z r < c.z r := hz.trans_lt (he.affine hc ht (h.2.le.trans horder) ⟨ht.2,le_rfl⟩)
  have ho : t ∈ Ioo 0 r := ⟨ht.1,ht.2.lt_of_ne (by rintro rfl;exact hend.ne' h.1)⟩
  have ha := inner_test hc hi g
  have hd := ha.direction ho ho.2 h.1.symm h.2.le
  have hh := ((q.zd _ ho).differentiableAt.hasDerivAt).sub ((c.zd _ ho).differentiableAt.hasDerivAt)
  obtain ⟨u,hu,hgap⟩ := ((show ∀ᶠ u in 𝓝[>] t, u ∈ Ioo t r from Ioo_mem_nhdsGT ho.2).and
    (rises hh (sub_pos.mpr hd))).exists
  have hx : c.z u < q.z u := by
    change q.z t-c.z t < q.z u-c.z u at hgap
    linarith only [hgap,h.1]
  exact (ha.earlier ht.1 hu.1 hu.2 le_rfl le_rfl hend.le hx).ne h.1

end Profile

end
end FourCycles.Response.Order
