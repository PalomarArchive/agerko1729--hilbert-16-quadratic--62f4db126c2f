module

public import FourCycles.CubicShape

@[expose] public section

/-!
# Testing a restricted component with the exterior itself

At equal terminal asymmetries the exterior supplies the lower
reference on the last height strip. Its input need not be constant.
-/

noncomputable section
namespace FourCycles.Response.Order

open Set Filter
open scoped Topology

variable {r l b t : ℝ} (p q : Curve r)

theorem Curve.same_input (ht : t ∈ Ioo 0 r) (he : p.z =ᶠ[𝓝 t] q.z) :
    p.input t = q.input t := by
  have hx : p.x =ᶠ[𝓝 t] q.x := he.mono (fun _ h => congrArg X h)
  have ha : p.a =ᶠ[𝓝 t] q.a := by
    filter_upwards [he,hx.deriv,isOpen_Ioo.mem_nhds ht] with s h hs hs'
    rw [(p.xd hs').deriv,(q.xd hs').deriv,h] at hs
    linarith only [hs]
  have hu := ha.deriv_eq
  rw [(p.ad ht).deriv,(q.ad ht).deriv,he.eq_of_nhds,ha.eq_of_nhds] at hu
  linarith only [hu]

theorem Curve.distinct (hl : 0 ≤ l) (hb : b ≤ r)
    (he : ∃ t ∈ Ioo l b, p.input t ≠ q.input t) : ∃ t ∈ Ioo l b, p.z t ≠ q.z t := by
  by_contra! hn
  obtain ⟨t, ht, h⟩ := he
  exact h (p.same_input q ⟨hl.trans_lt ht.1,ht.2.trans_le hb⟩
    ((show ∀ᶠ s in 𝓝 t, s ∈ Ioo l b from isOpen_Ioo.mem_nhds ht).mono hn))

theorem Curve.strong_forward (hl : 0 ≤ l) (hb : b ∈ Ioc l r)
    (hs : 0 < l → p.Below q l)
    (hi : ∀ t ∈ Ioo l b, p.input t ≤ q.input t)
    (hne : ∃ t ∈ Ioo l b, p.input t ≠ q.input t) : p.z b < q.z b := by
  have h (t : ℝ) (ht : t ∈ Ioo l b) : p.Below q t :=
    p.forward q hl ⟨ht.1,ht.2.trans_le hb.2⟩ hs
      (fun x hx => hi x ⟨hx.1,hx.2.trans_lt ht.2⟩)
  obtain ⟨t,ht,he⟩ := p.distinct q hl hb.2 hne
  exact p.terminal_lt q (hl.trans_lt ht.1) ⟨ht.2.le,hb.2⟩
    ((h t ht).1.lt_of_ne he) (fun x hx => h x ⟨ht.1.trans hx.1,hx.2⟩)

theorem Curve.strict_forward (hl : 0 ≤ l) (hb : b ∈ Ioc l r)
    (hs : 0 < l → p.Below q l)
    (hi : ∀ t ∈ Ioo l b, p.input t < q.input t) : p.z b < q.z b := by
  obtain ⟨t,ht,ht'⟩ := exists_between hb.1
  exact p.strong_forward q hl hb hs (fun x hx => (hi x hx).le)
    ⟨t,⟨ht,ht'⟩,(hi t ⟨ht,ht'⟩).ne⟩

namespace Wave.Region

variable {p q : Wave r} {K μ : ℝ} (h : Region p q K)

/-- The input is above a fixed floor on the last strip. At an
entry to a strict component in that strip the tested profile
lies strictly below the floor. -/
structure Floor (p q : Wave r) (K μ : ℝ) : Prop where
  floor : ∀ t ∈ Ioo 0 r, q.U t ≤ K → μ ≤ q.input t
  at_cut : ∀ t ∈ Ioo 0 r, q.U t = K → q.input t = μ
  lower : ∀ t ∈ Ioo 0 r, q.z t = p.z t → p.toCurve.a t ≤ q.toCurve.a t → q.U t ≤ K → p.input t < μ

variable (g : Floor p q K μ)
include h g in
private theorem sample_at_floor (hl : l ∈ Ioo 0 b) (hb : b ≤ r)
    (he : q.z l = p.z l) (hz : ∀ s ∈ Ioo l b, p.z s < q.z s) (hf : q.z b ≤ p.z b) :
    ∃ t ∈ Ioo l b, K ≤ q.U t ∧ q.input t < p.input t := by
  obtain ⟨s,hs,hh⟩ := p.toCurve.negative_sample q.toCurve hl hb he hz hf
  rcases le_or_gt K (q.U s) with hk | hk
  · exact ⟨s,hs,hk,hh⟩
  have ht : s ∈ Ioo 0 r := ⟨hl.1.trans hs.1,hs.2.trans_le hb⟩
  have hu : l ∈ Ioo 0 r := ⟨hl.1,hl.2.trans_le hb⟩
  have hm := (g.floor _ ht hk.le).trans_lt hh
  have hstart : K < q.U l := by
    by_contra! hn
    have hv := g.lower _ hu he (p.toCurve.left_order q.toCurve hl hb he hz) hn
    exact hv.not_ge ((hm.trans_le (h.input_anti hu ht hs.1.le)).le)
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc' hs.1.le
    (q.Uc.mono (Icc_subset_Icc hl.1.le ht.2.le)) ⟨hk.le,hstart.le⟩
  have hx' : x ∈ Ioo l b := ⟨hx.1.lt_of_ne (by rintro rfl;exact hstart.ne' he),hx.2.trans_lt hs.2⟩
  have hr : x ∈ Ioo 0 r := ⟨hl.1.trans hx'.1,hx'.2.trans_le hb⟩
  refine ⟨x,hx',he.ge,?_⟩
  rw [g.at_cut x hr he]
  exact hm.trans_le (h.input_anti hr ht hx.2)

include h g in
private theorem component_at_floor (hl : l ∈ Ioo 0 b) (hb : b ≤ r)
    (he : q.z l = p.z l) (hz : ∀ s ∈ Ioo l b, p.z s < q.z s) (hf : q.z b ≤ p.z b) : False := by
  have ht : l ∈ Ioo 0 r := ⟨hl.1,hl.2.trans_le hb⟩
  have hu := Ioo_subset_Ioc_self ht
  let ν := q.speed l / p.speed l
  have hν : 0 < ν := div_pos (q.speed_pos hu) (p.speed_pos hu)
  have hv : q.speed l = ν*p.speed l := (div_mul_cancel₀ _ (p.speed_pos hu).ne').symm
  obtain ⟨s,hs,hK,hgap⟩ := h.sample_at_floor g hl hb he hz hf
  have hi : s ∈ Ioo 0 r := ⟨hl.1.trans hs.1,hs.2.trans_le hb⟩
  rw [p.value _ hi,q.value _ hi] at hgap
  let u := q.U s-q.U l
  have hu₀ : u < 0 := sub_neg.mpr (q.falling (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hi) hs.1)
  have ha : p.U s < p.U l+u/ν := p.aligned q hl.1 hb hν hv he hz hs
  have hh : p.U l+u/ν ∈ Ioc 0 (p.U 0) :=
    ⟨(p.Umem hi).1.trans ha,by linarith only [(p.Umem ht).2,div_neg_of_neg_of_pos hu₀ hν]⟩
  have heq : q.U l+u = q.U s := by unfold u; ring
  have hneg := hgap.trans_le (h.mono (Ioo_subset_Ioc_self (p.Umem hi)) hh ha.le)
  exact h.exclude ht he (p.toCurve.left_order q.toCurve hl hb he hz) hν hv hu₀.le
    (heq.symm ▸ (q.Umem hi).1) (heq.symm ▸ hK) hh.1 (heq.symm ▸ hneg.le)

include h g in
theorem order_at_floor : NoComponent p q :=
  fun _ _ hl hb he hz hf => h.component_at_floor g hl hb he hz hf

end Wave.Region
end FourCycles.Response.Order

namespace FourCycles.Cubic.Ordinary

open Set Filter Response.Order ModelFlight
open scoped Topology

variable {r γ K d t z T : ℝ} {p q : Profile r} {m : Datum t z T}

theorem Exterior.input (e : Exterior p.toWave γ) (ht : t ∈ Ioo 0 r) : p.input t < γ := by
  rw [p.value _ ht]; exact e.below _ (Ioo_subset_Ioc_self (p.toWave.Umem ht))

theorem Exterior.decreasing (e : Exterior p.toWave γ) : StrictAntiOn p.input (Ioo 0 r) := by
  intro s hs t ht hst
  rw [p.value _ hs,p.value _ ht]
  exact e.mono (Ioo_subset_Ioc_self (p.toWave.Umem ht)) (Ioo_subset_Ioc_self (p.toWave.Umem hs))
    (p.toWave.falling (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht) hst)

theorem Interior.input (u : Interior q.toWave γ K d) (ht : t ∈ Ioo 0 r) (hk : q.U t ≤ K) :
    γ ≤ q.input t := by
  rw [q.value _ ht]; exact u.floor _ (Ioo_subset_Ioc_self (q.toWave.Umem ht)) hk

theorem Interior.last (u : Interior q.toWave γ K d) (e : Exterior p.toWave γ)
    (he : q.z r ≤ p.z r) (ht : t ∈ Ioo 0 r) (hk : q.U t ≤ K) :
    ¬ p.toCurve.Below q.toCurve t := by
  intro hn
  apply he.not_gt (p.toCurve.strict_forward q.toCurve ht.1.le ⟨ht.2,le_rfl⟩ (fun _ => hn) ?_)
  intro s hs
  have hi : s ∈ Ioo 0 r := ⟨ht.1.trans hs.1,hs.2⟩
  exact (e.input hi).trans_le (u.input hi
    ((q.toWave.falling (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hi) hs.1).le.trans hk))

theorem Interior.model_order (u : Interior q.toWave γ K d) (e : Exterior p.toWave γ)
    (he : q.z r ≤ p.z r) (ht : t ∈ Ioc 0 r) (hm : 0 < m.poly.defect) :
    m.wave.NoComponent (q.take ht).toWave := by
  have h := u.region ht hm
  apply h.order_at_floor (μ := γ)
  refine ⟨?_,?_,?_⟩
  · intro s hs hk
    exact u.input ⟨hs.1,hs.2.trans_le ht.2⟩ ((sub_le_sub_iff_right (q.U t)).mp hk)
  · intro s hs hk
    have hi : s ∈ Ioo 0 r := ⟨hs.1,hs.2.trans_le ht.2⟩
    have hk' : q.U s = K := sub_left_inj.mp hk
    change q.input s = γ
    rw [q.value _ hi, hk']
    exact u.level (hk' ▸ (q.toWave.Umem hi).2)
  intro s hs heq ha hk
  by_contra! hn
  have hu := (p.take ht).toCurve.forward m.wave.toCurve le_rfl hs (by simp) (by
    intro x hx
    have hx' : x ∈ Ioo 0 t := ⟨hx.1,hx.2.trans_lt hs.2⟩
    exact (e.input ⟨hx.1,hx'.2.trans_le ht.2⟩).le.trans (hn.trans (h.input_anti hx' hs hx.2)))
  exact u.last e he ⟨hs.1,hs.2.trans_le ht.2⟩ ((sub_le_sub_iff_right (q.U t)).mp hk)
    ⟨hu.1.trans_eq heq.symm,hu.2.trans ha⟩

end FourCycles.Cubic.Ordinary
