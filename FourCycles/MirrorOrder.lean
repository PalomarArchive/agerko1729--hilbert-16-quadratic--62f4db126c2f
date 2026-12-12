module

public import FourCycles.MirrorLine

@[expose] public section

/-!
# Comparing the reflected right slope with a constant left slope

The strict terminal deficit prevents a second change back
to the upper order after the right slope passes its peak.
-/

namespace FourCycles.Cubic.Reflected

open Set Filter Response.Order
open scoped Topology

noncomputable section

variable {r γ K d t : ℝ} {p q : Profile r}

def deficit (q : Profile r) (γ : ℝ) :=
  ∀ t ∈ Ioo 0 r, ∃ s ∈ Ioo t r, q.input s < γ

theorem deficit.sample (hx : deficit q γ) (hr : 0<r) : ∃ t ∈ Ioo 0 r, q.input t < γ := by
  obtain ⟨x,hx₀,hx'⟩ := exists_between hr
  obtain ⟨t,ht,ht'⟩ := hx _ ⟨hx₀,hx'⟩
  exact ⟨t,⟨hx₀.trans ht.1,ht.2⟩,ht'⟩

theorem Line.reference (e : Line p γ) (u : Right q.toWave γ K d) (hx : deficit q γ)
    (he : p.z r≤q.z r) : ReferenceOrder p q γ d := by
  refine ⟨e.lower.le,fun ht => (e.fixed _ ht).ge,?_,fun ht => e.above ht,?_⟩
  · exact fun _ hs _ ht _ => (e.fixed _ hs).le.trans (e.fixed _ ht).ge
  intro t ht hd hi hn
  apply he.not_gt (q.toCurve.strong_forward p.toCurve ht.1.le ⟨ht.2,le_rfl⟩ (fun _ => hn) ?_ ?_)
  · intro s hs
    have hs' : s ∈ Ioo 0 r := ⟨ht.1.trans hs.1,hs.2⟩
    rw [e.fixed _ ht] at hi
    rw [e.fixed _ hs']
    rcases u.later ht hs' hs.1 hd with h|h
    · exact h
    exact h.le.trans hi
  obtain ⟨s,hs,hs'⟩ := hx t ht
  exact ⟨s,hs,(hs'.trans_eq (e.fixed _ ⟨ht.1.trans hs.1,hs.2⟩).symm).ne⟩

theorem Line.turn (e : Line p γ) (u : Right q.toWave γ K d) (hx : deficit q γ)
    (hr : 0<r) (hz : p.z r≤q.z r) (hT : p.T r≤q.T r) : d<q.U 0 := by
  by_contra! hn
  have hu : p.toCurve.Upward q.toCurve := by
    intro s t hs hst ht hi
    have hs' : s ∈ Ioo 0 r := ⟨hs,hst.trans ht⟩
    have ht' : t ∈ Ioo 0 r := ⟨hs.trans hst,ht⟩
    rw [e.fixed s hs'] at hi
    rw [e.fixed t ht']
    rcases u.later hs' ht' hst ((q.toWave.Umem hs').2.le.trans hn) with hl|hl
    · exact hl
    exact (hl.trans hi).le
  have hv := p.toCurve.before_switch q.toCurve hu ⟨hr,le_rfl⟩ hz
  obtain ⟨x,hx,hx'⟩ := hx.sample hr
  obtain ⟨t,ht,he⟩ := p.toCurve.distinct q.toCurve le_rfl le_rfl
    ⟨x,hx,(hx'.trans_eq (e.fixed x hx).symm).ne'⟩
  have h := ((Ordinary.constant_barrier p.toVarying e.fixed).compare _ q.toVarying ⟨hr,le_rfl⟩
    (fun _ ht => hv _ (Ioo_subset_Ioc_self ht))).2 ⟨t,ht,(hv _ (Ioo_subset_Ioc_self ht)).lt_of_ne he⟩
  exact hT.not_gt h

theorem Line.stays (e : Line p γ) (u : Right q.toWave γ K d) (hx : deficit q γ)
    (hz : p.z r≤q.z r) {x t : ℝ} (hxp : 0<x) (hxt : x<t) (htr : t<r)
    (h₁ : p.z x<q.z x) : p.z t<q.z t := by
  have hr := hxp.trans (hxt.trans htr)
  have h := e.reference u hx hz
  have ht : t∈Ioo 0 r := ⟨hxp.trans hxt,htr⟩
  have hw := u.reference_no_drop h ⟨hr,le_rfl⟩ p.toCurve e.fixed hz ⟨hxp,hxt.trans htr⟩ h₁
  refine (hw t ⟨hxt,htr⟩).lt_of_ne ?_
  intro he
  have hf : IsLocalMin (q.toCurve.x-p.toCurve.x) t := by
    filter_upwards [Ioo_mem_nhds hxt htr] with y hy
    have hg : p.toCurve.x t = q.toCurve.x t := congrArg X he
    simpa only [Pi.sub_apply,hg,sub_self,sub_nonneg] using
      ((p.toCurve.x_le q.toCurve ⟨hxp.trans hy.1,hy.2.le⟩).mpr (hw y hy))
  have hh := hf.deriv_eq_zero
  rw [((q.toCurve.xd ht).sub (p.toCurve.xd ht)).deriv,he] at hh
  obtain ⟨c,hc,hc₁,hc₂⟩ := q.toCurve.earlier p.toCurve ⟨hxp,hxt.trans htr⟩ h₁
  have hct := hc.2.trans_lt hxt
  obtain ⟨i,hi,hi'⟩ := Ordinary.strict_sample p.toCurve q.toCurve le_rfl ⟨hc.1,hct.trans htr⟩ (by simp) hc₁
  have hir : i∈Ioo 0 r := ⟨hi.1,(hi.2.trans_lt hct).trans htr⟩
  rw [e.fixed i hir] at hi'
  have h₂ : ∃ j∈Ioo c t, q.input j < γ := by
    by_contra! hn
    apply he.not_lt (p.toCurve.terminal_lt q.toCurve hc.1 ⟨hct.le,htr.le⟩ hc₁ ?_)
    intro s hs
    apply p.toCurve.forward q.toCurve hc.1.le ⟨hs.1,hs.2.trans htr⟩ (fun _ => ⟨hc₁.le,hc₂.le⟩)
    intro k hk
    rw [e.fixed k ⟨hc.1.trans hk.1,(hk.2.trans_lt hs.2).trans htr⟩]
    exact hn k ⟨hk.1,hk.2.trans_lt hs.2⟩
  obtain ⟨j,hj,hj'⟩ := h₂
  have hjr : j∈Ioo 0 r := ⟨hc.1.trans hj.1,hj.2.trans htr⟩
  obtain ⟨hd,he'⟩ := u.reversal hir hjr (hi.2.trans_lt hj.1) hi' hj' t ⟨hj.2.le,htr⟩
  rw [max_self] at he'
  exact h.last ht hd (he'.trans (h.input ht)) ⟨he.ge,by linarith only [hh]⟩

theorem Line.higher_before (e : Line p γ) (u : Right q.toWave γ K d) (hx : deficit q γ)
    (hz : p.z r=q.z r) (hT : p.T r≤q.T r) (ht : t∈Ioo 0 r) :
    AboveAffine t (q.z t) (q.T t) := by
  intro v μ hc hv hp
  have h := e.reference u hx hz.le
  have ht' := Ioo_subset_Ioc_self ht
  by_cases ha : ∀ s∈Ioo 0 t, q.z s ≤ v.z s
  · exact u.reference_first h (e.turn u hx (ht.1.trans ht.2) hz.le hT) ht' v hc hv.le ha hp
  push Not at ha
  obtain ⟨x,hx',hw⟩ := ha
  have hs := u.reference_suffix h ht v.toCurve hc hv hx' hw
  have h₁ := hs t ⟨le_rfl,ht.2⟩
  have h₂ := (e.take ht').fixed
  have hμ : γ<μ := by
    by_contra! hn
    have hc' : Ordinary.constant v.toCurve μ := hc
    rcases hn.eq_or_lt with he|he
    · have hi := (Ordinary.constant.equal (v:=v) (w:=(p.take ht').toVarying) (he ▸ hc') h₂
        (Ioo_subset_Ioc_self hx')).1
      have hj : p.z t<q.z t := e.stays u hx hz.le hx'.1 hx'.2 ht.2 (hi.symm.trans_lt hw)
      have hk := (Ordinary.constant.equal (v:=v) (w:=(p.take ht').toVarying) (he ▸ hc') h₂
        ⟨ht.1,le_rfl⟩).1
      exact hj.ne (hk.symm.trans hv)
    exact h₁.not_gt (hv.symm.trans_lt (hc'.lt h₂ he ⟨ht.1,le_rfl⟩))
  have he := Ordinary.constant.rev (v:=(p.take ht').toVarying) (w:=v) h₂ hc hμ ⟨ht.1,le_rfl⟩
  exact he.trans_le (backward_of_barrier (Ordinary.constant_barrier p.toVarying e.fixed) hT ht hs)

theorem Line.higher_through (e : Line p γ) (u : Right q.toWave γ K d) (hx : deficit q γ)
    (hz : p.z r=q.z r) (hT : p.T r≤q.T r) (ht : t∈Ioc 0 r) :
    Cap.higher t (q.z t) (q.T t) := by
  rcases ht.2.eq_or_lt with rfl|ht'
  · rw [←hz]
    have hm := e.range ht
    exact ⟨fun h => (hm.1.ne' h).elim,fun h => (hm.2.ne h).elim,fun _ => (e.strip ht).symm.le.trans hT⟩
  exact (e.higher_before u hx hz hT ⟨ht.1,ht'⟩).location ht.1

theorem Line.ends_above (e : Line p γ) (u : Right q.toWave γ K d) (hx : deficit q γ)
    (hr : 0<r) (hz : p.z r=q.z r) (hT : q.T r≤p.T r) :
    ∀ᶠ t in 𝓝[<] r, p.z t<q.z t := by
  have he : ∃ x∈Ioo 0 r, p.z x < q.z x := by
    by_contra! hn
    have hl : p.toVarying.low := fun _ ht => (e.fixed _ ht).le.trans e.upper.le
    have hb : q.toVarying.Barrier := by
      intro x hx'
      have hh := Ioo_subset_Ioc_self hx'
      apply (q.toVarying.of_above_star hh (q.toVarying.above_star hh ?_)).mono
        (fun _ hy => ⟨(q.zmem _ hh).1.trans_le hy.1,hy.2⟩)
      intro y hy
      have h : y∈Ioo 0 r := ⟨hy.1,hy.2.trans hx'.2⟩
      exact (hn y h).trans (hl.z_le _ (Ioo_subset_Ioc_self h))
    obtain ⟨y,hy,hy'⟩ := hx.sample hr
    obtain ⟨t,ht,ht'⟩ := q.toCurve.distinct p.toCurve le_rfl le_rfl
      ⟨y,hy,(hy'.trans_eq (e.fixed _ hy).symm).ne⟩
    exact hT.not_gt ((hb.compare _ p.toVarying ⟨hr,le_rfl⟩ hn).2 ⟨t,ht,(hn _ ht).lt_of_ne ht'⟩)
  obtain ⟨x,hx',hw⟩ := he
  filter_upwards [Ioo_mem_nhdsLT hx'.2] with t ht
  exact e.stays u hx hz.le hx'.1 ht.1 ht.2 hw
end
end FourCycles.Cubic.Reflected
