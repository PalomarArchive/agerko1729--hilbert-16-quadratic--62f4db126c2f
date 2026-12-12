module

public import FourCycles.AffineLocation
public import FourCycles.AffineEdge

@[expose] public section

/-! # Positions of the two second responses relative to the affine edge -/

noncomputable section
namespace FourCycles.Cubic.Ordinary
open Set Filter Response.Order ModelFlight Closure
open scoped Topology
variable {r t μ γ K d : ℝ} {M N : ℝ → ℝ} {E F : ℝ} {a : Arc M E} {b : Arc N F}
  {p q : Profile r}

theorem Aligned.line (h : Aligned a p) (e : Line p μ) :
    Cap.Band a ∧ (∀ t ∈ Ioo 0 (a.τ E), Cap.openOrdinary (Cap.data a t)) := by
  have ho (t : ℝ) (ht : t ∈ Ioo 0 (a.τ E)) : Cap.openOrdinary (Cap.data a t) := by
    change Cap.openOrdinary (t,a.z t,a.T t)
    rw [h.ratio,h.response]
    exact e.open_strip ⟨ht.1,(ht.2.trans_eq h.clock).le⟩
  refine ⟨⟨h.toMeasured,?_,?_⟩,ho⟩
  · intro t ht
    rw [h.response]
    exact e.positive ⟨ht.1,ht.2.trans_eq h.clock⟩
  intro t ht
  have hs : TStar t ≤ a.T t := (ho t ht).1.le
  rw [Cap.affineZ,Strip.high_spec hs]
  exact (ho t ht).2.2

theorem Aligned.to_line (h : Aligned b q) (u : Interior q.toWave γ K d) (e : Line p μ)
    (hg : μ ≤ γ) (hv : excess q μ) (hz : q.z r ≤ p.z r) (he : q.T r = p.T r) : Cap.Band b := by
  have hr := b.duration_pos.trans_eq h.clock
  have hpos : 0 < q.T r := he.symm ▸ e.positive ⟨hr,le_rfl⟩
  refine ⟨h.toMeasured,?_,?_⟩
  · intro t ht
    rw [h.response]
    exact positive_before q.toVarying hpos ⟨ht.1,ht.2.trans_eq h.clock⟩
  intro t ht
  have ht' : t ∈ Ioo 0 r := ⟨ht.1,ht.2.trans_eq h.clock⟩
  rw [Cap.affineZ,h.ratio,h.response]
  exact e.before_affine hg hv u hz he.le ht' (positive_before q.toVarying hpos (Ioo_subset_Ioc_self ht'))

theorem line_side (h : Actual a p) (e : Line p μ) : Side a Cap.K (-1) := by
  obtain ⟨hv,ho⟩ := h.toAligned.line e
  obtain ⟨ζ,hz⟩ := h.turn
  refine ⟨h.toMeasured.ordinary_cont hv.positive,hz.initial hv,?_⟩
  intro l v hl _ hv'
  refine ⟨∅,fun t ht _ => ?_⟩
  have hx : t ∈ Ioo 0 (a.τ E) := ⟨hl.trans ht.1,ht.2.trans hv'⟩
  obtain ⟨hf,hr⟩ := residual hv hx (ho t hx)
  have he : deriv a.z t = Motion.velocity (Cap.data a t) := by
    change _ = Motion.velocity (t,a.z t,a.T t)
    rw [h.ratio,h.response]
    exact e.model_deriv ⟨hx.1,hx.2.trans_eq h.clock⟩
  refine ⟨hf,?_⟩
  rw [hr,he,sub_self,mul_zero,mul_zero]

theorem to_line_side (h : Actual b q) (u : Interior q.toWave γ K d) (e : Line p μ)
    (hg : μ ≤ γ) (hexc : excess q μ)
    (hz : q.z r ≤ p.z r) (he : q.T r = p.T r) : Side b Cap.K 1 := by
  have hv := h.toAligned.to_line u e hg hexc hz he
  obtain ⟨ζ,hζ⟩ := h.turn
  have hs : start b 1 := hζ.initial hv
  have hne : ¬ EqOn b.T TStar (Ioo 0 (b.τ F)) := by
    intro hn
    have hr := b.duration_pos.trans_eq h.clock
    have hc := h.cT (b.τ F) ⟨b.duration_pos,le_rfl⟩
    have hs := (Strip.TStar_cont b.duration_pos).continuousWithinAt (s := Ioc 0 (b.τ F))
    have hh : TStar (b.τ F) < b.T (b.τ F) := by
      rw [h.response,h.clock,he]
      exact (e.above ⟨hr,le_rfl⟩).2
    have ha : 𝓝[<] (b.τ F) ≤ 𝓝[Ioc 0 (b.τ F)] (b.τ F) := le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT b.duration_pos) Ioo_subset_Ioc_self))
    obtain ⟨x,hx,hx'⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT b.duration_pos)
      ((hs.mono_left ha).eventually_lt (hc.mono_left ha) hh)).exists
    exact hx'.ne' (hn hx)
  refine ⟨h.toMeasured.ordinary_cont hv.positive,hs,?_⟩
  intro l v hl _ hv'
  obtain ⟨J,hJ⟩ := Cap.analytic_contacts h.aT (fun _ ht => Cap.analytic_star ht.1) hl hv'
  refine ⟨J,?_⟩
  intro t ht hj
  have hx : t ∈ Ioo 0 (b.τ F) := ⟨hl.trans ht.1,ht.2.trans hv'⟩
  rw [one_mul]
  by_cases ho : Cap.openOrdinary (Cap.data b t)
  · obtain ⟨hf,hr⟩ := residual hv hx ho
    have hm : Cap.openOrdinary (t,q.z t,q.T t) := by
      change Cap.openOrdinary (t,b.z t,b.T t) at ho
      rwa [h.ratio,h.response] at ho
    obtain ⟨m,hm'⟩ := Datum.regular (hm.domain hx.1)
    have hu := (Strip.inv_spec .affine hx.1 hm.1).1.2
    have hw : Motion.velocity (Cap.data b t) ≤ deriv b.z t := by
      change Motion.velocity (t,b.z t,b.T t) ≤ deriv b.z t
      rw [h.ratio,h.response]
      exact e.model_rate hg hexc u hz ⟨hx.1,hx.2.trans_eq h.clock⟩ (hm.2.2.trans_lt hu) m hm'
    exact ⟨hf,hr.symm ▸ mul_nonneg (ho.domain hx.1).slope.le (sub_nonneg.mpr hw)⟩
  rcases lt_or_gt_of_ne (fun he => hne (hJ t ht hj he)) with h₁ | h₂
  · obtain ⟨m⟩ := hv.affine hx h₁
    exact m.sign hx
  have hb : b.z t ≤ Cap.poleZ b t := le_of_not_gt (fun hh => ho
    ⟨h₂,hh,(hv.before_affine t hx).trans_eq (Strip.high_spec h₂.le)⟩)
  obtain ⟨m⟩ := hv.pole hx h₂ hb
  exact m.sign hx


end FourCycles.Cubic.Ordinary
