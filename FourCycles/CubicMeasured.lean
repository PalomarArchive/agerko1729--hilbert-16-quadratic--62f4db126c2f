module

public import FourCycles.CubicInnerLocation

@[expose] public section

/-!
# Ordinary comparison at a common section

Shape tests are applied to both measured waves and each polynomial
excursion separately. The argument uses no equality of launch speeds
when the terminal asymmetry and first response are given directly.
-/

noncomputable section
namespace FourCycles.Cubic.Ordinary

open Set Filter Response.Order ModelFlight Closure
open scoped Topology

variable {r t γ K d : ℝ} {M N : ℝ → ℝ} {E F : ℝ} {a : Arc M E} {b : Arc N F}
  {p q : Profile r}

structure Aligned (a : Arc M E) (p : Profile r) : Prop extends Cap.Measured a where
  clock : a.τ E = r
  ratio : a.z = p.z
  response : a.T = p.T

def start (a : Arc M E) (σ : ℝ) :=
  ∃ A : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), -A*t^7 ≤ a.gap Cap.K σ t

theorem Aligned.outer (h : Aligned a p) (e : Exterior p.toWave γ) :
    Cap.Band a ∧ (∀ t ∈ Ioo 0 (a.τ E), Cap.openOrdinary (Cap.data a t)) := by
  have ho (t : ℝ) (ht : t ∈ Ioo 0 (a.τ E)) : Cap.openOrdinary (Cap.data a t) := by
    change Cap.openOrdinary (t,a.z t,a.T t)
    rw [h.ratio,h.response]
    exact e.open_strip ⟨ht.1,ht.2.trans_eq h.clock⟩
  refine ⟨⟨h.toMeasured,?_,?_⟩,ho⟩
  · intro t ht
    rw [h.response]
    exact e.positive ⟨ht.1,ht.2.trans_eq h.clock⟩
  intro t ht
  have hs : TStar t ≤ a.T t := (ho t ht).1.le
  rw [Cap.affineZ,Strip.high_spec hs]
  exact (ho t ht).2.2

theorem Aligned.inner (h : Aligned b q) (u : Interior q.toWave γ K d) (e : Exterior p.toWave γ)
    (hz : q.z r ≤ p.z r) (he : q.T r = p.T r) : Cap.Band b := by
  have hr := b.duration_pos.trans_eq h.clock
  have hpos : 0 < q.T r := he.symm ▸ e.positive ⟨hr,le_rfl⟩
  refine ⟨h.toMeasured,?_,?_⟩
  · intro t ht
    rw [h.response]
    exact positive_before q.toVarying hpos ⟨ht.1,ht.2.trans_eq h.clock⟩
  intro t ht
  have ht' : t ∈ Ioo 0 r := ⟨ht.1,ht.2.trans_eq h.clock⟩
  rw [Cap.affineZ,h.ratio,h.response]
  exact u.before_affine e hz he.le ht' (positive_before q.toVarying hpos (Ioo_subset_Ioc_self ht'))

theorem residual (h : Cap.Band a) (ht : t ∈ Ioo 0 (a.τ E)) (ho : Cap.openOrdinary (Cap.data a t)) :
    DifferentiableAt ℝ (a.fitted Cap.K) t ∧
    a.residual Cap.K t = deriv (fun y => modelSurface t y (a.T t)) (a.z t) *
      (deriv a.z t - Motion.velocity (Cap.data a t)) := by
  obtain ⟨m,hm⟩ := (ho.domain ht.1).polynomial
  have he := Motion.moving (X := a.z) (Y := a.T) (t := t) m
    (h.az t ht).differentiableAt (h.aT t ht).differentiableAt
  change HasDerivAt (Motion.response ∘ Cap.data a)
    (Motion.rate (t,a.z t,a.T t) m (deriv a.z t) (deriv a.T t)) t at he
  rw [(h.first t ht).deriv,Motion.regular_rate m _ hm.ne'] at he
  have hh := h.regular ht ho
  have hd := he.congr_of_eventuallyEq hh
  refine ⟨hd.differentiableAt,?_⟩
  rw [Arc.residual,hd.deriv,hh.eq_of_nhds]
  change modelSurface t (a.z t) (a.T t) / a.z t + Response.C t (a.z t) +
    deriv (fun y => modelSurface t y (a.T t)) (a.z t) *
      (deriv a.z t - Motion.velocity (Cap.data a t)) -
    (modelSurface t (a.z t) (a.T t) / a.z t + Response.C t (a.z t)) = _
  ring

theorem Aligned.exterior_side (h : Aligned a p) (e : Exterior p.toWave γ) (hs : start a (-1)) :
    Side a Cap.K (-1) ∧ Nonidentity a Cap.K := by
  obtain ⟨hv,ho⟩ := h.outer e
  have hd (t : ℝ) (ht : t ∈ Ioo 0 (a.τ E)) :
      DifferentiableAt ℝ (a.fitted Cap.K) t ∧ a.residual Cap.K t < 0 := by
    have ht' : t ∈ Ioo 0 r := ⟨ht.1,ht.2.trans_eq h.clock⟩
    obtain ⟨m,hm⟩ := Datum.regular ((e.open_strip ht').domain ht.1)
    have hw : deriv a.z t < Motion.velocity (Cap.data a t) := by
      change deriv a.z t < Motion.velocity (t,a.z t,a.T t)
      rw [h.ratio,h.response]
      exact e.model_rate ht' m hm
    obtain ⟨hf,he⟩ := residual hv ht (ho t ht)
    exact ⟨hf,he.symm ▸ mul_neg_of_pos_of_neg ((ho t ht).domain ht.1).slope (sub_neg.mpr hw)⟩
  obtain ⟨x,hx,hx'⟩ := exists_between a.duration_pos
  refine ⟨⟨h.toMeasured.ordinary_cont hv.positive,hs,?_⟩,
    nonidentity_of_residual a ⟨hx,hx'⟩ (hd x ⟨hx,hx'⟩).2.ne⟩
  intro l u hl _ hu
  refine ⟨∅,fun t ht _ => ?_⟩
  obtain ⟨h₁,h₂⟩ := hd t ⟨hl.trans ht.1,ht.2.trans hu⟩
  exact ⟨h₁,by linarith only [h₂]⟩

theorem Aligned.interior_side (h : Aligned b q) (u : Interior q.toWave γ K d) (e : Exterior p.toWave γ)
    (hz : q.z r ≤ p.z r) (he : q.T r = p.T r) (hs : start b 1) : Side b Cap.K 1 := by
  have hv := h.inner u e hz he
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
      exact u.model_rate e hz ⟨hx.1,hx.2.trans_eq h.clock⟩ (hm.2.2.trans_lt hu) m hm'
    exact ⟨hf,hr.symm ▸ mul_nonneg (ho.domain hx.1).slope.le (sub_nonneg.mpr hw)⟩
  rcases lt_or_gt_of_ne (fun he => hne (hJ t ht hj he)) with h₁ | h₂
  · obtain ⟨m⟩ := hv.affine hx h₁
    exact m.sign hx
  have hb : b.z t ≤ Cap.poleZ b t := le_of_not_gt (fun hh => ho
    ⟨h₂,hh,(hv.before_affine t hx).trans_eq (Strip.high_spec h₂.le)⟩)
  obtain ⟨m⟩ := hv.pole hx h₂ hb
  exact m.sign hx

theorem matched_of_start (ha : Aligned a p) (hb : Aligned b q)
    (e : Exterior p.toWave γ) (u : Interior q.toWave γ K d)
    (hz : q.z r = p.z r) (hT : q.T r = p.T r)
    (h₁ : start a (-1)) (h₂ : start b 1) : b.G r < a.G r := by
  obtain ⟨h,hn⟩ := ha.exterior_side e h₁
  have he := (h.compare (by norm_num)).2 hn
  have hi := ((hb.interior_side u e hz.le hT h₂).compare one_ne_zero).1
  rw [Arc.gap,Arc.fitted,ha.clock,ha.ratio,ha.response] at he
  rw [Arc.gap,Arc.fitted,hb.clock,hb.ratio,hb.response,hz,hT] at hi
  linarith only [hi,he]

end FourCycles.Cubic.Ordinary
