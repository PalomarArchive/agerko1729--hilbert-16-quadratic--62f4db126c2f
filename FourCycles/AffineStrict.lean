module

public import FourCycles.AffineSide
public import FourCycles.AffineFast

@[expose] public section

/-! # Strict comparison at an ordinary affine match (§§4.3–4.4) -/

noncomputable section
namespace FourCycles.Cubic.Ordinary
open Set Filter Response.Order ModelFlight Closure
open scoped Topology
variable {r t μ γ K d : ℝ} {M N : ℝ → ℝ} {E F : ℝ} {a : Arc M E} {b : Arc N F}
  {p q : Profile r}

theorem near_edge (h : Cap.Band b) (hr : b.τ F = r)
    (ho : Cap.openOrdinary (Cap.data b r)) :
    (∀ᶠ t in 𝓝[<] r, Cap.openOrdinary (Cap.data b t)) ∧
      Tendsto (Motion.velocity ∘ Cap.data b) (𝓝[<] r) (𝓝 (Motion.velocity (Cap.data b r))) := by
  have hp := b.duration_pos.trans_eq hr
  have hh : 𝓝[<] r ≤ 𝓝[Ioc 0 (b.τ F)] r := by
    rw [hr]
    exact le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT hp) Ioo_subset_Ioc_self))
  have hT := (h.cT r ⟨hp,hr.ge⟩).mono_left hh
  have hz : Tendsto b.z (𝓝[<] r) (𝓝 (b.z r)) := ((h.toMeasured.cont r ⟨hp,hr.ge⟩).mono_left hh).snd_nhds.fst_nhds
  have hi : Tendsto (fun x : ℝ => x) (𝓝[<] r) (𝓝 r) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hs := (Strip.TStar_cont hp).tendsto.comp hi
  have hB := (Strip.inv_smooth .pole hp ho.1).continuousAt.tendsto.comp (hi.prodMk_nhds hT)
  constructor
  · filter_upwards [Ioo_mem_nhdsLT hp,hs.eventually_lt hT ho.1,hB.eventually_lt hz ho.2.1]
      with y hy hy₁ hy₂
    exact ⟨hy₁,hy₂,(h.before_affine y ⟨hy.1,hy.2.trans_eq hr.symm⟩).trans_eq
      (Strip.high_spec hy₁.le)⟩
  obtain ⟨m,hm⟩ := (ho.domain hp).polynomial
  exact (Motion.velocity_smooth m hm.ne').continuousAt.tendsto.comp
    (hi.prodMk_nhds (hz.prodMk_nhds hT))

theorem affine_matched (ha : Actual a p) (hb : Actual b q)
    (e : Line p μ) (u : Interior q.toWave γ K d)
    (hg : μ ≤ γ) (hx : excess q μ) (hz : q.z r = p.z r) (hT : q.T r = p.T r)
    (hf : fast q (Motion.velocity (r,p.z r,p.T r))) : b.G r < a.G r := by
  have hr := b.duration_pos.trans_eq hb.clock
  have h := hb.toAligned.to_line u e hg hx hz.le hT
  have hd : Cap.data b r = (r,p.z r,p.T r) := by
    change (r,b.z r,b.T r) = _
    rw [hb.ratio,hb.response,hz,hT]
  obtain ⟨hregion,hvel⟩ := near_edge h hb.clock (hd.symm ▸ e.open_strip ⟨hr,le_rfl⟩)
  obtain ⟨v,hv,hv'⟩ := hf
  rw [hd] at hvel
  have hne : Nonidentity b Cap.K := by
    have hp : ∀ᶠ t in 𝓝[<] r, t ∈ Ioo 0 (b.τ F) ∧ 0 < b.residual Cap.K t := by
      filter_upwards [Ioo_mem_nhdsLT hr,hregion,hvel.eventually (eventually_lt_nhds hv),hv']
        with t ht ho h₁ h₂
      have hi : t ∈ Ioo 0 (b.τ F) := ⟨ht.1,ht.2.trans_eq hb.clock.symm⟩
      have hu : Motion.velocity (Cap.data b t) < deriv b.z t := by
        rw [hb.ratio,(q.toWave.zk ht).deriv]
        exact h₁.trans h₂
      exact ⟨hi,(residual h hi ho).2.symm ▸ mul_pos (ho.domain ht.1).slope (sub_pos.mpr hu)⟩
    obtain ⟨t,ht,ht'⟩ := hp.exists
    exact nonidentity_of_residual b ht ht'.ne'
  have he := ((line_side ha e).compare (by norm_num)).1
  have hi := ((to_line_side hb u e hg hx hz.le hT).compare one_ne_zero).2 hne
  rw [Arc.gap,Arc.fitted,ha.clock,ha.ratio,ha.response] at he
  rw [Arc.gap,Arc.fitted,hb.clock,hb.ratio,hb.response,hz,hT] at hi
  linarith only [hi,he]

end FourCycles.Cubic.Ordinary
