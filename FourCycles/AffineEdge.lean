module

public import FourCycles.AffineReference

@[expose] public section

/-! # The ordinary affine edge of the polynomial models -/

noncomputable section
namespace FourCycles.Cubic.Ordinary
open Set Filter Response.Order ModelFlight Closure
open scoped Topology
variable {r t μ ν : ℝ} {p q : Profile r}

theorem constant.unique {v w : Curve r} (hv : constant v μ) (hw : constant w ν)
    (h : v.z t = w.z t) (ht : t ∈ Ioc 0 r) : μ = ν :=
  le_antisymm (le_of_not_gt fun hn => (hw.lt hv hn ht).ne h.symm)
    (le_of_not_gt fun hn => (hv.lt hw hn ht).ne h)

theorem constant.equal {v w : Varying r} (hv : constant v.toCurve μ)
    (hw : constant w.toCurve μ) (ht : t ∈ Ioc 0 r) :
    v.z t=w.z t ∧ v.T t=w.T t := by
  have hi (s : ℝ) (hs : s ∈ Ioo 0 t) := (hv.le hw le_rfl ⟨hs.1,hs.2.trans_le ht.2⟩).1
  have hj (s : ℝ) (hs : s ∈ Ioo 0 t) := (hw.le hv le_rfl ⟨hs.1,hs.2.trans_le ht.2⟩).1
  exact ⟨le_antisymm (v.toCurve.terminal_le w.toCurve le_rfl ht hi)
      (w.toCurve.terminal_le v.toCurve le_rfl ht hj),
    le_antisymm ((constant_barrier w hw).compare w v ht hj).1
      ((constant_barrier v hv).compare v w ht hi).1⟩

theorem Line.strip (e : Line p μ) (ht : t ∈ Ioc 0 r) :
    Strip.Tb t (p.z t) < p.T t ∧ p.T t = Strip.Ta t (p.z t) := by
  have h := Strip.ordinary_hits ht.1 ⟨(p.zmem _ ht).1,(e.above ht).1⟩
  obtain ⟨m,hm⟩ := Model.affine h.1
  obtain ⟨ν,hν⟩ := Model.constant_input hm
  have hl := (e.take ht).fixed
  have hi := hl.unique (w := m.wave.toCurve) hν m.readings.1.symm ⟨ht.1,le_rfl⟩
  rw [←hi] at hν
  have hv := constant.equal (v := (p.take ht).toVarying) (w := m.varying) hl hν ⟨ht.1,le_rfl⟩
  have hev : p.T t = Strip.Ta t (p.z t) := hv.2.trans m.readings.2.1
  exact ⟨h.2.2.trans_eq hev.symm,hev⟩

theorem Line.model (e : Line p μ) (ht : t ∈ Ioc 0 r) :
    ∃ m : Datum t (p.z t) (p.T t), m.poly.d=0 ∧ constant m.wave.toCurve μ := by
  have h := (Strip.ordinary_hits ht.1 ⟨(p.zmem _ ht).1,(e.above ht).1⟩).1
  rw [←(e.strip ht).2] at h
  obtain ⟨m,hm⟩ := Model.affine h
  obtain ⟨ν,hν⟩ := Model.constant_input hm
  have he := (e.take ht).fixed.unique (w := m.wave.toCurve) hν m.readings.1.symm ⟨ht.1,le_rfl⟩
  exact ⟨m,hm,he.symm ▸ hν⟩

theorem Line.open_strip (e : Line p μ) (ht : t ∈ Ioc 0 r) :
    Cap.openOrdinary (t,p.z t,p.T t) := by
  have hb := ht
  have hT := (e.above hb).2
  have hz : p.z t ∈ Ioo 0 (zStar t) := ⟨(p.zmem _ hb).1,(e.above hb).1⟩
  have h := e.strip ht
  have hv := (Strip.ordinary_inverse ht.1 hT).mp ⟨hz,h.1.le,h.2.le⟩
  refine ⟨hT,hv.1.lt_of_ne ?_,hv.2⟩
  have hh : Strip.Tb t (Strip.zb t (p.T t)) = p.T t := (Strip.inv_spec .pole ht.1 hT).2
  exact fun he => h.1.ne ((congrArg (Strip.Tb t) he.symm).trans hh)

theorem Line.speed (e : Line p μ) (ht : t ∈ Ioc 0 r) :
    Motion.velocity (t,p.z t,p.T t)*p.T t = Slide.A t (p.z t) := by
  obtain ⟨m,hm,_⟩ := e.model ht
  rw [←Model.k_end m]
  exact Slide.affine_rate m hm

theorem Line.rate_lim (e : Line p μ) (hr : 0 < r) :
    Tendsto p.toWave.k (𝓝[<] r) (𝓝 (Motion.velocity (r,p.z r,p.T r))) := by
  obtain ⟨m,hm,hc⟩ := e.model ⟨hr,le_rfl⟩
  have hs : EqOn p.z m.wave.z (Ioo 0 r) := fun x hx =>
    (constant.equal (v := p.toVarying) (w := m.varying) e.fixed hc (Ioo_subset_Ioc_self hx)).1
  have he : m.wave.k =ᶠ[𝓝[<] r] p.toWave.k := by
    filter_upwards [Ioo_mem_nhdsLT hr] with x hx
    have hg : p.z =ᶠ[𝓝 x] m.wave.z := (show ∀ᶠ y in 𝓝 x, y ∈ Ioo 0 r from
      isOpen_Ioo.mem_nhds hx).mono hs
    rw [←(m.wave.zk hx).deriv,←(p.toWave.zk hx).deriv,hg.deriv_eq]
  rw [←Model.k_end m]
  exact (m.wave.k_lim hr (Model.Wc (m.toMatch.affine_signs hm).1)).congr' he

theorem Line.model_deriv (e : Line p μ) (ht : t ∈ Ioo 0 r) :
    deriv p.z t = Motion.velocity (t,p.z t,p.T t) := by
  have h := (e.take (Ioo_subset_Ioc_self ht)).rate_lim ht.1
  have he : (p.take (Ioo_subset_Ioc_self ht)).toWave.k = p.toWave.k :=
    funext (p.toWave.k_take (Ioo_subset_Ioc_self ht))
  rw [he] at h
  exact (p.toWave.zk ht).deriv.trans (tendsto_nhds_unique
    (p.toWave.kd ht).continuousAt.continuousWithinAt h)

end FourCycles.Cubic.Ordinary
