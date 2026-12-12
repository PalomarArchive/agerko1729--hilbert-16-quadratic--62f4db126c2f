module

public import FourCycles.AffineEdge

@[expose] public section

/-! # A strict section rate against the ordinary affine comparison -/

noncomputable section
namespace FourCycles.Cubic.Ordinary
open Set Filter Response.Order ModelFlight Closure
open scoped Topology
variable {r μ γ K d : ℝ} {p q : Profile r}

def fast (q : Profile r) (k : ℝ) :=
  ∃ v, k < v ∧ ∀ᶠ x in 𝓝[<] r, v < q.toWave.k x

theorem fast.limit {k u : ℝ} (h : fast q k) (hf : Tendsto q.toWave.k (𝓝[<] r) (𝓝 u)) : k < u := by
  obtain ⟨v,hv,hu⟩ := h
  exact hv.trans_le (ge_of_tendsto hf (hu.mono fun _ h => h.le))

theorem fast_of_limit {k u : ℝ} (h : k < u) (hf : Tendsto q.toWave.k (𝓝[<] r) (𝓝 u)) : fast q k := by
  obtain ⟨v,hv,hu⟩ := exists_between h
  exact ⟨v,hv,hf.eventually (eventually_gt_nhds hu)⟩

theorem Line.slower (e : Line p μ) (hr : 0 < r) :
    Motion.velocity (r,p.z r,p.T r) < (1-p.z r^2)/2 := by
  obtain ⟨m,hm,_⟩ := e.model ⟨hr,le_rfl⟩
  have hh : 0 < m.wave.W 0 := by
    rw [show m.wave.W 0 = m.c.force from m.speed,Coordinates.force]
    exact div_pos m.c.a₀_pos (m.toMatch.affine_signs hm).1
  have hz := (p.zmem _ ⟨hr,le_rfl⟩).1
  have hv := m.wave.speed_pos ⟨hr,le_rfl⟩
  rw [m.end_rate,m.readings.1]
  exact sub_lt_self _ (by positivity)

theorem Line.fast_of_force (e : Line p μ) (hr : 0 < r) (hz : q.z r=p.z r)
    (hs : ∀ᶠ x in 𝓝[<] r, q.W (q.U x) ≤ 0) :
    fast q (Motion.velocity (r,p.z r,p.T r)) := by
  obtain ⟨v,hv,hu⟩ := exists_between (e.slower hr)
  rw [←hz] at hu
  refine ⟨v,hv,?_⟩
  have h : Tendsto (fun x => (1-q.z x^2)/2) (𝓝[<] r) (𝓝 ((1-q.z r^2)/2)) :=
    (tendsto_const_nhds.sub ((Wave.end_lim hr q.zc).pow 2)).div_const 2
  filter_upwards [h.eventually (eventually_gt_nhds hu),hs,Ioo_mem_nhdsLT hr] with x hx he hi
  have hb := Ioo_subset_Ioc_self hi
  have ha := (q.zmem _ hb).1
  have hd := q.toWave.speed_pos hb
  have hg := mul_nonpos_of_nonneg_of_nonpos (mul_pos two_pos ha).le
    (div_nonpos_of_nonpos_of_nonneg he hd.le)
  exact hx.trans_le (le_sub_iff_add_le.mpr (add_le_of_nonpos_right hg))

theorem Line.smooth_fast (e : Line p μ) (hg : μ ≤ γ) (u : Interior q.toWave γ K d)
    (hr : 0 < r) (hz : q.z r=p.z r) (hT : p.T r ≤ q.T r)
    (hw : ContinuousAt q.W 0) (hs : ContinuousAt q.S 0) (hd : μ < q.S 0) :
    fast q (Motion.velocity (r,p.z r,p.T r)) := by
  obtain ⟨m,hm,hf⟩ := e.model ⟨hr,le_rfl⟩
  have hpos := (m.toMatch.affine_signs hm).1
  have hc := Model.Sc hpos
  have hh : m.wave.S 0 = μ := by
    have ht := hc.tendsto.comp ((m.wave.U_lim hr).mono_right nhdsWithin_le_nhds)
    apply tendsto_nhds_unique ht
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsLT hr] with i hi
    exact (hf i hi).symm.trans (m.wave.value i hi)
  have hline : Line (measuredModel m) μ := ⟨e.cap,hf⟩
  have hk := tangent_rate (hline.order hg u) (Model.low ((m.sign hr).1.mpr (e.above ⟨hr,le_rfl⟩).1))
    hr (m.readings.1.trans hz.symm) (m.readings.2.1.le.trans hT) (Model.Wc hpos) hw hc hs
    (fun _ => hh.trans_lt hd)
  exact fast_of_limit ((Model.k_end m).symm.trans_lt hk) (q.toWave.k_lim hr hw)

end FourCycles.Cubic.Ordinary
