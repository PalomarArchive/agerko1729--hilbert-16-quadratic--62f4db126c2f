module

public import FourCycles.MirrorOrder

@[expose] public section

/-!
# Terminal rates in the reflected affine comparison

At a smooth endpoint the rate is compared by tangency at the
terminal height. At the singular endpoint a divergent restoring
force makes the signed rate tend to negative infinity.
-/

namespace FourCycles.Cubic.Reflected

open Set Filter Response.Order ModelFlight Closure
open scoped Topology

noncomputable section

variable {r γ K d k : ℝ} {p q : Profile r}

def slow (q : Profile r) (k : ℝ) : Prop :=
  ∃ v, v<k ∧ ∀ᶠ x in 𝓝[<] r, q.toWave.k x<v

theorem slow.limit {u : ℝ} (h : slow q k) (hf : Tendsto q.toWave.k (𝓝[<] r) (𝓝 u)) : u<k := by
  obtain ⟨v,hv,hu⟩ := h
  exact (le_of_tendsto hf (hu.mono fun _ h => h.le)).trans_lt hv

theorem slow_of_limit {u : ℝ} (h : u<k) (hf : Tendsto q.toWave.k (𝓝[<] r) (𝓝 u)) : slow q k := by
  obtain ⟨v,hv,hu⟩ := exists_between h
  exact ⟨v,hu,hf.eventually (eventually_lt_nhds hv)⟩

def lowEnd (q : Profile r) (γ : ℝ) : Prop :=
  (ContinuousAt q.W 0 ∧ ContinuousAt q.S 0 ∧ q.S 0 < γ) ∨
    (Tendsto q.W (𝓝[>] 0) atTop ∧ Tendsto q.S (𝓝[>] 0) atBot)

theorem lowEnd.deficit (h : lowEnd q γ) (hr : 0<r) : deficit q γ := by
  have he : ∀ᶠ x in 𝓝[>] (0:ℝ), q.S x<γ := by
    rcases h with ⟨_,hs,hγ⟩ | ⟨_,hs⟩
    · exact (hs.tendsto.eventually (eventually_lt_nhds hγ)).filter_mono nhdsWithin_le_nhds
    exact hs.eventually (eventually_lt_atBot γ)
  intro t ht
  have hh := (q.toWave.U_lim hr).eventually he
  obtain ⟨s,hs,hu⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT ht.2) hh).exists
  exact ⟨s,hs,(q.value _ ⟨ht.1.trans hs.1,hs.2⟩).trans_lt hu⟩

theorem k_atBot (hr : 0<r) (hw : Tendsto q.W (𝓝[>] 0) atTop) :
    Tendsto q.toWave.k (𝓝[<] r) atBot := by
  have hs : Tendsto q.toWave.speed (𝓝[<] r) (𝓝 (q.toWave.speed r)) := Wave.end_lim hr (q.pc.add q.nc)
  have hp := q.toWave.speed_pos ⟨hr,le_rfl⟩
  have hz := Wave.end_lim hr q.zc
  have ha := (q.zmem _ ⟨hr,le_rfl⟩).1
  have he := (hw.comp (q.toWave.U_lim hr)).atTop_mul_pos (inv_pos.mpr hp) (hs.inv₀ hp.ne')
  have hi := (hz.const_mul 2).pos_mul_atTop (mul_pos two_pos ha) he
  exact (((hz.pow 2).const_sub 1).div_const 2).add_atBot (tendsto_neg_atTop_atBot.comp hi)

theorem slow_of_divergence (hr : 0<r) (hw : Tendsto q.W (𝓝[>] 0) atTop) : slow q k :=
  ⟨k-1,sub_lt_self _ zero_lt_one,(k_atBot hr hw).eventually (eventually_lt_atBot _)⟩

theorem Line.smooth_slow (e : Line p γ) (u : Right q.toWave γ K d)
    (hr : 0<r) (hz : p.z r=q.z r) (hT : q.T r≤p.T r)
    (hw : ContinuousAt q.W 0) (hs : ContinuousAt q.S 0) (hd : q.S 0<γ) :
    slow q (Motion.velocity (r,p.z r,p.T r)) := by
  have hq : lowEnd q γ := Or.inl ⟨hw,hs,hd⟩
  obtain ⟨m,hm,hc⟩ := e.model ⟨hr,le_rfl⟩
  have hpos := (m.toMatch.affine_signs hm).1
  have hc' := Ordinary.Model.Sc hpos
  have hh : m.wave.S 0 = γ := by
    apply tendsto_nhds_unique (hc'.tendsto.comp ((m.wave.U_lim hr).mono_right nhdsWithin_le_nhds))
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsLT hr] with i hi
    exact (hc i hi).symm.trans (m.wave.value i hi)
  have ha : ∀ᶠ i in 𝓝[<] r, m.wave.z i ≤ q.z i := by
    filter_upwards [Ioo_mem_nhdsLT hr,e.ends_above u (hq.deficit hr) hr hz hT] with i hi he
    exact ((Ordinary.constant.equal (v:=m.varying) (w:=p.toVarying) hc e.fixed
      (Ioo_subset_Ioc_self hi)).1.trans_lt he).le
  have hk := rate_order (v:=q.toWave) (w:=m.wave) hr (hz.symm.trans m.readings.1.symm)
    hw (Ordinary.Model.Wc hpos) hs hc' ha (fun _ => hd.trans_eq hh.symm)
  exact slow_of_limit (hk.trans_eq (Ordinary.Model.k_end m)) (q.toWave.k_lim hr hw)

theorem Line.slow (e : Line p γ) (u : Right q.toWave γ K d)
    (hr : 0<r) (hz : p.z r=q.z r) (hT : q.T r≤p.T r) (h : lowEnd q γ) :
    Reflected.slow q (Motion.velocity (r,p.z r,p.T r)) := by
  rcases h with ⟨hw,hs,hγ⟩|⟨hw,_⟩
  · exact e.smooth_slow u hr hz hT hw hs hγ
  exact slow_of_divergence hr hw
end
end FourCycles.Cubic.Reflected
