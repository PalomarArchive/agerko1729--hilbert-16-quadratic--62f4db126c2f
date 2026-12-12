module

public import FourCycles.MirrorSlow
public import FourCycles.MirrorClock

@[expose] public section

/-!
# Strict reflected comparison at a constant left slope

At matched asymmetry and first response the terminal state
belongs to the open middle branch. On the right excursion
this gives a strict interior comparison arbitrarily near
the terminal state.
-/

namespace FourCycles

open Set Filter Response.Order
open scoped Topology

noncomputable section

namespace Cubic.Reflected

variable {M N : ℝ → ℝ} {E F r γ K d : ℝ} {a : Arc M E} {b : Arc N F} {p q : Profile r}

theorem Line.right (e : Line p γ) (hb : Actual b q) (u : Right q.toWave γ K d)
    (hx : deficit q γ) (hz : p.z r=q.z r) (hT : p.T r≤q.T r) :
    Cap.Right b q.toWave.J := by
  have hr := b.duration_pos.trans_eq hb.clock
  apply u.reference_side (e.reference u hx hz.le) hb.toAligned hz
    (fun _ ht => e.higher_through u hx hz hT ht)
  exact u.reference_launch hb (e.turn u hx hr hz.le hT)
    (fun _ ht => e.higher_before u hx hz hT ht)

theorem affine_matched (ha : Ordinary.Actual a p) (hb : Actual b q)
    (e : Line p γ) (u : Right q.toWave γ K d)
    (hx : deficit q γ) (hz : p.z r=q.z r) (hT : p.T r=q.T r) : a.G r < b.G r := by
  have hr := b.duration_pos.trans_eq hb.clock
  have l := e.side ha
  have h := e.right hb u hx hz hT.le
  have hv : Cap.data b r ∈ Cap.middle := by
    change (r,b.z r,b.T r) ∈ Cap.middle
    rw [hb.ratio,hb.response,←hz,←hT]
    exact e.middle ⟨hr,le_rfl⟩
  have hg : 𝓝[<] r ≤ 𝓝[Ioc 0 (b.τ F)] r := by
    rw [hb.clock]
    exact le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT hr) Ioo_subset_Ioc_self))
  have hh := (hb.toMeasured.cont r ⟨hr,hb.clock.ge⟩).tendsto.mono_left hg
  have he : ∀ᶠ t in 𝓝[<] r, t∈Cap.active b := by
    filter_upwards [Ioo_mem_nhdsLT hr,hh.eventually (Cap.middle_nhds hr hv)] with t ht hu
    exact ⟨⟨ht.1,ht.2.trans_eq hb.clock.symm⟩,hu⟩
  obtain ⟨t,ht⟩ := he.exists
  obtain ⟨k⟩ := h.toLower.right_region h.force ht
  have hs : StrictMatch b Cap.R (-1) := ⟨t,ht.1,k.match_strict (by norm_num)⟩
  have h₁ := (l.compare one_ne_zero).1
  have h₂ := ((h.cover.path (by norm_num)).side.compare (by norm_num)).2 hs.nonidentity
  rw [Arc.gap,Arc.fitted,ha.clock,ha.ratio,ha.response,hz,hT] at h₁
  rw [Arc.gap,Arc.fitted,hb.clock,hb.ratio,hb.response] at h₂
  linarith only [h₁,h₂]

end Cubic.Reflected

namespace Slide.MirrorClock

open Cubic.Reflected

variable {w : Clock} {γ K d t a : ℝ} {g : Graph}
variable (h : MirrorClock w γ)
include h

theorem matched (v : Sample g a t) (hb : Actual v.arc v.wave)
    (hi : Right v.wave.toWave γ K d) (he : deficit v.wave γ)
    (hz : g.path.z a=w.z t) (hu : g.path.u a=w.u t) : w.h t<g.path.g a := by
  have hr := v.arc.duration_pos.trans_eq v.actual.clock
  obtain ⟨e,y,j,hl,ez,eu,eg⟩ := h.measure t hr
  obtain ⟨iz,iu,ig⟩ := v.readings
  have h₁ := ez.symm.trans (hz.symm.trans iz)
  have h₂ := eu.symm.trans (hu.symm.trans iu)
  rw [ig,eg]
  exact affine_matched j.actual hb hl hi he h₁ h₂

theorem slower (v : Sample g a t) (hi : Right v.wave.toWave γ K d)
    (hs : lowEnd v.wave γ) (hz : g.path.z a=w.z t) (hu : g.path.u a≤w.u t) :
    slow v.wave (A t (w.z t)/w.u t) := by
  have hr := v.arc.duration_pos.trans_eq v.actual.clock
  obtain ⟨e,y,j,hl,ez,eu,eg⟩ := h.measure t hr
  obtain ⟨iz,iu,ig⟩ := v.readings
  have h₁ := ez.symm.trans (hz.symm.trans iz)
  have h₂ := iu.symm.le.trans (hu.trans_eq eu)
  rw [ez,eu,←hl.speed ⟨hr,le_rfl⟩,mul_div_cancel_right₀ _ (hl.positive ⟨hr,le_rfl⟩).ne']
  exact hl.slow hi hr h₁ h₂ hs

end Slide.MirrorClock
end
end FourCycles
