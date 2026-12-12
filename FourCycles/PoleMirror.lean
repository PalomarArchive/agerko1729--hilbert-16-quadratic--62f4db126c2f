module

public import FourCycles.PoleFolding
public import FourCycles.CubicMirrorShape

@[expose] public section

/-!
# The reflected power in the reciprocal coordinate

The coordinate remains regular at every sampled positive
height, including the terminal turn.
-/

namespace FourCycles.DoubleParams

open Set Filter PoleBasis
open scoped Topology ContDiff

noncomputable section

namespace PoleReading
variable {p : DoubleParams} {Z S : ℝ → ℝ} {x : ℝ}

theorem smooth (hp : p.regular) (h : ∀ᶠ u in 𝓝 x, p.PoleReading Z S u) : ContDiffAt ℝ 2 S x := by
  obtain ⟨V,hV,ho,hx⟩ := mem_nhds_iff.mp h
  have hm (u : ℝ) (hu : u∈V) : ∀ᶠ z in 𝓝 u, p.PoleReading Z S z :=
    Filter.mem_of_superset (ho.mem_nhds hu) hV
  have hc : ContinuousOn (deriv (deriv S)) V := by
    intro u hu
    let a := fun z => -PoleBasis.L (H (-p.q) p.gapScale z) (p.poleMix.first z) (p.poleMix.second z) / p.rate z^2
    have he : deriv (deriv S) =ᶠ[𝓝 u] a ∘ Z :=
      Filter.Eventually.mono (ho.mem_nhds hu) (fun z hz => (second hp (hm z hz)).deriv)
    have hv : p.PoleReading Z S u := hV hu
    have ht := p.rate_ne hp hv.pos hv.apart
    have hd := (p.rate_d hp hv.pos hv.apart).continuousAt
    have hp' := hv.pos
    have hr : p.poleMix.b-Z u≠0 := sub_ne_zero.mpr hv.apart
    have hj := sub_ne_zero.mpr hv.apart
    have ha : ContinuousAt a (Z u) := by
      unfold a PoleBasis.L H Mix.first Mix.second PoleBasis.D1 PoleBasis.D2 PoleBasis.T1 PoleBasis.T2 PoleBasis.N1 PoleBasis.N2 PoleBasis.Gs PoleBasis.Gss PoleBasis.G PoleBasis.G1 PoleBasis.G2 PoleBasis.w PoleBasis.w1 PoleBasis.w2
      fun_prop (disch := positivity)
    exact ((ha.comp hv.coord.continuousAt).congr_of_eventuallyEq he).continuousWithinAt
  have hd : ContDiffOn ℝ 1 (deriv S) V := by
    apply (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) ho).mpr
    exact ⟨fun u hu => (second hp (hm u hu)).differentiableAt.differentiableWithinAt,by simp,
      contDiffOn_zero.mpr hc⟩
  have hv : ContDiffOn ℝ 2 S V := by
    apply (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) ho).mpr
    exact ⟨fun u hu => (hV hu).first.differentiableAt.differentiableWithinAt,by simp,hd⟩
  exact hv.contDiffAt (ho.mem_nhds hx)

theorem mirror_power (hp : p.regular) (h : ∀ᶠ u in 𝓝 x, p.PoleReading Z S u) (hs : 2/9<S x) :
    ∃ t>0, iteratedDeriv 2 (Cubic.Reflected.power ∘ S) x =
      -t*P (H (-p.q) p.gapScale (Z x)) (S x-2/9) (-p.poleMix.first (Z x)) (-p.poleMix.second (Z x)) := by
  have hv := h.self_of_nhds
  have hn := p.rate_ne hp hv.pos hv.apart
  refine ⟨(2/9:ℝ)*(S x-2/9)^(-(8/3:ℝ))/p.rate (Z x)^2,by have := sub_pos.mpr hs; positivity,?_⟩
  rw [Cubic.Reflected.power_second (smooth hp h) hs,iteratedDeriv_succ (n := 1),
    iteratedDeriv_one,hv.first.deriv,(second hp h).deriv]
  unfold P PoleBasis.L
  ring

end PoleReading

namespace PoleCoordinate.Band
variable {p : DoubleParams} {s : Response.Side p.chart} {B E a r x : ℝ} {M τ : ℝ → ℝ}
    (b : Band s B) (d : s.Data M τ E a) (ht : a<B) (hr : r=τ E)

theorem open_readings (hx : x∈Ioc 0 ((b.wave d ht hr).U 0)) :
    ∀ᶠ y in 𝓝 x, p.PoleReading b.Z (b.wave d ht hr).S y := by
  rw [b.wave_top] at hx
  filter_upwards [Ioo_mem_nhds hx.1 (hx.2.trans_lt (b.top d ht).2)] with u hu
  exact b.data hu

end PoleCoordinate.Band

end
end FourCycles.DoubleParams
