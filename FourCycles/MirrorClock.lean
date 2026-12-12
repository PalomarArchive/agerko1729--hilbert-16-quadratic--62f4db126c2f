module

public import FourCycles.AffineClock
public import FourCycles.MirrorLine

@[expose] public section

/-! # Duration clock of a reflected affine response -/

namespace FourCycles.Slide
open Set Filter Response.Order Cubic.Reflected
open scoped Topology
noncomputable section

structure MirrorClock (w : Clock) (μ : ℝ) : Prop where
  unit : ∀ t > 0, Unit w t
  analytic : ∀ t > 0, AnalyticAt ℝ w.z t
  measure : ∀ t > 0, ∃ (g : Graph) (a : ℝ) (v : Sample g a t), Line v.wave μ ∧
    w.z t=v.wave.z t ∧ w.u t=v.wave.T t ∧ w.h t=v.arc.G t

variable {w : Clock} {μ γ K d t a : ℝ} {g : Graph} {q : Profile t}


namespace MirrorClock
variable (h : MirrorClock w μ)
include h

theorem high (v : Sample g a t) (hi : ∀ u ∈ Ioo 0 t, μ ≤ v.wave.input u)
    (he : ∃ u ∈ Ioo 0 t, μ < v.wave.input u) : 0 < gap g.path w a := by
  have ht := v.arc.duration_pos.trans_eq v.actual.clock
  obtain ⟨e,y,j,hl,ez,_⟩ := h.measure t ht
  rw [gap,v.time,v.readings.1,ez,sub_pos]
  obtain ⟨u,hu,hv⟩ := he
  exact j.wave.toCurve.strong_forward v.wave.toCurve le_rfl ⟨ht,le_rfl⟩ (by simp)
    (fun s hs => (hl.fixed s hs).le.trans (hi s hs)) ⟨u,hu,((hl.fixed u hu).trans_lt hv).ne⟩

theorem slope (v : Sample g a t) (hz : gap g.path w a=0) :
    ∃ b, 0 < b ∧ deriv (gap g.path w) a=b*(w.u t-v.wave.T t) := by
  have ht := v.arc.duration_pos.trans_eq v.actual.clock
  have hv := v.motion.self_of_nhds
  have hk := h.unit t ht
  have hd := neutral hv (v.time.symm ▸ hk) hz
  rw [v.time,v.readings.2.1] at hd
  exact ⟨_,div_pos (mul_pos hv.pos hk.advance) hk.pos,hd⟩


end MirrorClock
end
end FourCycles.Slide
