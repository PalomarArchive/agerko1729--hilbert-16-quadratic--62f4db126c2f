module

public import FourCycles.SlideGraph
public import FourCycles.CubicOrdinary

@[expose] public section

/-!
# The ordinary comparison as a strict test on critical zeros

Normalize by duration on the exterior side only. No assumption on
the first duration derivative is needed on the interior.
-/
namespace FourCycles.Slide
open Set Filter Cubic.Ordinary Response.Order
open scoped Topology ContDiff
noncomputable section

variable {g : Graph} {a : ℝ}

theorem Graph.Regular.motion (h : g.Regular a) (h₀ : 0 < g.N a) (h₁ : g.N a < g.E a) :
    Motion g.path a := by
  obtain ⟨i⟩ := h.exists_local
  let p := Slide.path i.M i.τ
  have hd := (i.analytic h).1
  have ht := (i.analytic h).2
  have hv : Motion p (g.E a) := (path_regular (by rw [i.M_eq]; exact h₀)
    (by rw [i.M_eq]; exact h₁) hd.contDiffAt ht.contDiffAt (i.energy h)).self_of_nhds
  have hc := i.responses h
  have hz : g.path.z =ᶠ[𝓝 a] p.z ∘ g.E := hc.mono fun _ h => h.2.1
  have hu : g.path.u =ᶠ[𝓝 a] p.u ∘ g.E := hc.mono fun _ h => h.2.2.1
  have he : g.path.t =ᶠ[𝓝 a] p.t ∘ g.E := hc.mono fun _ h => h.1
  have hf : g.path.f =ᶠ[𝓝 a] fun x => deriv g.E x*p.f (g.E x) := hc.mono fun _ h => h.2.2.2.2
  obtain ⟨eqt,eqz,equ,eqg,eqf⟩ := hc.self_of_nhds
  have hx := h.E.differentiableAt.hasDerivAt
  refine ⟨eqf.symm ▸ mul_pos h.e hv.pos,?_,eqz.symm ▸ hv.bounds,?_,?_,?_⟩
  · exact (h.E.deriv.differentiableAt.mul (hv.scale.comp a hx.differentiableAt)).congr_of_eventuallyEq hf
  · apply ((hv.time.comp a hx).congr_of_eventuallyEq he).congr_deriv
    rw [eqf,equ]; ring
  · apply ((hv.value.comp a hx).congr_of_eventuallyEq hz).congr_deriv
    rw [eqf,eqt,eqz]; ring
  · apply ((hv.first.comp a hx).congr_of_eventuallyEq hu).congr_deriv
    rw [eqf,eqt,equ,eqg]; ring

/-- Measured responses belonging to a single turn. -/
structure Sample (g : Graph) (a r : ℝ) where
  regular : g.Regular a
  i : Graph.Local g a
  arc : Cubic.Arc i.M (g.E a)
  wave : Profile r
  τ : arc.τ=i.τ
  actual : Actual arc wave

namespace Sample
variable {r γ : ℝ} (v : Sample g a r)
include v

theorem time : g.path.t a=r := by
  change g.duration a=r
  rw [←v.i.τ_eq,←v.τ]
  exact v.actual.clock

theorem readings : g.path.z a=v.wave.z r ∧ g.path.u a=v.wave.T r ∧ g.path.g a=v.arc.G r := by
  obtain ⟨_,hz,hu,hg,_⟩ := (v.i.responses v.regular).self_of_nhds
  rw [←v.τ] at hz hu hg
  obtain ⟨z,u,h⟩ := arc_path v.arc
  rw [v.actual.clock,v.actual.ratio] at z
  rw [v.actual.clock,v.actual.response] at u
  rw [v.actual.clock] at h
  exact ⟨hz.trans z,hu.trans u,hg.trans h⟩

theorem motion : ∀ᶠ x in 𝓝 a, Motion g.path x := by
  have h := v.arc.n_pos
  have h₀ : 0 < g.N a := by rw [←v.i.M_eq,v.arc.terminal]; positivity
  have h₁ : g.N a < g.E a := by
    rw [←v.i.M_eq]
    nlinarith only [v.arc.terminal,v.arc.launch,mul_self_lt_mul_self h.le v.arc.p_gt]
  filter_upwards [v.regular.near,v.regular.N.continuousAt.eventually_const_lt h₀,
    v.regular.N.continuousAt.eventually_lt v.regular.E.continuousAt h₁] with u hu hn he
  exact hu.motion hn he

theorem forward (hv : ∀ t ∈ Ioo 0 r, v.wave.input t < 2/9) :
    0 < g.path.u a ∧ 0 < A r (g.path.z a) := by
  obtain ⟨_,hz,hu,_⟩ := (v.i.responses v.regular).self_of_nhds
  rw [hz,hu,←v.τ]
  exact measured_pos v.arc v.wave.toVarying v.actual.clock
    (congrFun v.actual.ratio _) (congrFun v.actual.response _) hv

theorem compare {g' : Graph} {b K d : ℝ} (w : Sample g' b r)
    (ho : Exterior w.wave.toWave γ) (hi : Interior v.wave.toWave γ K d)
    (hz : g.path.z a=g'.path.z b) (hu : g.path.u a=g'.path.u b) :
    g.path.g a < g'.path.g b := by
  obtain ⟨iz,iu,ig⟩ := v.readings
  obtain ⟨oz,ou,og⟩ := w.readings
  rw [ig,og]
  exact matched w.actual v.actual ho hi (iz.symm.trans (hz.trans oz)) (iu.symm.trans (hu.trans ou))

end Sample

theorem strict_of_compare {v : Path} {w : Clock} {a : ℝ}
    (hv : ∀ᶠ x in 𝓝 a, Motion v x) (hw : ∀ᶠ t in 𝓝 (v.t a), Unit w t)
    (hc : v.z a=w.z (v.t a) → v.u a=w.u (v.t a) → v.g a < w.h (v.t a))
    (hz : gap v w a=0) (hd : deriv (gap v w) a=0) :
    0 < deriv (deriv (gap v w)) a := by
  have h := hv.self_of_nhds
  have k := hw.self_of_nhds
  rw [curvature (hv.and (h.time.continuousAt.eventually hw)) hz hd]
  exact mul_pos (div_pos (mul_pos (sq_pos_of_pos h.pos) k.advance) k.pos)
    (sub_pos.mpr (hc (sub_eq_zero.mp hz) (common h k hz hd)))

end
end FourCycles.Slide
