module

public import FourCycles.DefinitePair

@[expose] public section

/-! # Removing degenerate oblique damping polynomials -/

open Set Filter
open scoped Topology
namespace FourCycles.Definite
noncomputable section
open Oblique
variable {p : Params}

def shift (p : Params) (t : ℝ) := { p with j := p.j+t }
@[simp] theorem shift_zero : shift p 0 = p := by simp [shift]

theorem shift_four (hf : p.field.upperFour) : ∀ᶠ t in 𝓝 (0:ℝ), (shift p t).field.upperFour := by
  let X := fun t => (shift p t).field
  have h₀ : X 0 = p.field := by simp [X]
  have hc : ContinuousAt (fun t => Flow.coefficients (X t)) 0 := by
    apply continuousAt_pi.mpr
    intro i
    fin_cases i <;> simp [Flow.coefficients,X,shift,Params.field] <;> fun_prop
  obtain ⟨m,hy,ht,hn⟩ := hf
  obtain ⟨c,hm,hcont,hh⟩ := Retention.counts h₀ hc m 4 (by norm_num) hn
  have he : ContinuousAt (fun t => (X t).trace (c t)) 0 :=
    Retention.trace_continuous.continuousAt.comp (hc.prodMk hcont)
  filter_upwards [hh,he.eventually_ne (by simpa [h₀,hm] using ht),
    hcont.snd.eventually_const_lt (by simpa [hm] using hy)] with t ht he hy
  exact ⟨c t,hy,he,ht⟩

namespace Direction
variable (d : Direction p)

def shifted (t : ℝ) : Direction (Definite.shift p t) :=
  ⟨d.r,d.A,d.q,d.k,d.root,d.det,d.index,d.tilt⟩

def regular : Prop := d.v.g ≠ 0 ∧ d.v.d^2+4*d.v.B*d.P*d.v.g ≠ 0

theorem shifted_g (t : ℝ) : (d.shifted t).v.g = d.v.g-t := by
  change σ p d.r*(d.r*p.A*p.t-(p.j+t)-Oblique.f p d.r*(1-p.A+p.q*Oblique.f p d.r)) = G p d.r-t
  rw [G,d.σ_eq]
  ring

private theorem avoid (a b : ℝ) (hb : b ≠ 0) : ∀ᶠ t in 𝓝[>] 0, a+b*t ≠ 0 := by
  by_cases h : a = 0
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [h,zero_add]; exact mul_ne_zero hb (ne_of_gt ht)
  have hc : ContinuousAt (fun t : ℝ => a+b*t) 0 := by fun_prop
  exact (hc.eventually_ne (by simpa using h)).filter_mono nhdsWithin_le_nhds

theorem eventual_regular : ∀ᶠ t in 𝓝[>] 0, (d.shifted t).regular := by
  have hne : -4*d.v.B*d.P ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) d.tilt) d.Ppos.ne'
  filter_upwards [avoid d.v.g (-1) (by norm_num),avoid (d.v.d^2+4*d.v.B*d.P*d.v.g) _ hne] with t h₁ h₂
  unfold regular
  rw [d.shifted_g]
  change d.v.g-t ≠ 0 ∧ d.v.d^2+4*d.v.B*d.P*(d.v.g-t) ≠ 0
  constructor
  · intro he; apply h₁; linarith only [he]
  · intro he; apply h₂; linarith only [he]

theorem classify (hd : d.regular) (h : p.field.upperFour) :
    Nonempty d.v.Roots ∨ Nonempty d.v.BothRoots := by
  obtain ⟨a,ha,_,hh⟩ := d.four h
  exact Perko.Chart.classify_roots (Perko.Chart.strong_mark hh) ha d.tilt
    (mul_ne_zero d.Ppos.ne' hd.1) hd.2

end Direction

namespace Small
variable (h : Small p)

include h in
theorem shift_small (t : ℝ) : Small (shift p t) := ⟨h.A,h.q,h.k,h.C,h.θ⟩

include h in
theorem regularize (hf : p.field.upperFour) :
    ∃ z : Params, ∃ g : Small z, g.larger.regular ∧ g.node.regular ∧ z.field.upperFour := by
  obtain ⟨t,h₁,h₂,h₃⟩ := (h.larger.eventual_regular.and (h.node.eventual_regular.and
    ((shift_four hf).filter_mono nhdsWithin_le_nhds))).exists
  exact ⟨shift p t,h.shift_small t,h₁,h₂,h₃⟩

end Small
end
end FourCycles.Definite
