module

public import FourCycles.CubicShort
public import FourCycles.FlightCoefficients

@[expose] public section

/-! # Low-order responses of an analytic traversal at the turn -/

noncomputable section
namespace FourCycles.Cubic.Short

open Set Filter Quarter
open scoped Topology ContDiff

variable (m : Taylor.Motion)

def leading (ζ : ℝ) := ζ/180-1/360

theorem jet {j : Jet} {v : Taylor.Series} {k : ℝ} (hv : m.terms j v k)
    {w : ℝ → ℝ} (he : v.f =ᶠ[clock] w) :
    Close (fun t => (w t/t^j.n-j.c)/sq t) (fun _ => j.d+j.dL*m.slope) := by
  obtain ⟨W,hw,_,h⟩ := m.remainder hv
  have hb := Bdd.of_lim (hw.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hu := (Bdd.const (j.r+j.rL*m.slope+j.rLL*m.slope^2+j.rη*m.bend)).add
    ((Bdd.of_lim time2).mul hb)
  apply Close.of_gap (Bdd.const _)
  apply hu.agree
  filter_upwards [h.filter_mono nhdsWithin_le_nhds,he,pos] with t ht he hp
  rw [←he,ht]
  dsimp only [Jet.value,Jet.shape,Taylor.Motion.data,sq]
  field_simp
  ring

theorem turn {z T G : ℝ → ℝ} (hz : m.z.f =ᶠ[clock] z) (hT : m.T.f =ᶠ[clock] T)
    (hG : m.G.f =ᶠ[clock] G) : Turn z T G (leading m.slope) := by
  constructor
  · apply (jet m m.z_terms hz).eq
    · exact .of_forall (by intro t; simp [a,x,Jet.z])
    exact .of_forall (by intro t; unfold Jet.z leading; dsimp; ring)
  · apply (jet m m.T_terms hT).eq .rfl
    exact .of_forall (by intro t; unfold Jet.T leading L; dsimp; ring)
  · apply (jet m m.G_terms hG).eq
    · exact .of_forall (by intro t; unfold u Jet.G; dsimp; ring)
    exact .of_forall (by intro t; unfold Jet.G leading U; dsimp; ring)

end FourCycles.Cubic.Short

namespace FourCycles.Response.Traversal

open Set Filter Quarter.Taylor
open scoped Topology ContDiff

variable {M τ : ℝ → ℝ} {E : ℝ} (v : Traversal M τ E)

theorem short_turn (c : v.Continuation) :
    Cubic.Short.Turn v.z v.T v.G (Cubic.Short.leading (v.slope v.h)) := by
  obtain ⟨r⟩ := v.analyticResponses c
  let m := Physical.motion r (Physical.height v c)
  have hs : m.slope = v.slope v.h := by
    change Physical.row v 1 (r.X 0) = _
    rw [r.start.1,Physical.one v c]
  rw [←hs]
  exact Cubic.Short.turn m (r.actual.mono fun _ h => h.2.2.1)
    (r.actual.mono fun _ h => h.2.2.2.1) (r.actual.mono fun _ h => h.2.2.2.2)

end FourCycles.Response.Traversal
