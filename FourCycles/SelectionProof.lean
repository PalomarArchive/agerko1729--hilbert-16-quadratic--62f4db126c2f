module

public import FourCycles.WeakMaximum
public import FourCycles.WeakMatch
public import FourCycles.SaddleRayCurve

@[expose] public section

/-!
# The selection implication (Theorem 5.16)

Strict duration-derivative order gives strictly positive curvature
at every neutral regular return of the remaining cubic weak marks.
The signed restoration argument therefore excludes zero trace at a
maximizing coefficient.
-/

namespace FourCycles
open Set Confinement
noncomputable section

private theorem Saddle.RayData.low_height {p : Params} {H : p.saddleRange} {m : Plane} {r : ℝ}
    (d : Saddle.RayData p H m r) : 0 < (Saddle.Measure.lower p).y d.i.v.h := by
  have he : d.i.v.h = p.A-d.v.rows.l := d.i.height
  rw [he]
  change 0 < p.A+(-1)*(p.A-d.v.rows.l)
  linarith only [d.v.rows.low]

theorem Saddle.RayData.neutral_weak {p : Params} {H : p.saddleRange} {w : Saddle.Shape p}
    {m : Plane} {r : ℝ} (d : Saddle.RayData p H m r) (hp : LimitBounds p) (hw : Saddle.CubicWeak w)
    (hz : p.α = 0) (hn : deriv (rayReturn p.field m) r = 1) :
    0 < iteratedDeriv 2 (rayReturn p.field m) r := by
  apply d.curvature_pos hn
  exact Saddle.Measure.strict hp hw hz d.o d.i d.low_height (d.duration hn)
    (d.s.i.landing.trans d.s.o.landing.symm)

theorem Confinement.delta_second {F : Field} {m : Plane} {r : ℝ}
    (hr : HasRay F m r) (hm : F.eval m = 0) :
    iteratedDeriv 2 (delta F m) r = iteratedDeriv 2 (rayReturn F m) r :=
  displacement_higher (P := rayReturn F m) (r := r) (n := 2) le_rfl
    (hr.regular hm).1.contDiffAt

theorem Confinement.weak_regular {p : Params} {w : Saddle.Shape p} {m : Plane} {r : ℝ}
    (hp : LimitBounds p) (hw : Saddle.CubicWeak w) (hz : p.α = 0)
    (hm : p.field.eval m = 0) (hy : 0 < m.2) (hr : HasRay p.field m r)
    (h₀ : delta p.field m r = 0) (h₁ : deriv (delta p.field m) r = 0) :
    0 < iteratedDeriv 2 (delta p.field m) r := by
  have hfix : rayReturn p.field m r = r := sub_eq_zero.mp h₀
  have hneutral : deriv (rayReturn p.field m) r = 1 :=
    sub_eq_zero.mp ((delta_eq hr hm).symm.trans h₁)
  have hhit := hr.hit
  rw [hfix] at hhit
  obtain ⟨d⟩ := Saddle.ray_data p (Saddle.WeakPower.region hp) hm hy hr.pos hhit
  rw [delta_second hr hm]
  exact d.neutral_weak hp hw hz hneutral

theorem Confinement.weak_test : WeakTest := fun _ hp hweak _ hw _ hr h₀ h₁ =>
  Confinement.weak_regular hp hw hweak.zero hweak.eval hweak.pos hr h₀ h₁

theorem selection : Selection := Confinement.selection_of_weak Confinement.weak_test

end
end FourCycles
