module

public import FourCycles.Mechanical
public import FourCycles.MarkPersistence
public import FourCycles.Peaks

@[expose] public section

/-!
# Restoring force on the entire upper projection (Lemma 2.5)

The second component of the chart is `xy + g`. The horizontal
nullcline has a unique point at each positive ordinate. The horizontal
velocity on it is strictly positive below the mark and strictly
negative above the mark, up to and including both extreme turns.
-/

namespace FourCycles.Perko.Chart

noncomputable section

open Filter Set
open scoped Topology

theorem hor_T (p : Chart) : p.field.T frame.v = 0 := by
  simp [field, Field.T, frame, Field.quad, Poly.quad, Poly.eval]

theorem field_nullcline (p : Chart) {y : ℝ} (h : y ≠ 0) :
    p.field.eval (-p.g / y,y) = (p.R y,0) := by
  apply Prod.ext
  · rfl
  simp [Field.eval, field, Poly.eval, h]

theorem hor_force (p : Chart) {r : ℝ} (hr : 0 < r) :
    frame.turnAccel p.field r = r * p.R r := by
  have hs : frame.slope p.field r = r := by
    simp [Frame.slope, frame, Frame.point, Field.rotation, Poly.tangent, Poly.dx, field]
  have hf : frame.foot p.field r = (-p.g / r, r) := by
    rw [Frame.foot, hs, height]
    simp [Frame.point, frame, Field.eval, Poly.eval, field]
  rw [Frame.turnAccel, hs, hf, p.field_nullcline hr.ne']
  simp [Frame.x, wedge, frame]

variable {p : Chart} (L : Loop p.field)

/-- On the full projection the only possible zero of R is the mark. -/
theorem restoring_signs (hy : ∀ t, 0 < (L.z t).2)
    (S : frame.Span L) (m : Plane) (hm : Surrounds (range L.z) m) (he : p.field.eval m = 0) :
    (∀ r ∈ Ico (L.z S.a).2 m.2, 0 < p.R r) ∧
      (∀ r ∈ Ioc m.2 (L.z S.b).2, p.R r < 0) := by
  let l := (L.z S.a).2
  let h := (L.z S.b).2
  have hl : 0 < l := hy S.a
  have hh : 0 < h := hy S.b
  have hT := hor_T p
  have hb := S.bottom_force hT
  have ht := S.top_force hT
  rw [Perko.Chart.height, hor_force p hl] at hb
  rw [Perko.Chart.height, hor_force p hh] at ht
  have hp : 0 < p.R l := pos_of_mul_pos_right hb hl.le
  have hn : p.R h < 0 := neg_of_mul_neg_right ht hh.le
  have hmc : m.2 ∈ Ioo l h := by
    obtain ⟨⟨s,hs⟩,⟨t,ht⟩⟩ := frame.surrounds_level hm
    simpa only [Perko.Chart.height] using! And.intro ((S.lo s).trans_lt hs) (ht.trans_le (S.hi t))
  have hc : ContinuousOn p.R (Icc l h) := by
    intro y hy
    have hn : y ≠ 0 := (hl.trans_le hy.1).ne'
    apply ContinuousAt.continuousWithinAt
    unfold R Poly.eval
    fun_prop
  have hu (y : ℝ) (hy : y ∈ Icc l h) (hr : p.R y = 0) : y = m.2 := by
    let z : Plane := (-p.g / y, y)
    have hz : p.field.eval z = 0 := by rw [p.field_nullcline (hl.trans_le hy.1).ne', hr]; rfl
    have hh' : ∃ t, frame.y (L.z t) = frame.y z := by
      simp only [Perko.Chart.height]
      exact intermediate_value_univ S.a S.b L.continuous.snd hy
    exact congrArg Prod.snd (enclosed_unique (frame.projected_enclosed hT L hz hh') hz hm he)
  constructor
  · intro y hY
    by_contra! hd
    have hh : Icc l y ⊆ Icc l h := Icc_subset_Icc_right (hY.2.trans hmc.2).le
    obtain ⟨x,hx,he⟩ := intermediate_value_Icc' hY.1 (hc.mono hh) ⟨hd, hp.le⟩
    exact (hx.2.trans_lt hY.2).ne (hu x (hh hx) he)
  · intro y hY
    by_contra! hd
    have hh : Icc y h ⊆ Icc l h := Icc_subset_Icc_left (hmc.1.trans hY.1).le
    obtain ⟨x,hx,he⟩ := intermediate_value_Icc' hY.2 (hc.mono hh) ⟨hn.le, hd⟩
    exact (hY.1.trans_le hx.1).ne' (hu x (hh hx) he)

end
end FourCycles.Perko.Chart
