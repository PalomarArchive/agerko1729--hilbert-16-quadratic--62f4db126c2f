module

public import FourCycles.RayCurve
public import FourCycles.DoubleSecondary

@[expose] public section

/-! # Restoring and secondary slope signs on a marked physical ray -/

open Set
noncomputable section
namespace FourCycles.DoubleParams
namespace RayData

variable {p : DoubleParams} {hp : p.regular} {m : Plane} {r : ℝ} (d : p.RayData hp m r)

theorem restoring (hm : p.field.eval m = 0) (hK : p.K < m.2) :
    ∀ y ∈ Ico d.v.rows.l m.2, 0 < p.chart.R y := by
  let L := (Conjugacy.same p.field).tour d.w.L
  have hz : L.z = d.w.L.z := by ext t : 1; change d.w.L.z (1*t) = _; rw [one_mul]
  have hpos := Perko.Chart.visit_high (p := p.chart) d.w (zero_lt_one.trans (hp.1.trans hK))
  have hs := Perko.Chart.visit_mark (p := p.chart) d.w hm
  obtain ⟨s⟩ := Perko.Chart.frame.nonempty_span L p.chart.hor_T
  have hlow : (L.z s.a).2 ≤ d.v.rows.l := by
    have hi := s.lo (d.v.rows.u d.v.rows.l)
    simp only [Perko.Chart.height] at hi
    exact hi.trans_eq (d.v.rows.uy _ (left_mem_Icc.mpr d.v.rows.lh.le))
  have hv := (Perko.Chart.restoring_signs L (fun t => by rw [hz]; exact hpos t)
    s m (by rw [hz]; exact hs) hm).1
  exact fun y hy => hv y ⟨hlow.trans hy.1,hy.2⟩

theorem secondary_slope (hm : p.field.eval m = 0) (hK : p.K < m.2)
    (hQ : p.q < 0) (hL : p.L ≤ 0) (hu : 0 < p.U) :
    ∀ y ∈ Ico d.v.rows.l 1, p.slope y < 1/4 := by
  intro y hy
  have hy' := d.v.rows.low.trans_le hy.1
  have hd : 0 < p.D y :=
    mul_pos (p.S_pos hy') (div_pos (d.restoring hm hK y ⟨hy.1,hy.2.trans (hp.1.trans hK)⟩)
      (p.A_low hp.1 hy.2))
  exact (p.low_secondary_slope hp hQ hL hu ⟨hy',hy.2⟩ hd).trans (p.gamma_lt hp)

end RayData

end FourCycles.DoubleParams
