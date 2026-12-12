module

public import FourCycles.RayVariation

@[expose] public section

/-!
# Horizontal variation at a neutral return, including at a weak focus

Only positivity of the two normalized coefficients and the positive
ordinate of the mark are needed here. The weight returns to one at
neutrality, even for a moving ray.
-/

namespace FourCycles.Variation

open Set Filter Restoration Confinement
open scoped Topology

noncomputable section

variable {p : Params} {a : Plane → Plane} {r : ℝ}

theorem Trajectory.off_of_rising (h : Trajectory p) (hq : 0 < h.Q 0) :
    ∃ t ∈ Icc 0 h.T, h.y t ≠ p.A := by
  by_contra! he
  have hm : 0 ∈ Icc 0 h.T := ⟨le_rfl,h.pos.le⟩
  have hn : HasDerivWithinAt h.y 0 (Icc 0 h.T) 0 :=
    (hasDerivAt_const 0 p.A).hasDerivWithinAt.congr he (he 0 hm)
  have du := uniqueDiffOn_Icc h.pos 0 hm
  exact hq.ne' (((h.y_rate 0 hm).hasDerivWithinAt.derivWithin du).symm.trans (hn.derivWithin du))

theorem Columns.horizontal {a b : ℝ} (v : Columns p a b) (hp : 0 < p.A ∧ 0 < p.q)
    (hq : 0 < v.path.Q 0) (hn : v.path.w v.path.T = 1) : 0 < b := by
  have hpos := v.path.horizontal_pos_general hp (v.path.off_of_rising hq) hn
  have hr : 0 < v.normal := neg_pos.mpr v.orientation
  have hb : v.normal * b = v.path.horizontal := by
    simpa only [Columns.normal,hn,one_mul,zero_add,zero_mul,add_zero,sub_self] using
      v.second.integrated_general hp
  exact pos_of_mul_pos_right (hb.symm ▸ hpos) hr.le

/-- A positive change of the horizontal constant moves a neutral
fixed point outwards, also when the trace at the mark vanishes. -/
theorem ray_horizontal (ha₀ : 0 < p.A) (hq : 0 < p.q) (ha : AnalyticAt ℝ a 0)
    (he : p.field.eval (a 0) = 0) (hy : 0 < (a 0).2) (hr : HasRay p.field (a 0) r)
    (h0 : delta p.field (a 0) r = 0) (h1 : deriv (delta p.field (a 0)) r = 0) :
    0 < Db (ray p a) r := by
  have hs : Restoration.slice (ray p a) 0 = delta p.field (a 0) := by ext; simp [Restoration.slice,ray]
  rw [←hs] at h0 h1
  obtain ⟨g,hg⟩ := ray_germ_at ha hy he hr h0
  obtain ⟨L,hT,hg'⟩ := g.loop
  obtain ⟨w⟩ := g.window hT hg'
  have hh := w.regular
  have h : Regular w.maps p (ray p a) (r,0) := hh
  have hm := h.multiplier h0
  rw [radial_eq (h.ddisp.differentiableAt (by norm_num)),h1,add_zero,mul_one] at hm
  have hv : 0 < (hh.columns h0).path.Q 0 := by
    change 0 < ((shift p 0).field.eval (w.maps.z (0,point r 0))).2
    rw [shift_zero,hh.start.self_of_nhds]
    change 0 < (p.field.eval g.start).2
    rw [hg]
    exact launch_positive he hy hr.pos
  exact (hh.columns h0).horizontal ⟨ha₀,hq⟩ hv hm

end
end FourCycles.Variation
