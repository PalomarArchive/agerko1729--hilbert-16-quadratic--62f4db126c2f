module

public import FourCycles.LocalCycles

@[expose] public section

/-! # The positive branch of the signed radius displacement -/

namespace FourCycles.Confinement
open Set Filter
open scoped Topology
noncomputable section
variable {F : Field} {a : Plane}

theorem scale_hit {r y : ℝ} (hr : 0 < r) (he : F.eval a = 0)
    (h : (zoom F a r).FirstHit Rotation.ray (1,0) (y,0)) :
    F.FirstHit (markRay a) (launch a r) (launch a (r*y)) := by
  obtain ⟨T,hT,z,h₀,h₁,hder,hno⟩ := h
  refine ⟨T,hT,fun t => a + r • z t,by simp [h₀,launch],by simp [h₁,launch],
    fun t ht => zoom_ode he (hder t ht),?_⟩
  intro t ht hm
  have hx := markRay_iff.mp hm
  rw [add_sub_cancel_left] at hx
  apply hno t ht
  exact ⟨pos_of_mul_pos_right hx.1 hr.le,(mul_eq_zero.mp hx.2).resolve_left hr.ne'⟩

theorem Signed.physical (H : Signed F a) :
    ∀ᶠ w in 𝓝 (origin F a), 0 < w.2 → (Flow.field w.1.1).eval w.1.2 = 0 →
      rayReturn (Flow.field w.1.1) w.1.2 w.2 - w.2 = w.2 * Signed.gap H w := by
  have hh := H.first
  rw [← Signed.init] at hh
  filter_upwards [start_smooth.continuous.continuousAt.eventually hh] with w hw hr he
  obtain ⟨⟨hx,hy⟩,hh⟩ := hw ⟨zero_lt_one,rfl⟩
  change (zoom (Flow.field w.1.1) w.1.2 w.2).FirstHit Rotation.ray (1,0) (Signed.endOf H w) at hh
  have hu : Signed.endOf H w = ((Signed.endOf H w).1,0) := Prod.ext rfl hy
  change 0 < (Signed.endOf H w).1 at hx
  rw [hu] at hh
  rw [rayReturn_eq (mul_pos hr hx) (scale_hit hr he hh)]
  unfold Signed.gap
  ring

/-- Outward displacement has a nonzero asymptotic coefficient
with the sign of the first nonvanishing obstruction. -/
theorem LyapOrder.displacement {n : ℕ} (P : LyapOrder F a n) (h : ZeroTrace F a)
    (he : F.eval a = 0) :
    ∃ g : ℝ → ℝ, ContinuousAt g 0 ∧ g 0 = turnTime F a * P.c / P.K (0,1) ∧
      ∀ᶠ r in 𝓝[>] (0:ℝ), rayReturn F a r - r = r^(n+1)*g r := by
  obtain ⟨H⟩ := h.sectionFlow
  obtain ⟨g,hg,hc,hh⟩ := P.leading h H
  refine ⟨g,hg,hc,?_⟩
  have ht : Tendsto (LyapOrder.atRad F a) (𝓝[>] 0) (𝓝 (origin F a)) :=
    LyapOrder.rad_cont.continuousAt.mono_left nhdsWithin_le_nhds
  filter_upwards [ht.eventually (Signed.physical H),hh.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with r hr hr' hrp
  have he' : rayReturn F a r - r = r * Signed.gap H (LyapOrder.atRad F a r) := hr hrp he
  rw [he',hr',pow_succ]
  ring


end
end FourCycles.Confinement
