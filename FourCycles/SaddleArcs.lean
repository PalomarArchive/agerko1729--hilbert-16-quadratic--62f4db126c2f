module

public import FourCycles.Arcs
public import FourCycles.MechanicalArcs

@[expose] public section

/-!
# From an upper periodic orbit to two regular excursions (§§2 and 10)

No isolation, hyperbolicity or extra return hypotheses enter the
construction. The unique zero of the restoring force comes from the
closed-projection theorem. The mechanical energy forces the two turns
to lie strictly on opposite sides of the damping section.
-/

namespace FourCycles.Saddle

noncomputable section

open Filter Set
open scoped Topology

abbrev hor := Perko.Chart.frame
def chart (p : Params) : Perko.Chart := ⟨p.q, 1, p.C, 1 - p.A, p.e, p.j, p.A / (1 + 2*p.q)⟩

@[simp] theorem chart_field (p : Params) : (chart p).field = p.field := rfl

theorem hor_T (p : Params) : p.field.T hor.v = 0 := by simp [Params.field_T, hor, Perko.Chart.frame]

theorem chart_R (p : Params) (y : ℝ) : (chart p).R y = p.R y := by
  have he : -(chart p).g / y = p.xNull y := by
    rw [p.xNull_eq]
    simp [chart, Params.t, div_eq_mul_inv]
  rw [Perko.Chart.R, he, chart_field]
  unfold Params.R Params.field Poly.eval
  dsimp
  ring

theorem hor_force (p : Params) {r : ℝ} (hr : 0 < r) :
    hor.turnAccel p.field r = r * p.R r := by
  simpa only [chart_field, chart_R] using (chart p).hor_force hr

theorem chart_damping (p : Params) {y : ℝ} (hy : 0 < y) (hq : 1 + 2*p.q ≠ 0) :
    (chart p).damping y = p.h y := by
  dsimp [chart, Perko.Chart.damping, Params.h]
  field_simp
  ring

variable {p : Params} (L : Loop p.field)

private theorem straddles (hq : 1 + 2*p.q ≠ 0) (hy : ∀ t, 0 < (L.z t).2)
    (S : hor.Span L) : (L.z S.a).2 < p.A ∧ p.A < (L.z S.b).2 := by
  let l : Loop (chart p).field := L
  obtain ⟨E, hp, he⟩ := Perko.Chart.periodic_energy l
  let D := fun s => p.h (L.z s).2 * (Perko.Chart.scaled l s)^2
  have hd (s : ℝ) : HasDerivAt E (D s) s := by
    rw [show D s = (chart p).damping (Perko.Chart.y l s) * (Perko.Chart.scaled l s)^2 from
      congrArg (fun x => x * (Perko.Chart.scaled l s)^2) (chart_damping p (hy s) hq).symm]
    exact he s
  obtain ⟨s, ha, hb⟩ := exists_between S.ab
  have hs : s ∈ Icc S.a S.b := ⟨ha.le, hb.le⟩
  have hv : Perko.Chart.scaled l s ≠ 0 := by
    apply mul_ne_zero (Real.exp_ne_zero _)
    have hv := S.up s ⟨ha,hb⟩
    rw [Perko.Chart.height] at hv
    have hh := (Perko.Chart.y_velocity l s).unique (show
      HasDerivAt (Perko.Chart.y l) (p.field.eval (L.z s)).2 s from (L.ode s).snd)
    exact right_ne_zero_of_mul (hh.trans_ne hv.ne')
  have low : (L.z S.a).2 < (L.z s).2 := by
    simpa only [Perko.Chart.height] using S.mono ⟨le_rfl, S.ab.le⟩ hs ha
  have high : (L.z s).2 < (L.z S.b).2 := by
    simpa only [Perko.Chart.height] using S.mono hs ⟨S.ab.le,le_rfl⟩ hb
  have zero (h : Monotone E ∨ Antitone E) : p.h (L.z s).2 = 0 := by
    have hm : IsLocalMax E s := Eventually.of_forall fun t => by
      obtain ⟨v, hv, he⟩ := hp.exists_mem_Ioc l.pos t s
      rw [he]
      rcases h with h | h
      · exact (h hv.2).trans_eq (hp s)
      · exact h hv.1.le
    exact (mul_eq_zero.mp (hm.hasDerivAt_eq_zero (hd s))).resolve_right (pow_ne_zero _ hv)
  have impossible (h : Monotone E ∨ Antitone E) : (L.z s).2 = p.A := by
    have he := zero h
    rw [Params.h, div_eq_zero_iff] at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp (he.resolve_right (hy s).ne')).resolve_right
      (by linarith only [hy s]))
  constructor
  · by_contra! h
    have ho : Monotone E := by
      apply monotone_of_deriv_nonneg (fun s => (hd s).differentiableAt)
      intro t
      rw [(hd t).deriv]
      have ht := S.lo t
      simp only [Perko.Chart.height] at ht
      exact mul_nonneg (div_nonneg (mul_nonneg (sub_nonneg.mpr (h.trans ht))
        (by linarith only [hy t])) (hy t).le) (sq_nonneg _)
    linarith only [impossible (Or.inl ho), low, h]
  · by_contra! h
    have ho : Antitone E := by
      apply antitone_of_deriv_nonpos (fun s => (hd s).differentiableAt)
      intro t
      rw [(hd t).deriv]
      have ht := S.hi t
      simp only [Perko.Chart.height] at ht
      exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ht.trans h))
          (by linarith only [hy t])) (hy t).le) (sq_nonneg _)
    linarith only [impossible (Or.inr ho), high, h]

/-- On the full projection the only possible zero of R is the mark. -/
theorem restoring_signs (_hq : 1 + 2*p.q ≠ 0) (hy : ∀ t, 0 < (L.z t).2)
    (S : hor.Span L) (m : Plane) (hm : Surrounds (range L.z) m) (he : p.field.eval m = 0) :
    (∀ r ∈ Ico (L.z S.a).2 m.2, 0 < p.R r) ∧
      (∀ r ∈ Ioc m.2 (L.z S.b).2, p.R r < 0) := by
  simpa only [chart_R] using
    Perko.Chart.restoring_signs (p := chart p) L hy S m hm he

theorem upper_twoArcs (hA : 0 < p.A) (hq : 1 + 2*p.q ≠ 0) (hy : ∀ t, 0 < (L.z t).2) :
    Nonempty (TwoArcs p L) := by
  obtain ⟨S⟩ := hor.nonempty_span L (hor_T p)
  have hs := straddles L hq hy S
  obtain ⟨m,he,hm⟩ := L.encloses
  obtain ⟨hl,hr⟩ := restoring_signs L hq hy S m hm he
  have hmc : m.2 ∈ Ioo (L.z S.a).2 (L.z S.b).2 := by
    obtain ⟨⟨s,h⟩,⟨t,h'⟩⟩ := hor.surrounds_level hm
    simpa only [Perko.Chart.height] using! And.intro ((S.lo s).trans_lt h) (h'.trans_le (S.hi t))
  refine ⟨⟨S.a, S.b, S.c, S.ab, S.bc, S.closed, S.periodic, ?_, ?_, ?_, ?_, hs, hy,
    hl _ ⟨le_rfl,hmc.1⟩, hr _ ⟨hmc.2,le_rfl⟩, ?_, ?_⟩⟩
  · simpa only [Perko.Chart.height] using S.up
  · simpa only [Perko.Chart.height] using S.down
  · simpa only [Perko.Chart.height] using S.bottom
  · simpa only [Perko.Chart.height] using S.top
  · intro hα y hY
    have hma : m.2 ≤ p.A := by
      by_contra! hn
      exact hα.not_ge (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hl _ ⟨hs.1.le,hn⟩).le)
        (by linarith))
    exact hr _ ⟨hma.trans_lt hY.1, hY.2⟩
  · intro hα y hY
    have hma : p.A ≤ m.2 := by
      by_contra! hn
      exact hα.not_gt (div_pos (neg_pos.mpr (hr _ ⟨hn,hs.2.le⟩)) (by linarith))
    exact hl _ ⟨hY.1, hY.2.trans_le hma⟩

theorem nonempty_twoArcs_of_range {p : Params} (hA : 0 < p.A) (hq : 1 + 2*p.q ≠ 0)
    (L : Loop p.field) {a : Plane} (ha : 0 < a.2) (hs : Surrounds (range L.z) a) :
    Nonempty (TwoArcs p L) := by
  apply upper_twoArcs L hA hq
  rcases Perko.Chart.half_plane (c := chart p) L with h | h
  · exact h
  obtain ⟨s,hg⟩ := (hor.surrounds_level hs).2
  simp only [Perko.Chart.height] at hg
  exact ((ha.trans hg).not_gt (h s)).elim

theorem nonempty_twoArcs {p : Params} (hp : p.indefinite ∨ p.oneDirection)
    (L : Loop p.field) {a : Plane} (ha : 0 < a.2) (hs : Surrounds (range L.z) a) :
    Nonempty (TwoArcs p L) := by
  have hA : 0 < p.A := hp.elim (fun h => h.1) (fun h => h.1)
  have hq : 1 + 2*p.q ≠ 0 := by
    rcases hp with hp | hp
    · linarith [hp.2.2.1]
    · intro h; apply hp.2.2.1; linarith
  exact nonempty_twoArcs_of_range hA hq L ha hs

end
end FourCycles.Saddle
