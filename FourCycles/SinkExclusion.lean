module

public import FourCycles.NodeNormalized
public import FourCycles.ObliqueNeutral

@[expose] public section

/-!
# Exclusion of the remaining high indices (§10.5)

The negative chart uses the upper reference-slope test. In the
positive chart the pole inequality, the cubic slope profile and
the projection floor give strict attraction in reversed time.
-/

noncomputable section
open Set
namespace FourCycles.Oblique

namespace Lower
variable (u : Lower) (hb : 0 < u.b)

theorem scaled_pos {Γ : Orbit} (hΓ : u.p.field.PeriodicOrbit Γ)
    {m : Plane} (hm : m ∈ u.p.field.good) (hy : 0 < m.2) (hs : Surrounds Γ m)
    {z : Plane} (hz : z ∈ Γ ∨ Surrounds Γ z) : 0 < ((u.change hb).map z).2 := by
  rw [u.change_ordinate hb]
  exact div_pos (ordinate_pos _ _ u.hr u.hc.ne' hΓ hm hy hs hz) (u.small_pos hb)

theorem mark_location {m : Plane} (hm : u.p.field.attractingFocus m) (hy : 0 < m.2) :
    ((u.change hb).map m).2 ∈ Ioo 1 (u.params hb).K := by
  let e := u.change hb
  let a := e.map m
  have ha : 0 < a.2 := by
    rw [show a.2 = (chart u.p u.r m).2/u.small from u.change_ordinate hb m]
    exact div_pos (ordinate_mark_pos _ _ u.hr u.hc.ne' hm.1 hy) (u.small_pos hb)
  have ht : e.scale < 0 := by
    unfold e
    rw [change_scale]
    exact inv_lt_zero.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos u.hB) (u.small_pos hb))
  have he := (u.params hb).trace_at_zero (u.regular hb) a (e.equilibrium hm.1.1)
  change (u.params hb).field.trace ((u.change hb).map m)*a.2 = -((a.2-1)*(a.2-(u.params hb).K)) at he
  rw [u.change_trace hb] at he
  have hn : (a.2-1)*(a.2-(u.params hb).K) < 0 :=
    neg_pos.mp (he ▸ mul_pos (mul_pos_of_neg_of_neg ht hm.2) ha)
  rcases mul_neg_iff.mp hn with h | h
  · exact ⟨sub_pos.mp h.1,sub_neg.mp h.2⟩
  exact (((sub_pos.mp h.2).trans (sub_neg.mp h.1)).not_ge (u.regular hb).1.le).elim

include hb in
theorem unique_of_large (hbig : 2*(u.a-2)/5 ≤ u.b)
    {m : Plane} (hm : u.p.field.attractingFocus m) (hm' : 0 < m.2) :
    (u.p.field.nest m).encard ≤ 1 := by
  let v := u.params hb
  let e := u.change hb
  have h₀ : 1 < (e.map m).2 := (u.mark_location hb hm hm').1
  obtain ⟨hL,hU,hV,_⟩ := u.residues hb
  have hq : 1 < v.q := by rw [u.q_eq hb]; linarith [u.a_gt]
  have hj : 2*(v.q-2)/5 ≤ DoubleParams.Node.j v := by
    rw [u.q_eq hb,u.j_eq hb]; exact hbig
  rw [e.nest_count m]
  exact encard_le_one_iff_subsingleton.mpr (DoubleParams.Node.unique v (u.regular hb)
    hq hL hU hV (u.delta_pos hb).le hj h₀)

end Lower

theorem high_positive_no_four {p : Params} (hp : p.indefinite) (hq : 1/3 ≤ p.q)
    (hq' : p.q < 1/2) (hA : 2 < p.A) (hα : 0 < p.α) (hβ : p.θ < p.β)
    (hC : p.C < crit p) : ¬ p.four := by
  intro hf
  have hs := high_range hp hq hq' hA hα hβ
  have hr := p.saddleRange_of_positive hp.1 hp.2.2.1 hp.2.2.2
  obtain ⟨z,hz⟩ := Saddle.short_of_four p hr hf
  have hg := z.gap_of_short hr (by linarith) (sub_pos.mpr hp.2.2.2) hα hz
  obtain ⟨u,rfl,hr'⟩ := high_lower_exists hp hs hC
  obtain ⟨m,hm,hm',hc⟩ := hf
  have hh := u.unique_of_large (u.b_pos hg) (u.b_large hg hq).le hm' hm
  have ht : u.p.field.cyclesIn m upperHalfPlane ⊆ u.p.field.nest m := fun _ h => h.1.1
  exact (by norm_num : ¬ (4:ℕ∞) ≤ 1) (hc.trans ((encard_mono ht).trans hh))

/-- High-index sink test, including the endpoint one third. -/
theorem high_sink_no_four {p : Params} (hp : p.indefinite) (hne : p.nonexceptional)
    (hq : 1/3 ≤ p.q) (hq' : p.q < 1/2) (hA : 2 < p.A) (hα : 0 < p.α)
    (hβ : p.θ < p.β) : ¬ p.four := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact high_positive_no_four hp hq hq' hA hα hβ h
  · exact high_negative_no_four hp hq hq' hA hα hβ h

end FourCycles.Oblique
