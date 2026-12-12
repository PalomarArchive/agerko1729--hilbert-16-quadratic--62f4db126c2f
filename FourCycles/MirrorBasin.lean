module

public import FourCycles.CubicMirrorShape

@[expose] public section

/-!
# The first rising crossing of the reflected affine level

Sliding the right section preserves the peak and the curvature
test on the descending branch. The critical section leaves
only one possible downward crossing of the level in height.
-/

namespace FourCycles.Cubic.Reflected
open Response.Order Set Filter
open scoped Topology
noncomputable section
variable {r t a b γ K d : ℝ} {p : Profile r} {q : Profile t}

theorem Right.cut_line (h : Right p.toWave γ K d)
    (he : ∀ x ∈ Ioo 0 (min K (p.U 0)), p.S x < γ)
    (hx : ∃ x ∈ Ioo 0 (p.U 0), γ < p.S x) :
    ∃ B, 0 < B ∧ B < min d (p.U 0) ∧ p.S B = γ ∧
      (∀ x ∈ Ioo 0 B, p.S x < γ) ∧ Right p.toWave γ B d := by
  obtain ⟨x,hx,hx'⟩ := hx
  have hk : K < x := lt_of_not_ge (fun hn => hx'.not_ge (h.ceiling x (Ioo_subset_Ioc_self hx) hn))
  have hk' := hk.trans hx.2
  let z := min x d
  have hK : K ≤ z := le_min hk.le h.start
  have hhigh : γ < p.S z := by
    rcases le_total x d with hn|hn
    · rwa [show z = x from min_eq_left hn]
    rw [show z = d from min_eq_right hn]
    exact hx'.trans_le (h.anti.antitoneOn ⟨le_rfl,hn.trans hx.2.le⟩ ⟨hn,hx.2.le⟩ hn)
  have hz : z ∈ Icc K (min d (p.U 0)) :=
    ⟨hK,le_min (min_le_right _ _) ((min_le_left _ _).trans hx.2.le)⟩
  have hc : ContinuousOn p.S (Icc K z) := fun _ ht => (h.smooth _
    ⟨h.low.trans_le ht.1,ht.2.trans (hz.2.trans (min_le_right _ _))⟩).continuousAt.continuousWithinAt
  obtain ⟨B,hB,hB'⟩ := intermediate_value_Icc hK hc ⟨h.ceiling K ⟨h.low,hk'.le⟩ le_rfl,hhigh.le⟩
  have hd := (hB.2.lt_of_ne (fun hh => hhigh.ne' (hh ▸ hB'))).trans_le hz.2
  have hb := h.low.trans_le hB.1
  have hl (y : ℝ) (hy : y ∈ Ioo 0 B) : p.S y < γ := by
    rcases lt_or_ge y K with hh | hh
    · exact he y ⟨hy.1,lt_min hh (hh.trans hk')⟩
    rw [←hB']
    exact h.rises ⟨hh,(hy.2.trans hd).le⟩ ⟨hB.1,hd.le⟩ hy.2
  refine ⟨B,hb,hd,hB',hl,hb,(hd.trans_le (min_le_left _ _)).le,h.force,?_,h.smooth,
    h.rises.mono (Icc_subset_Icc_left hB.1),h.falls,h.convex⟩
  intro x hx hv
  rcases hv.lt_or_eq with hv|rfl
  · exact (hl x ⟨hx.1,hv⟩).le
  exact hB'.le

theorem Right.switch_down (h : Right p.toWave γ K d) (hK : p.S K = γ)
    (hx : K < a) (hy : a < b) (hz : b ≤ p.U 0) (hs : γ < p.S b) : γ ≤ p.S a := by
  rcases le_total a d with hu|hu
  · have hi : a ≤ min d (p.U 0) := le_min hu (hy.le.trans hz)
    exact (hK.symm.trans_lt (h.rises ⟨le_rfl,hx.le.trans hi⟩ ⟨hx.le,hi⟩ hx)).le
  exact (hs.trans (h.anti ⟨hu,hy.le.trans hz⟩ ⟨hu.trans hy.le,hz⟩ hy)).le

theorem Right.switch_up (h : Right p.toWave γ K d) (hx : 0 < a) (hy : a < b)
    (hz : b ≤ min d (p.U 0)) (hs : p.S b < γ) : p.S a ≤ γ := by
  rcases le_total a K with hu|hu
  · exact h.ceiling a ⟨hx,hy.le.trans (hz.trans (min_le_right _ _))⟩ hu
  exact ((h.rises ⟨hu,hy.le.trans hz⟩ ⟨hu.trans hy.le,hz⟩ hy).trans hs).le

theorem Right.shift (h : Right p.toWave γ K d) (ha : 0 ≤ a) (hk : a < K)
    (hb : q.U 0+a ≤ p.U 0)
    (hW : q.W=fun x => p.W (x+a)) (hS : q.S=fun x => p.S (x+a)) :
    Right q.toWave γ (K-a) (d-a) := by
  have hv {x : ℝ} (hx : x ∈ Ioc 0 (q.U 0)) : x+a ∈ Ioc 0 (p.U 0) :=
    ⟨add_pos_of_pos_of_nonneg hx.1 ha,(add_le_add_left hx.2 _).trans hb⟩
  refine ⟨sub_pos.mpr hk,sub_le_sub_right h.start _,?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    rw [hW]
    exact h.force _ ⟨add_pos_of_pos_of_nonneg hx.1 ha,(add_lt_add_left hx.2 _).trans_le hb⟩
  · intro x hx hl
    rw [hS]
    exact h.ceiling _ (hv hx) (le_sub_iff_add_le.mp hl)
  · intro x hx
    rw [hS]
    exact (h.smooth _ (hv hx)).comp x (contDiffAt_id.add contDiffAt_const)
  · have hv' {x : ℝ} (hx : x ∈ Icc (K-a) (min (d-a) (q.U 0))) :
        x+a ∈ Icc K (min d (p.U 0)) :=
      ⟨sub_le_iff_le_add.mp hx.1,le_min (le_sub_iff_add_le.mp (hx.2.trans (min_le_left _ _)))
        ((add_le_add_left (hx.2.trans (min_le_right _ _)) _).trans hb)⟩
    rw [hS]; exact fun _ hx _ hy hh => h.rises (hv' hx) (hv' hy) (add_lt_add_left hh _)
  · intro x hx
    rw [hS,deriv_comp_add_const]
    exact h.falls (x+a) ⟨sub_lt_iff_lt_add.mp hx.1,(add_le_add_left hx.2 _).trans hb⟩
  intro x hx hu
  have he : power ∘ q.S = fun x => (power ∘ p.S) (x+a) := by rw [hS]; rfl
  rw [he,iteratedDeriv_comp_add_const]
  rw [hS] at hu
  exact h.convex (x+a) ⟨sub_lt_iff_lt_add.mp hx.1,(add_le_add_left hx.2 _).trans hb⟩ hu

end
end FourCycles.Cubic.Reflected
