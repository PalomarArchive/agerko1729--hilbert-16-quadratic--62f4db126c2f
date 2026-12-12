module

public import FourCycles.AffineClock

@[expose] public section

/-! # The first descending crossing of the affine slope -/

namespace FourCycles.Cubic.Ordinary
open Response.Order Set Filter
open scoped Topology
noncomputable section
variable {r t a b c γ μ K d : ℝ} {p : Wave r} {q : Wave t}

theorem Interior.cut_line (h : Interior p γ K d) (hl : μ ≤ γ)
    (he : ∀ x ∈ Ioo 0 (min K (p.U 0)), μ < p.S x)
    (hx : ∃ x ∈ Ioo 0 (p.U 0), p.S x < μ) :
    ∃ B, 0 < B ∧ B < min d (p.U 0) ∧ (∀ x ∈ Ioo 0 B, μ < p.S x) ∧ Interior p μ B d := by
  obtain ⟨x,hx,hx'⟩ := hx
  have hk : K<x := lt_of_not_ge (fun hn => hx'.not_ge (hl.trans (h.floor x (Ioo_subset_Ioc_self hx) hn)))
  have hk' := hk.trans hx.2
  let z := min x d
  have hK : K ≤ z := le_min hk.le h.start
  have hlow : p.S z < μ := by
    rcases le_total x d with hn|hn
    · rwa [show z=x from min_eq_left hn]
    rw [show z=d from min_eq_right hn]
    exact (h.rising.monotoneOn ⟨le_rfl,hn.trans hx.2.le⟩ ⟨hn,hx.2.le⟩ hn).trans_lt hx'
  have hz : z ∈ Icc K (min d (p.U 0)) :=
    ⟨hK,le_min (min_le_right _ _) ((min_le_left _ _).trans hx.2.le)⟩
  have hu := h.level hk'
  obtain ⟨B,hB,hB'⟩ := intermediate_value_Icc' hK
    (h.cont.mono (fun _ ht => ⟨h.low.trans_le ht.1,ht.2.trans (hz.2.trans (min_le_right _ _))⟩))
    ⟨hlow.le,hl.trans_eq hu.symm⟩
  have hd := (hB.2.lt_of_ne (fun he => hlow.ne (he ▸ hB'))).trans_le hz.2
  have hb := h.low.trans_le hB.1
  have hp (x : ℝ) (hx : x ∈ Ioo 0 B) : μ < p.S x := by
    rcases lt_or_ge x K with hh | hh
    · exact he x ⟨hx.1,lt_min hh (hh.trans hk')⟩
    rw [←hB']
    exact h.falling ⟨hh,(hx.2.trans hd).le⟩ ⟨hB.1,hd.le⟩ hx.2
  refine ⟨B,hb,hd,hp,hb,(hd.trans_le (min_le_left _ _)).le,?_,fun _ => hB',h.cont,
    h.falling.mono (Icc_subset_Icc_left hB.1),h.rising,h.convex⟩
  intro x hx hv
  rcases hv.lt_or_eq with hv|rfl
  · exact (hp x ⟨hx.1,hv⟩).le
  exact hB'.ge

theorem Interior.switch_up (h : Interior p γ K d) (hx : K < a) (hy : a < b)
    (hz : b ≤ p.U 0) (hs : p.S b < γ) : p.S a ≤ γ := by
  have hb := hx.trans (hy.trans_le hz)
  rcases le_total a d with hu|hu
  · have hi : a ≤ min d (p.U 0) := le_min hu (hy.le.trans hz)
    exact ((h.falling ⟨le_rfl,hx.le.trans hi⟩ ⟨hx.le,hi⟩ hx).trans_eq (h.level hb)).le
  exact ((h.rising ⟨hu,hy.le.trans hz⟩ ⟨hu.trans hy.le,hz⟩ hy).trans hs).le

theorem Interior.switch_down (h : Interior p γ K d) (hx : 0 < a) (hy : a < b)
    (hz : b ≤ min d (p.U 0)) (hs : γ < p.S b) : γ ≤ p.S a := by
  rcases le_total a K with hu|hu
  · exact h.floor a ⟨hx,hy.le.trans (hz.trans (min_le_right _ _))⟩ hu
  exact (hs.trans (h.falling ⟨hu,hy.le.trans hz⟩ ⟨hu.trans hy.le,hz⟩ hy)).le

theorem Interior.shift (h : Interior p γ K d) (ha : 0 ≤ a) (hk : a < K)
    (hb : q.U 0+a ≤ p.U 0)
    (hW : q.W=fun x => p.W (x+a)) (hS : q.S=fun x => p.S (x+a)) :
    Interior q γ (K-a) (d-a) := by
  have hv {x : ℝ} (hx : x ∈ Ioc 0 (q.U 0)) : x+a ∈ Ioc 0 (p.U 0) :=
    ⟨add_pos_of_pos_of_nonneg hx.1 ha,(add_le_add_left hx.2 _).trans hb⟩
  refine ⟨sub_pos.mpr hk,sub_le_sub_right h.start _,?_,?_,?_,?_,?_,?_⟩
  · intro x hx hl
    rw [hS]
    exact h.floor _ (hv hx) (le_sub_iff_add_le.mp hl)
  · intro hx
    simp only [hS,sub_add_cancel]
    exact h.level ((sub_lt_iff_lt_add.mp hx).trans_le hb)
  · rw [hS]
    exact h.cont.comp (continuousOn_id.add continuousOn_const) (fun _ hx => hv hx)
  · have hv' {x : ℝ} (hx : x ∈ Icc (K-a) (min (d-a) (q.U 0))) :
        x+a ∈ Icc K (min d (p.U 0)) :=
      ⟨sub_le_iff_le_add.mp hx.1,le_min (le_sub_iff_add_le.mp (hx.2.trans (min_le_left _ _)))
        ((add_le_add_left (hx.2.trans (min_le_right _ _)) _).trans hb)⟩
    rw [hS]; exact fun _ hx _ hy hh => h.falling (hv' hx) (hv' hy) (add_lt_add_left hh _)
  · have hv' {x : ℝ} (hx : x ∈ Icc (d-a) (q.U 0)) : x+a ∈ Icc d (p.U 0) :=
      ⟨sub_le_iff_le_add.mp hx.1,(add_le_add_left hx.2 _).trans hb⟩
    rw [hS]; exact fun _ hx _ hy hh => h.rising (hv' hx) (hv' hy) (add_lt_add_left hh _)
  intro x hx hu
  have he : power q.W=fun x => power p.W (x+a) := by
    funext y
    rw [power,hW,deriv_comp_add_const]; rfl
  rw [he,iteratedDeriv_comp_add_const]
  rw [hS] at hu
  exact h.convex (x+a) ⟨sub_lt_iff_lt_add.mp hx.1,(add_lt_add_left hx.2 _).trans_le hb⟩ hu

end
end FourCycles.Cubic.Ordinary
