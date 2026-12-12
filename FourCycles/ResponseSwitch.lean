module

public import FourCycles.ResponseTerminal

@[expose] public section

/-! # Single upward switch of two forcing inputs (§3.2) -/

namespace FourCycles.Response.Order.Curve
open Set Filter
open scoped Topology
noncomputable section

variable {r t s b : ℝ} (p q : Curve r)

def Upward : Prop := ∀ s t, 0 < s → s < t → t < r → q.input s < p.input s → q.input t ≤ p.input t

/-- A positive difference in z must have been attained with a positive
difference in a as well. Maximize the difference of x on [0,t]. -/
theorem earlier (ht : t ∈ Ioo 0 r) (hz : q.z t < p.z t) :
    ∃ s ∈ Ioc 0 t, q.z s < p.z s ∧ q.a s < p.a s := by
  have hr := ht.1.trans ht.2
  let g := Function.update (fun s => p.x s-q.x s) 0 0
  have he (s : ℝ) (hs : 0 < s) : g s = p.x s-q.x s := Function.update_of_ne hs.ne' _ _
  have hg : ContinuousOn g (Icc 0 t) := by
    apply extend ((p.xcont.sub q.xcont).mono (Ioc_subset_Ioc_right ht.2.le))
    simpa only [sub_sub_sub_cancel_right,sub_self] using! (p.x_lim hr).sub (q.x_lim hr)
  obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht.1.le) hg
  have hh : 0 < g s := by
    apply lt_of_lt_of_le _ (hm (right_mem_Icc.mpr ht.1.le))
    rw [he t ht.1,sub_pos]
    exact Xmono (q.zmem t (Ioo_subset_Ioc_self ht)) (p.zmem t (Ioo_subset_Ioc_self ht)) hz
  have h₀ : 0 < s := lt_of_le_of_ne hs.1 (by rintro rfl; simp [g] at hh)
  have hu : s ∈ Ioo 0 r := ⟨h₀,hs.2.trans_lt ht.2⟩
  have hv := Ioo_subset_Ioc_self hu
  rw [he s h₀,sub_pos] at hh
  have hlt : q.z s < p.z s := lt_of_not_ge (fun hn => hh.not_ge ((p.x_le q hv).mpr hn))
  refine ⟨s,⟨h₀,hs.2⟩,hlt,?_⟩
  by_contra! hn
  have hd : 0 < H (q.z s)+q.a s-(H (p.z s)+p.a s) := by
    linarith [Hanti (q.zmem s hv) (p.zmem s hv) hlt]
  obtain ⟨v,hl,hw⟩ := left_lower ((q.xd hu).sub (p.xd hu)) hd h₀
  have hv' := hm (show v ∈ Icc 0 t from ⟨hl.1.le,hl.2.le.trans hs.2⟩)
  change g v ≤ g s at hv'
  rw [he s h₀,he v hl.1] at hv'
  change q.x v-p.x v < q.x s-p.x s at hw
  linarith

theorem after_switch (hi : p.Upward q) (ht : t ∈ Ioo 0 r) (hz : q.z t < p.z t) :
    ∀ b ∈ Icc t r, q.z b < p.z b ∧ (b < r → q.a b ≤ p.a b) := by
  obtain ⟨s,hs,hz',ha'⟩ := p.earlier q ht hz
  have hs' : s ∈ Ioo 0 r := ⟨hs.1,hs.2.trans_lt ht.2⟩
  have hv : ∃ v ∈ Ioc 0 s, q.input v < p.input v := by
    by_contra! hn
    exact hz'.not_ge (p.forward q le_rfl hs' (by simp) hn).1
  obtain ⟨v,hv,hv'⟩ := hv
  have hw (u : ℝ) (hu : u ∈ Ioo s r) : q.Below p u :=
    q.forward p hs.1.le hu (fun _ => ⟨hz'.le,ha'.le⟩)
      (fun a h => hi v a hv.1 (hv.2.trans_lt h.1) (h.2.trans_lt hu.2) hv')
  intro b hb
  have hsb := hs.2.trans hb.1
  refine ⟨q.terminal_lt p hs.1 ⟨hsb,hb.2⟩ hz' (fun u hu => hw u ⟨hu.1,hu.2.trans_le hb.2⟩),?_⟩
  intro hh
  rcases hsb.eq_or_lt with rfl | hh'
  · exact ha'.le
  exact (hw b ⟨hh',hh⟩).2

theorem before_switch (hi : p.Upward q) (hb : b ∈ Ioc 0 r) (hz : p.z b ≤ q.z b) :
    ∀ t ∈ Ioc 0 b, p.z t ≤ q.z t := by
  intro t ht
  rcases ht.2.eq_or_lt with rfl | hh
  · exact hz
  by_contra! hn
  exact hz.not_gt (p.after_switch q hi ⟨ht.1,hh.trans_le hb.2⟩ hn b ⟨hh.le,hb.2⟩).1

end
end FourCycles.Response.Order.Curve
