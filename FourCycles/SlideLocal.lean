module

public import FourCycles.SlideFold
public import FourCycles.AffineBasin

@[expose] public section

/-! # Interior comparisons on an interval of sections -/

namespace FourCycles.Slide
open Set Filter Response Response.Order Cubic.Ordinary
open scoped Topology
noncomputable section
variable {c : Perko.Chart} {s : Side c} {u a r t b μ K d : ℝ}

theorem excess_of_floor {q : Profile t} (ht : 0 < t) (hb : 0 < b)
    (h : ∀ x ∈ Ioo 0 b, μ < q.S x) : excess q μ := by
  intro x hx
  have hv := (q.toWave.U_lim ht).eventually (Ioo_mem_nhdsGT hb)
  obtain ⟨y,hy,hy'⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT hx.2) hv).exists
  refine ⟨y,hy,?_⟩
  rw [q.value _ ⟨hx.1.trans hy.1,hy.2⟩]
  exact h _ hy'

theorem Active.end_sign (v : Active s a) (f : v.datum.v.Folding)
    (ht : t = (graph s).duration a) (hb : 0 < s.b 0) :
    ∀ᶠ x in 𝓝[<] t, (v.sample f ht).wave.W ((v.sample f ht).wave.U x) ≤ 0 := by
  let d := v.datum
  have he : t = v.index.τ ((graph s).E a) := ht.trans v.index.τ_eq.symm
  have hu : Tendsto d.v.X (𝓝[<] t) (𝓝 0) := by
    rw [he,←d.v.Xstart]
    exact Wave.end_lim d.v.duration_pos d.v.X_cont
  have hp : 0 < s.y 0 := by simpa [Side.y] using v.positive
  filter_upwards [Ioo_mem_nhdsLT (ht.symm ▸ v.pos_time),
    (hu.eventually ((s.smooth_b hp).continuousAt.eventually_const_lt hb))] with x hx hp
  change f.W (f.H (d.v.X x)) ≤ 0
  have h := d.v.X_interior ⟨hx.1,hx.2.trans_eq he⟩
  rw [←f.folded _ h,Traversal.force,d.force]
  exact (div_neg_of_neg_of_pos (neg_neg_of_pos hp) (d.v.damping _ (Ioo_subset_Ioc_self h))).le

variable (p : Active s r) (f : p.datum.v.Folding)
    (v : Active (move s u) (a-u)) (hu : 0 ≤ u) (ha : a ≤ r)
include p f v hu ha

theorem Active.shift_inner {γ : ℝ} (h : Interior (p.sample f rfl).wave.toWave γ K d)
    (hK : f.H u < K) :
    Interior ((p.fold f).view v hu ha).wave.toWave γ (K-f.H u) (d-f.H u) := by
  have hu' := (sub_pos.mp v.pos).le
  have hl := ((p.fold f).inside ⟨hu,hu'.trans ha⟩).1
  have hr := ((p.fold f).inside ⟨hu.trans hu',ha⟩).2
  apply h.shift hl hK ?_ rfl rfl
  rw [(p.fold f).top,p.top]
  exact (sub_add_cancel _ _).le.trans hr

theorem Active.shift_test (h : Interior (p.sample f rfl).wave.toWave μ K d)
    (hl : ∀ x ∈ Ioo 0 K, μ < f.S x)
    (hK : f.H u < K) (h₁ : 0 ≤ s.a 0) (h₂ : 0 < s.b 0) :
    TestLine (move s u) μ (a-u) := by
  have hur := (sub_pos.mp v.pos).trans_le ha
  let g := p.fold f
  let j := g.view v hu ha
  have hi : 0 ≤ f.H u := (g.inside ⟨hu,hur.le⟩).1
  have hx : excess j.wave μ := by
    apply excess_of_floor v.pos_time (sub_pos.mpr hK)
    intro x hx
    exact hl _ ⟨add_pos_of_pos_of_nonneg hx.1 hi,lt_sub_iff_add_lt.mp hx.2⟩
  have hj := p.shift_inner f v hu ha h hK
  rcases hu.eq_or_lt with he|he
  · have ha' : 0 ≤ (move s u).a 0 := by rwa [←he,move_zero]
    have hb' : 0 < (move s u).b 0 := by rwa [←he,move_zero]
    exact ⟨v,ha',fun _ => hb',g.shift v hu ha,_,_,hj,hx,.inl (v.end_sign _ rfl hb')⟩
  have ha' : 0 < (move s u).a 0 := by
    rw [moved_a,zero_add]
    exact p.damping _ ⟨he,hur.le⟩
  have hy : f.H u ∈ Ioo 0 (f.H r) := by
    have hh := f.interior ⟨he,hur.trans_eq p.datum.height.symm⟩
    rwa [p.datum.height] at hh
  have hc : ContinuousAt f.S (f.H u) := by
    have hv := h.cont
    rw [p.top] at hv
    exact hv.continuousAt (Ioc_mem_nhds hy.1 hy.2)
  have hd : ContinuousAt f.W (f.H u) := (g.slope _ (Ioo_subset_Ioc_self hy)).continuousAt
  have hd' : ContinuousAt (fun x : ℝ => x+f.H u) 0 := by fun_prop
  exact ⟨v,ha'.le,fun hn => (ha'.ne' hn).elim,g.shift v hu ha,_,_,hj,hx,.inr
    ⟨hd.comp_of_eq hd' (zero_add _),hc.comp_of_eq hd' (zero_add _),by
      change μ < f.S (0+f.H u)
      rw [zero_add]; exact hl _ ⟨hy.1,hK⟩⟩⟩

end
end FourCycles.Slide
