module

public import FourCycles.SlideFold
public import FourCycles.AffineBasin

@[expose] public section

/-! # One-switch profiles at the ends of the continuation strip -/

namespace FourCycles.Slide
open Set Filter Response Response.Order Cubic.Ordinary
open scoped Topology
noncomputable section
variable {c : Perko.Chart} {s : Side c} {u a r t b μ K d : ℝ} {w : Clock}
variable (p : Active s r) (f : p.datum.v.Folding)
    (h : AffineClock w μ) (v : Active (move s u) (a-u)) (hu : 0 ≤ u) (ha : a ≤ r)
include p f h v hu ha

theorem shifted_high
    (hs : ∀ x ∈ Ioo 0 (f.H a), μ ≤ f.S x)
    (hd : ∃ x ∈ Ioo (f.H u) (f.H a), μ < f.S x) : 0 < travel s w u a := by
  let g := p.fold f
  let j := g.view v hu ha
  have hl := (g.inside ⟨hu,(sub_pos.mp v.pos).le.trans ha⟩).1
  apply h.high j
  · intro t ht
    rw [g.reading v hu ha ht]
    have hj := g.location v hu ha ht
    exact hs _ ⟨hl.trans_lt hj.1,hj.2⟩
  obtain ⟨x,hx,hx'⟩ := hd
  obtain ⟨t,ht,he⟩ := g.reach_time v hu ha hx
  exact ⟨t,ht,hx'.trans_eq he.symm⟩

theorem shifted_falls (hi : Interior (p.sample f rfl).wave.toWave μ K d)
    (hd : f.H a ≤ d) (hz : travel s w u a=0) : deriv (travel s w u) a ≤ 0 := by
  let g := p.fold f
  let j := g.view v hu ha
  have hl := (g.inside ⟨hu,(sub_pos.mp v.pos).le.trans ha⟩).1
  have hr := (g.inside ⟨hu.trans (sub_pos.mp v.pos).le,ha⟩).2
  rw [travel_first]
  apply h.falls j hz
  intro x y hx hxy hy
  have hx' := show x ∈ Ioo 0 ((graph (move s u)).duration (a-u)) from ⟨hx,hxy.trans hy⟩
  have hy' := show y ∈ Ioo 0 ((graph (move s u)).duration (a-u)) from ⟨hx.trans hxy,hy⟩
  rw [g.reading v hu ha hx',g.reading v hu ha hy']
  have he := j.wave.toWave.falling (Ioo_subset_Icc_self hx') (Ioo_subset_Icc_self hy') hxy
  have ht := (g.location v hu ha hx').2.le
  exact hi.switch_down (hl.trans_lt (g.location v hu ha hy').1) (add_lt_add_left he _)
    (le_min (ht.trans hd) ((ht.trans hr).trans_eq (p.top f rfl).symm))

theorem shifted_crosses (hi : Interior (p.sample f rfl).wave.toWave μ K d)
    (hd : K < d) (hK : f.H u=K)
    (hz : travel s w u a=0) : 0 < deriv (travel s w u) a := by
  let g := p.fold f
  let j := g.view v hu ha
  have h₀ := sub_pos.mp v.pos
  have ha' : a ∈ Icc 0 r := ⟨hu.trans h₀.le,ha⟩
  have hr := (g.inside ha').2.trans_eq (p.top f rfl).symm
  have hb := hK.symm.trans_lt (g.inc ⟨hu,h₀.le.trans ha⟩ ha' h₀)
  rw [travel_first]
  apply h.crosses j hz
  · intro x y hx hxy hy
    have hx' := show x ∈ Ioo 0 ((graph (move s u)).duration (a-u)) from ⟨hx,hxy.trans hy⟩
    have hy' := show y ∈ Ioo 0 ((graph (move s u)).duration (a-u)) from ⟨hx.trans hxy,hy⟩
    rw [g.reading v hu ha hx',g.reading v hu ha hy']
    have he := j.wave.toWave.falling (Ioo_subset_Icc_self hx') (Ioo_subset_Icc_self hy') hxy
    exact hi.switch_up (hK.symm.trans_lt (g.location v hu ha hy').1) (add_lt_add_left he _)
      ((g.location v hu ha hx').2.le.trans hr)
  obtain ⟨x,hx,hx'⟩ := exists_between (lt_min hd hb)
  obtain ⟨hx₁,hx₂⟩ := lt_min_iff.mp hx'
  have hp := le_min hx₁.le (hx₂.le.trans hr)
  have he := (hi.falling ⟨le_rfl,hx.le.trans hp⟩ ⟨hx.le,hp⟩ hx).trans_eq (hi.level (hb.trans_le hr))
  obtain ⟨t,ht,ht'⟩ := g.reach_time v hu ha ⟨hK.trans_lt hx,hx₂⟩
  exact ⟨t,ht,(ht'.trans_lt he).ne⟩

end
end FourCycles.Slide
