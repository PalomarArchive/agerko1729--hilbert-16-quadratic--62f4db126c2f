module

public import FourCycles.SlideCollapse

@[expose] public section

/-!
# No separated crossings against an affine exterior (§4.4)

We work on the compact interval of the proposed witnesses, so
no modification of the force near an inaccessible boundary is
needed.
-/
namespace FourCycles.Slide
open Set Filter Response Response.Order Cubic.Ordinary
open scoped Topology
noncomputable section
variable {c : Perko.Chart} {s : Side c} {l r m μ γ K d : ℝ} {w : Clock}

theorem AffineClock.no_gap (h : AffineClock w μ) (hs : ∀ x ∈ Icc l r, Active s x)
    (p : Active s r) (f : p.datum.v.Folding) (hi : Interior (p.sample f rfl).wave.toWave γ K d)
    (hl : μ ≤ γ) (hd : ∀ x ∈ Ioo 0 (min K (f.H r)), μ < f.S x)
    (h0 : 0 ≤ s.a 0) (hB : 0 < s.b 0) (hm : 0 < m)
    (h₁ : ∀ x ∈ Icc 0 m, 0 ≤ s.b x) (h₂ : ∀ x ∈ Ioc m r, s.e*c.R (s.y x) < 0) :
    ¬pattern (gap (graph s).path w) l r := by
  rw [←travel_origin]
  rintro ⟨x,y,z,hx,hxy,hyz,hz,hv,hw,ht⟩
  have hxr := (hxy.trans hyz).trans_le hz
  have hv' := hs x ⟨hx,hxr.le⟩
  let g := p.fold f
  have hx₀ : 0 < f.H x := f.origin ▸ g.inc ⟨le_rfl,p.pos.le⟩ ⟨hv'.pos.le,hxr.le⟩ hv'.pos
  have hHr : f.H x < f.H r := g.inc ⟨hv'.pos.le,hxr.le⟩ ⟨p.pos.le,le_rfl⟩ hxr
  have dip : ∃ u ∈ Ioo 0 (f.H x), f.S u < μ := by
    by_contra! hn
    apply hv.not_gt (shifted_high p f h (hv'.cut ⟨le_rfl,hv'.pos⟩) le_rfl hxr.le hn ?_)
    obtain ⟨u,hu,hk⟩ := exists_between (lt_min hi.low hx₀)
    exact ⟨u,⟨f.origin.trans_lt hu,(lt_min_iff.mp hk).2⟩,hd u
      ⟨hu,lt_min (lt_min_iff.mp hk).1 ((lt_min_iff.mp hk).2.trans hHr)⟩⟩
  obtain ⟨u,hu,hu'⟩ := dip
  have hcut := hi.cut_line hl (by rw [p.top]; exact hd)
    ⟨u,⟨hu.1,(hu.2.trans hHr).trans_eq (p.top f rfl).symm⟩,hu'⟩
  obtain ⟨B,hbp,hbr,hfloor,hinner⟩ := hcut
  have hBu : B < u := lt_of_not_ge (fun hh => hu'.not_ge
    (hinner.floor _ ⟨hu.1,(hu.2.trans hHr).le.trans_eq (p.top f rfl).symm⟩ hh))
  obtain ⟨b,hb,hb'⟩ := g.reach p.pos.le ⟨hbp,(hBu.trans hu.2).trans hHr⟩
  have hbx : b < x := lt_of_not_ge (fun hh => (hBu.trans hu.2).not_ge
    ((g.inc.monotoneOn ⟨hv'.pos.le,hxr.le⟩ (Ioo_subset_Icc_self hb) hh).trans_eq hb'))
  exact h.collapse (fun a ha => hs a ⟨hx.trans ha.1,ha.2⟩) p f hinner hfloor
    (lt_min_iff.mp hbr).1 ⟨hb.1,hbx⟩ hb' hxr.le h0 hB hm h₁ h₂
    ⟨x,y,z,le_rfl,hxy,hyz,hz,hv,hw,ht⟩

end
end FourCycles.Slide
