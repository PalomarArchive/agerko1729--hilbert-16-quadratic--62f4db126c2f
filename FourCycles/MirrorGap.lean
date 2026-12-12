module

public import FourCycles.MirrorStrip
public import FourCycles.MirrorMatched

@[expose] public section

/-!
# Excluding a reflected affine gap (§§4.4 and 8.3)

A nonnegative gap at the first turn requires an earlier
excursion of the slope above the affine level. Sliding the
section to its first rising crossing excludes two such turns
separated by a negative gap.
-/

namespace FourCycles.Slide
open Set Filter Response Response.Order Cubic.Reflected
open scoped Topology
noncomputable section
variable {c : Perko.Chart} {s : Side c} {u a l r γ K d : ℝ} {w : Clock}

structure Mirror.Test (s : Side c) (γ a : ℝ) : Prop where
  active : Active s a
  start : 0 ≤ s.a 0
  force : s.a 0=0 → s.b 0 < 0
  profile : ∃ (f : active.datum.v.Folding) (K d : ℝ),
    let q := (active.sample f rfl).wave
    Right q.toWave γ K d ∧ lowEnd q γ

theorem Mirror.shift_test (p : Active s r) (f : p.datum.v.Folding) (h : Right (p.sample f rfl).wave.toWave γ K d)
    (hl : ∀ x ∈ Ioo 0 K, f.S x < γ) (h₀ : 0 ≤ s.a 0) (h₁ : s.a 0=0 → s.b 0 < 0)
    (he : lowEnd (p.sample f rfl).wave γ) (hu : 0 ≤ u) (ha : a ≤ r)
    (hK : f.H u < K) (v : Active (move s u) (a-u)) : Mirror.Test (move s u) γ (a-u) := by
  let g := p.fold f
  let j := g.view v hu ha
  have hur := (sub_pos.mp v.pos).trans_le ha
  have hb : 0 ≤ f.H u := (g.inside ⟨hu,hur.le⟩).1
  have hr := (g.inside ⟨hu.trans (sub_pos.mp v.pos).le,ha⟩).2
  have hi : Right j.wave.toWave γ (K-f.H u) (d-f.H u) := by
    apply h.shift hb hK ?_ rfl rfl
    rw [g.top,p.top]
    exact (sub_add_cancel _ _).le.trans hr
  rcases hu.eq_or_lt with hz|hp
  · have ha' : 0 ≤ (move s u).a 0 := by rwa [←hz,move_zero]
    have hb' : (move s u).a 0=0 → (move s u).b 0 < 0 := by rwa [←hz,move_zero]
    refine ⟨v,ha',hb',g.shift v hu ha,_,_,hi,?_⟩
    have hw : j.wave.W = f.W := by
      change (fun x => f.W (x+f.H u)) = f.W
      simp only [←hz,f.origin,add_zero]
    have hs : j.wave.S = f.S := by
      change (fun x => f.S (x+f.H u)) = f.S
      simp only [←hz,f.origin,add_zero]
    change lowEnd j.wave γ
    rw [lowEnd,hw,hs]
    exact he
  have ha' : 0 < (move s u).a 0 := by
    rw [moved_a,zero_add]
    exact p.damping _ ⟨hp,hur.le⟩
  have hy : f.H u ∈ Ioo 0 (f.H r) := by
    have hh := f.interior ⟨hp,hur.trans_eq p.datum.height.symm⟩
    rwa [p.datum.height] at hh
  have hc : ContinuousAt f.S (f.H u) :=
    (h.smooth _ ⟨hy.1,hy.2.le.trans_eq (p.top f rfl).symm⟩).continuousAt
  have hd : ContinuousAt f.W (f.H u) := (g.slope _ (Ioo_subset_Ioc_self hy)).continuousAt
  have hd' : ContinuousAt (fun x : ℝ => x+f.H u) 0 := by fun_prop
  exact ⟨v,ha'.le,fun hn => (ha'.ne' hn).elim,g.shift v hu ha,_,_,hi,.inl
    ⟨hd.comp_of_eq hd' (zero_add _),hc.comp_of_eq hd' (zero_add _),by
      change f.S (0+f.H u) < γ
      rw [zero_add]; exact hl _ ⟨hy.1,hK⟩⟩⟩

theorem MirrorClock.no_gap_of (h : MirrorClock w γ)
    (test : ∀ (s : Side c) (u : ℝ), Mirror.Test s γ u → Mirror.opens s w u)
    (p : Active s r) (f : p.datum.v.Folding) (hi : Right (p.sample f rfl).wave.toWave γ K d)
    (hd : ∀ x ∈ Ioo 0 (min K (f.H r)), f.S x < γ)
    (h₀ : 0 ≤ s.a 0) (hB : s.a 0=0 → s.b 0 < 0) (he : lowEnd (p.sample f rfl).wave γ)
    (hm : ∀ x ∈ Icc 0 r, s.e*c.R (s.y x) < 0) (hl : 0 < l) :
    ¬pattern (-gap (graph s).path w) l r := by
  rw [←travel_origin]
  rintro ⟨x,y,z,hx,hxy,hyz,hz,hv,hw,ht⟩
  have hxr := (hxy.trans hyz).trans_le hz
  have hx' := hl.trans_le hx
  have v := p.inside (u := 0) le_rfl ⟨hx',hxr.le⟩ (fun a ha => hm a ⟨ha.1,ha.2.trans hxr.le⟩)
  let g := p.fold f
  have hx₀ : 0 < f.H x := f.origin ▸ g.inc ⟨le_rfl,p.pos.le⟩ ⟨hx'.le,hxr.le⟩ hx'
  have hHr : f.H x < f.H r := g.inc ⟨hx'.le,hxr.le⟩ ⟨p.pos.le,le_rfl⟩ hxr
  have peak : ∃ u ∈ Ioo 0 (f.H x), γ < f.S u := by
    by_contra! hn
    have hh : 0 ≤ travel s w 0 x := neg_nonpos.mp hv
    apply hh.not_gt (Mirror.low p f h v le_rfl hxr.le hn ?_)
    obtain ⟨u,hu,hk⟩ := exists_between (lt_min hi.low hx₀)
    exact ⟨u,⟨f.origin.trans_lt hu,(lt_min_iff.mp hk).2⟩,hd u
      ⟨hu,lt_min (lt_min_iff.mp hk).1 ((lt_min_iff.mp hk).2.trans hHr)⟩⟩
  obtain ⟨u,hu,hu'⟩ := peak
  have hcut := hi.cut_line (by rw [p.top]; exact hd)
    ⟨u,⟨hu.1,(hu.2.trans hHr).trans_eq (p.top f rfl).symm⟩,hu'⟩
  obtain ⟨B,hbp,hbr,hlevel,hceiling,hinner⟩ := hcut
  have hBu : B < u := lt_of_not_ge (fun hh => hu'.not_ge
    (hinner.ceiling _ ⟨hu.1,(hu.2.trans hHr).le.trans_eq (p.top f rfl).symm⟩ hh))
  obtain ⟨b,hb,hb'⟩ := g.reach p.pos.le ⟨hbp,(hBu.trans hu.2).trans hHr⟩
  have hbx : b < x := lt_of_not_ge (fun hh => (hBu.trans hu.2).not_ge
    ((g.inc.monotoneOn ⟨hx'.le,hxr.le⟩ (Ioo_subset_Icc_self hb) hh).trans_eq hb'))
  exact h.collapse p f hinner hlevel (lt_min_iff.mp hbr).1 ⟨hb.1,hbx⟩ hb' hxr.le hm
    (fun hu ha hK v => test _ _ (Mirror.shift_test p f hinner hceiling h₀ hB he hu ha hK v))
    ⟨x,y,z,le_rfl,hxy,hyz,hz,hv,hw,ht⟩

theorem MirrorClock.opens (h : MirrorClock w γ) (v : Mirror.Test s γ a) : Mirror.opens s w a := by
  obtain ⟨f,K,d,hi,hs⟩ := v.profile
  let q := v.active.sample f rfl
  intro hz
  constructor
  · exact h.bends v.active f (h.matched q (v.active.mirror_actual f) hi (hs.deficit v.active.pos_time)) hz
  intro hd
  have hZ := sub_eq_zero.mp hz
  apply h.travel_pos v.active
  apply v.active.outward f v.start v.force
  intro _
  have hk := h.unit _ v.active.pos_time
  have hv := q.motion.self_of_nhds
  rw [neutral hv hk hz] at hd
  have hu : (graph s).path.u a ≤ w.u ((graph s).path.t a) := sub_nonneg.mp
    (nonneg_of_mul_nonneg_right hd (div_pos (mul_pos hv.pos hk.advance) hk.pos))
  obtain ⟨b,hb,hb'⟩ := h.slower q hi hs hZ hu
  exact ⟨b,hb,hb'.mono fun _ h => h.le⟩

theorem MirrorClock.no_gap (h : MirrorClock w γ)
    (p : Active s r) (f : p.datum.v.Folding) (hi : Right (p.sample f rfl).wave.toWave γ K d)
    (hd : ∀ x ∈ Ioo 0 (min K (f.H r)), f.S x < γ)
    (h₀ : s.a 0 = 0) (hB : s.b 0 < 0)
    (hW : Tendsto f.W (𝓝[>] 0) atTop) (hS : Tendsto f.S (𝓝[>] 0) atBot)
    (hm : ∀ x ∈ Icc 0 r, s.e*c.R (s.y x) < 0) (hl : 0 < l) :
    ¬pattern (-gap (graph s).path w) l r :=
  h.no_gap_of (fun _ _ => h.opens) p f hi hd h₀.ge (fun _ => hB) (.inr ⟨hW,hS⟩) hm hl

end
end FourCycles.Slide
