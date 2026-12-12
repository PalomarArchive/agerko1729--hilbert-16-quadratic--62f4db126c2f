module

public import FourCycles.MirrorBasin
public import FourCycles.MirrorClock
public import FourCycles.SlideFold

@[expose] public section

/-! # The reflected gap at either end of the sliding strip -/

namespace FourCycles.Slide
open Set Filter Response Response.Order Cubic.Reflected
open scoped Topology
noncomputable section
variable {w : Clock} {γ t a : ℝ} {g : Graph}

namespace MirrorClock
variable (h : MirrorClock w γ)
include h

theorem low (v : Sample g a t) (hi : ∀ u ∈ Ioo 0 t, v.wave.input u ≤ γ)
    (he : ∃ u ∈ Ioo 0 t, v.wave.input u < γ) : gap g.path w a < 0 := by
  have ht := v.arc.duration_pos.trans_eq v.actual.clock
  obtain ⟨e,y,j,hl,ez,_⟩ := h.measure t ht
  rw [gap,v.time,v.readings.1,ez,sub_neg]
  obtain ⟨u,hu,hv⟩ := he
  exact v.wave.toCurve.strong_forward j.wave.toCurve le_rfl ⟨ht,le_rfl⟩ (by simp)
    (fun s hs => (hi s hs).trans_eq (hl.fixed s hs).symm) ⟨u,hu,(hv.trans_eq (hl.fixed u hu).symm).ne⟩

theorem rises (v : Sample g a t) (hz : gap g.path w a=0)
    (hi : ∀ x y, 0 < x → x < y → y < t → v.wave.input x < γ → v.wave.input y ≤ γ) :
    0 ≤ deriv (gap g.path w) a := by
  have ht := v.arc.duration_pos.trans_eq v.actual.clock
  obtain ⟨e,y,j,hl,ez,eu,_⟩ := h.measure t ht
  obtain ⟨b,hb,hb'⟩ := h.slope v hz
  rw [hb',eu]
  apply mul_nonneg hb.le
  apply sub_nonneg.mpr
  have he : v.wave.z t = j.wave.z t := by
    rwa [gap,v.time,v.readings.1,ez,sub_eq_zero] at hz
  have hs : j.wave.toCurve.Upward v.wave.toCurve := by
    intro x y hx hxy hy
    rw [hl.fixed x ⟨hx,hxy.trans hy⟩,hl.fixed y ⟨hx.trans hxy,hy⟩]
    exact hi x y hx hxy hy
  have hv := j.wave.toCurve.before_switch v.wave.toCurve hs ⟨ht,le_rfl⟩ he.ge
  exact ((Cubic.Ordinary.constant_barrier j.wave.toVarying hl.fixed).compare _ v.wave.toVarying
    ⟨ht,le_rfl⟩ (fun s hs => hv _ (Ioo_subset_Ioc_self hs))).1

theorem falls (v : Sample g a t) (hz : gap g.path w a=0)
    (hi : ∀ x y, 0 < x → x < y → y < t → γ < v.wave.input x → γ ≤ v.wave.input y)
    (hd : ∃ x ∈ Ioo 0 t, v.wave.input x ≠ γ) : deriv (gap g.path w) a < 0 := by
  have ht := v.arc.duration_pos.trans_eq v.actual.clock
  obtain ⟨e,y,j,hl,ez,eu,_⟩ := h.measure t ht
  obtain ⟨b,hb,hb'⟩ := h.slope v hz
  rw [hb',eu]
  apply mul_neg_of_pos_of_neg hb
  apply sub_neg.mpr
  have he : v.wave.z t = j.wave.z t := by
    rwa [gap,v.time,v.readings.1,ez,sub_eq_zero] at hz
  have hs : v.wave.toCurve.Upward j.wave.toCurve := by
    intro x y hx hxy hy
    rw [hl.fixed x ⟨hx,hxy.trans hy⟩,hl.fixed y ⟨hx.trans hxy,hy⟩]
    exact hi x y hx hxy hy
  have hv := v.wave.toCurve.before_switch j.wave.toCurve hs ⟨ht,le_rfl⟩ he.le
  have hj : j.wave.toVarying.low := fun s hs => (hl.fixed s hs).le.trans hl.upper.le
  have hk : v.wave.toVarying.Barrier := by
    intro x hx
    have hx' := Ioo_subset_Ioc_self hx
    have hh := v.wave.toVarying.above_star hx' (fun s hs => by
      have hu : s ∈ Ioc 0 t := ⟨hs.1,(hs.2.trans hx.2).le⟩
      exact (hv s hu).trans (hj.z_le _ hu))
    exact (v.wave.toVarying.of_above_star hx' hh).mono (fun _ hy =>
      ⟨(v.wave.zmem _ hx').1.trans_le hy.1,hy.2⟩)
  obtain ⟨u,hu,hv'⟩ := hd
  obtain ⟨x,hx,hne⟩ := v.wave.toCurve.distinct j.wave.toCurve le_rfl le_rfl
    ⟨u,hu,hv'.trans_eq (hl.fixed u hu).symm⟩
  exact (hk.compare _ j.wave.toVarying ⟨ht,le_rfl⟩
    (fun s hs => hv _ (Ioo_subset_Ioc_self hs))).2 ⟨x,hx,(hv _ (Ioo_subset_Ioc_self hx)).lt_of_ne hne⟩

end MirrorClock

namespace Mirror
variable {c : Perko.Chart} {s : Side c} {u r K d : ℝ}
variable (p : Active s r) (f : p.datum.v.Folding)
    (h : MirrorClock w γ) (v : Active (move s u) (a-u)) (hu : 0 ≤ u) (ha : a ≤ r)
include p f h v hu ha

theorem low (hs : ∀ x ∈ Ioo 0 (f.H a), f.S x ≤ γ)
    (hd : ∃ x ∈ Ioo (f.H u) (f.H a), f.S x < γ) : travel s w u a < 0 := by
  let g := p.fold f
  let j := g.view v hu ha
  have hl := (g.inside ⟨hu,(sub_pos.mp v.pos).le.trans ha⟩).1
  apply h.low j
  · intro t ht
    rw [g.reading v hu ha ht]
    have hj := g.location v hu ha ht
    exact hs _ ⟨hl.trans_lt hj.1,hj.2⟩
  obtain ⟨x,hx,hx'⟩ := hd
  obtain ⟨t,ht,he⟩ := g.reach_time v hu ha hx
  exact ⟨t,ht,he.trans_lt hx'⟩

theorem rises (hi : Right (p.sample f rfl).wave.toWave γ K d)
    (hd : f.H a ≤ d) (hz : travel s w u a=0) : 0 ≤ deriv (travel s w u) a := by
  let g := p.fold f
  let j := g.view v hu ha
  have hl := (g.inside ⟨hu,(sub_pos.mp v.pos).le.trans ha⟩).1
  have hr := (g.inside ⟨hu.trans (sub_pos.mp v.pos).le,ha⟩).2
  rw [travel_first]
  apply h.rises j hz
  intro x y hx hxy hy
  have hx' := show x ∈ Ioo 0 ((graph (move s u)).duration (a-u)) from ⟨hx,hxy.trans hy⟩
  have hy' := show y ∈ Ioo 0 ((graph (move s u)).duration (a-u)) from ⟨hx.trans hxy,hy⟩
  rw [g.reading v hu ha hx',g.reading v hu ha hy']
  have he := j.wave.toWave.falling (Ioo_subset_Icc_self hx') (Ioo_subset_Icc_self hy') hxy
  have ht := (g.location v hu ha hx').2.le
  exact hi.switch_up (hl.trans_lt (g.location v hu ha hy').1) (add_lt_add_left he _)
    (le_min (ht.trans hd) ((ht.trans hr).trans_eq (p.top f rfl).symm))

theorem falls (hi : Right (p.sample f rfl).wave.toWave γ K d)
    (heq : f.S K = γ) (hd : K < d) (hK : f.H u=K)
    (hz : travel s w u a=0) : deriv (travel s w u) a < 0 := by
  let g := p.fold f
  let j := g.view v hu ha
  have h₀ := sub_pos.mp v.pos
  have ha' : a ∈ Icc 0 r := ⟨hu.trans h₀.le,ha⟩
  have hr := (g.inside ha').2.trans_eq (p.top f rfl).symm
  have hb := hK.symm.trans_lt (g.inc ⟨hu,h₀.le.trans ha⟩ ha' h₀)
  rw [travel_first]
  apply h.falls j hz
  · intro x y hx hxy hy
    have hx' := show x ∈ Ioo 0 ((graph (move s u)).duration (a-u)) from ⟨hx,hxy.trans hy⟩
    have hy' := show y ∈ Ioo 0 ((graph (move s u)).duration (a-u)) from ⟨hx.trans hxy,hy⟩
    rw [g.reading v hu ha hx',g.reading v hu ha hy']
    have he := j.wave.toWave.falling (Ioo_subset_Icc_self hx') (Ioo_subset_Icc_self hy') hxy
    exact hi.switch_down heq (hK.symm.trans_lt (g.location v hu ha hy').1) (add_lt_add_left he _)
      ((g.location v hu ha hx').2.le.trans hr)
  obtain ⟨x,hx,hx'⟩ := exists_between (lt_min hd hb)
  obtain ⟨hx₁,hx₂⟩ := lt_min_iff.mp hx'
  have hp := le_min hx₁.le (hx₂.le.trans hr)
  have he := heq.symm.trans_lt (hi.rises ⟨le_rfl,hx.le.trans hp⟩ ⟨hx.le,hp⟩ hx)
  obtain ⟨t,ht,ht'⟩ := g.reach_time v hu ha ⟨hK.trans_lt hx,hx₂⟩
  exact ⟨t,ht,(he.trans_eq ht'.symm).ne'⟩

end Mirror
end
end FourCycles.Slide
