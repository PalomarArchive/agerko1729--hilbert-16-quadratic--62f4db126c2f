module

public import FourCycles.SlideCut
public import FourCycles.AffineStrip

@[expose] public section

/-! # A single force profile supplies all shorter interior shots -/

namespace FourCycles.Slide
open Set Filter Response Cubic.Ordinary
open scoped Topology
noncomputable section
variable {c : Perko.Chart} {s : Side c} {a r u x γ K d : ℝ}

structure Fold (s : Side c) (r : ℝ) where
  H : ℝ → ℝ
  W : ℝ → ℝ
  S : ℝ → ℝ
  origin : H 0=0
  height : ∀ x ∈ Icc 0 r, HasDerivAt H (s.a x) x
  force : ∀ x ∈ Ioo 0 r, -s.b x/s.a x=W (H x)
  slope : ∀ x ∈ Ioc 0 (H r), HasDerivAt W (S x) x
  inc : StrictMonoOn H (Icc 0 r)

def Active.fold (p : Active s r) (f : p.datum.v.Folding) : Fold s r where
  H := f.H
  W := f.W
  S := f.S
  origin := f.origin
  height := by
    have h := f.height
    rwa [p.datum.height,p.datum.drag] at h
  force := by
    intro x hx
    have h := f.folded x ⟨hx.1,hx.2.trans_eq p.datum.height.symm⟩
    rwa [Traversal.force,p.datum.force,p.datum.drag] at h
  slope := by
    have h := f.slope
    rwa [p.datum.height] at h
  inc := by
    have h := f.inc
    rwa [p.datum.height] at h

theorem Active.top (p : Active s r) (f : p.datum.v.Folding) {t : ℝ}
    (ht : t=(graph s).duration r) : (p.sample f ht).wave.U 0 = f.H r := by
  change f.H (p.datum.v.X 0)=_
  rw [p.datum.v.Xstop,p.datum.height]

namespace Fold
variable (f : Fold s r)
include f

theorem inside (hx : x ∈ Icc 0 r) : f.H x ∈ Icc 0 (f.H r) :=
  ⟨f.origin ▸ f.inc.monotoneOn ⟨le_rfl,hx.1.trans hx.2⟩ hx hx.1,
    f.inc.monotoneOn hx ⟨hx.1.trans hx.2,le_rfl⟩ hx.2⟩

theorem reach (hr : 0 ≤ r) (hx : x ∈ Ioo 0 (f.H r)) : ∃ a ∈ Ioo 0 r, f.H a=x := by
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc hr
    (fun x hx => (f.height x hx).continuousAt.continuousWithinAt) ⟨f.origin.le.trans hx.1.le,hx.2.le⟩
  exact ⟨a,⟨ha.1.lt_of_ne (by rintro rfl; exact hx.1.ne (f.origin.symm.trans he)),
    ha.2.lt_of_ne (by rintro rfl; exact hx.2.ne he.symm)⟩,he⟩

variable (v : Active (move s u) (a-u)) (hu : 0 ≤ u) (ha : a ≤ r)
include v hu ha

def shift : v.datum.v.Folding where
  H := fun x => f.H (x+u)-f.H u
  W := fun x => f.W (x+f.H u)
  S := fun x => f.S (x+f.H u)
  origin := by simp
  height := by
    intro x hx
    rw [v.datum.height] at hx
    have hh := f.height (x+u) ⟨add_nonneg hx.1 hu,(le_sub_iff_add_le.mp hx.2).trans ha⟩
    rw [v.datum.drag,moved_a]
    simpa only [Function.comp_def,mul_one] using ((hh.comp x ((hasDerivAt_id' x).add_const u)).sub_const (f.H u))
  folded := by
    intro x hx
    rw [v.datum.height] at hx
    rw [Traversal.force,v.datum.force,v.datum.drag,moved_a,moved_b]
    simpa only [sub_add_cancel] using f.force (x+u)
      ⟨add_pos_of_pos_of_nonneg hx.1 hu,(lt_sub_iff_add_lt.mp hx.2).trans_le ha⟩
  slope := by
    intro x hx
    rw [v.datum.height] at hx
    rw [sub_add_cancel] at hx
    have hv := (sub_pos.mp v.pos).le
    have hl := (f.inside ⟨hu,hv.trans ha⟩).1
    have hr := (f.inside ⟨hu.trans hv,ha⟩).2
    have hd := f.slope (x+f.H u) ⟨add_pos_of_pos_of_nonneg hx.1 hl,(le_sub_iff_add_le.mp hx.2).trans hr⟩
    simpa only [Function.comp_def,mul_one] using hd.comp x ((hasDerivAt_id' x).add_const (f.H u))

def view := v.sample (f.shift v hu ha) rfl

theorem top : (f.view v hu ha).wave.U 0=f.H a-f.H u := by
  rw [view,v.top]
  change f.H (a-u+u)-f.H u=_
  rw [sub_add_cancel]

theorem location {t : ℝ} (ht : t ∈ Ioo 0 ((graph (move s u)).duration (a-u))) :
    (f.view v hu ha).wave.U t+f.H u ∈ Ioo (f.H u) (f.H a) := by
  have h := (f.view v hu ha).wave.toWave.Umem ht
  rw [f.top] at h
  exact ⟨lt_add_of_pos_left _ h.1,lt_sub_iff_add_lt.mp h.2⟩

theorem reading {t : ℝ} (ht : t ∈ Ioo 0 ((graph (move s u)).duration (a-u))) :
    (f.view v hu ha).wave.input t=f.S ((f.view v hu ha).wave.U t+f.H u) :=
  (f.view v hu ha).wave.value _ ht

theorem reach_time {x : ℝ} (hx : x ∈ Ioo (f.H u) (f.H a)) :
    ∃ t ∈ Ioo 0 ((graph (move s u)).duration (a-u)), (f.view v hu ha).wave.input t=f.S x := by
  let p := (f.view v hu ha).wave
  have h₁ : p.U ((graph (move s u)).duration (a-u)) < x-f.H u := by
    rw [p.zero]; exact sub_pos.mpr hx.1
  have h₂ : x-f.H u < p.U 0 := by rw [f.top]; exact sub_lt_sub_right hx.2 _
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' v.pos_time.le p.Uc ⟨h₁.le,h₂.le⟩
  have ht' : t ∈ Ioo 0 ((graph (move s u)).duration (a-u)) :=
    ⟨ht.1.lt_of_ne (fun h => h₂.ne' (h.symm ▸ he)),ht.2.lt_of_ne (fun h => h₁.ne (h ▸ he))⟩
  exact ⟨t,ht',(f.reading v hu ha ht').trans (congrArg f.S (eq_sub_iff_add_eq.mp he))⟩

end Fold
end
end FourCycles.Slide
