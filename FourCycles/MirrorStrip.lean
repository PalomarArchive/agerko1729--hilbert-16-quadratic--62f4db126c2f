module

public import FourCycles.MirrorTravel
public import FourCycles.MirrorSwitch

@[expose] public section

/-!
# Sliding the restoring side of a reflected comparison

Restoring motion supplies the whole compact strip. The short
boundary has a nonnegative crossing derivative. At the last
section all crossings have strictly negative derivative.
-/

namespace FourCycles.Slide
open Set Filter Response Cubic.Reflected
open scoped Topology
noncomputable section
variable {c : Perko.Chart} {s : Side c} {u a l r b γ K d : ℝ} {w : Clock}

/-- Local conditions on a regular matched shot. -/
def Mirror.opens (s : Side c) (w : Clock) (a : ℝ) : Prop :=
  gap (graph s).path w a = 0 →
  (deriv (gap (graph s).path w) a = 0 → deriv (deriv (gap (graph s).path w)) a < 0) ∧
  (0 ≤ deriv (gap (graph s).path w) a → 0 < deriv (fun u => travel s w u a) 0)

private theorem second_neg (f : ℝ → ℝ) (x : ℝ) : deriv (deriv (-f)) x = -deriv (deriv f) x := by
  have hu : deriv (-f) = -deriv f := funext fun y => deriv.neg
  rw [hu,deriv.neg]

theorem MirrorClock.collapse_of (h : MirrorClock w γ) (hb : 0 ≤ b)
    (basic : ∀ u ∈ Icc 0 b, ∀ x ∈ Icc l r, Active (move s u) (x-u))
    (test : ∀ u ∈ Ico 0 b, ∀ x ∈ Icc l r, Mirror.opens (move s u) w (x-u))
    (last : ∀ x ∈ Icc l r, travel s w b x = 0 → deriv (travel s w b) x < 0)
    (first : ∀ u ∈ Ico 0 b, travel s w u l = 0 → 0 ≤ deriv (travel s w u) l) :
    ¬Strip.gap (-travel s w) l r 0 := by
  let F := -travel s w
  have hj (u : ℝ) (hu : u ∈ Icc 0 b) (x : ℝ) (hx : x ∈ Icc l r) :
      AnalyticAt ℝ (Function.uncurry F) (u,x) := (h.smooth (basic u hu x hx)).neg
  have hz {u x : ℝ} (he : F u x = 0) : travel s w u x = 0 := neg_eq_zero.mp he
  have hd (u x : ℝ) : deriv (F u) x = -deriv (travel s w u) x := deriv.neg
  have hs : Strip.Regular F 0 b l r := by
    refine ⟨fun u hu x hx => (hj u hu x hx).continuousAt,
      fun u hu x hx _ => (vertical_smooth (hj u hu x hx)).continuousAt,?_⟩
    intro u hu x hx he hf
    refine ⟨(vertical_smooth (vertical_smooth (hj u hu x hx))).continuousAt,?_⟩
    rw [hd,neg_eq_zero] at hf
    have hu' : u < b := hu.2.lt_of_ne (fun hh => by subst u; exact (last x hx (hz he)).ne hf)
    rw [show F u = -travel s w u from rfl,second_neg,neg_pos,travel_second]
    rw [travel_first] at hf
    exact (test u ⟨hu.1,hu'⟩ x hx (hz he)).1 hf
  have ho : Strip.opens F 0 b l r := by
    apply hs.opens
    intro u hu x hx he
    by_cases hf : 0 < deriv (F u) x ∧ l < x
    · exact .inl hf
    right; right
    change deriv (-(fun t => travel s w t x)) u < 0
    rw [deriv.neg,neg_neg_iff_pos,travel_col]
    apply (test u hu x hx (hz he)).2
    rw [←travel_first]
    rcases hx.1.eq_or_lt with rfl|hx'
    · exact first u hu (hz he)
    exact le_of_not_gt (fun hn => hf ⟨(hd u x).symm ▸ neg_pos.mpr hn,hx'⟩)
  intro hg
  have ht := hs.persist ho hb hg
  apply no_rising_gap _ _ ht
  · intro x hx
    exact (hj b ⟨hb,le_rfl⟩ x hx).differentiableAt.comp x
      ((differentiableAt_const b).prodMk differentiableAt_id)
  intro x hx he
  rw [hd]
  exact neg_pos.mpr (last x hx (hz he))

theorem MirrorClock.collapse (h : MirrorClock w γ) (p : Active s r) (f : p.datum.v.Folding)
    (hi : Right (p.sample f rfl).wave.toWave γ K d) (heq : f.S K = γ) (hK : K < d)
    (hb : b ∈ Ioo 0 l) (hB : f.H b=K) (hl : l ≤ r)
    (hm : ∀ x ∈ Icc 0 r, s.e*c.R (s.y x) < 0)
    (ht : ∀ {u a}, 0 ≤ u → a ≤ r → f.H u < K → Active (move s u) (a-u) →
      Mirror.opens (move s u) w (a-u)) :
    ¬Strip.gap (-travel s w) l r 0 := by
  intro hg
  let g := p.fold f
  have hbr := hb.2.trans_le hl
  have hj : ∃ j ∈ Ioo b l, f.H j < d := by
    have hc := (g.height b ⟨hb.1.le,hbr.le⟩).continuousAt
    exact (Filter.Eventually.and (Ioo_mem_nhdsGT hb.2) ((hc.eventually_lt continuousAt_const
      (hB.trans_lt hK)).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨j,hj,hj'⟩ := hj
  have hjr := hj.2.trans_le hl
  have basic (u : ℝ) (hu : u ∈ Icc 0 b) (x : ℝ) (hx : x ∈ Icc j r) : Active (move s u) (x-u) :=
    p.inside hu.1 ⟨hu.2.trans_lt (hj.1.trans_le hx.1),hx.2⟩ (fun y hy => hm y ⟨hu.1.trans hy.1,hy.2.trans hx.2⟩)
  apply h.collapse_of hb.1.le basic
  · intro u hu x hx
    exact ht hu.1 hx.2 ((g.inc ⟨hu.1,(hu.2.trans hbr).le⟩ ⟨hb.1.le,hbr.le⟩ hu.2).trans_eq hB)
      (basic u (Ico_subset_Icc_self hu) x hx)
  · intro x hx hz
    exact Mirror.falls p f h (basic _ ⟨hb.1.le,le_rfl⟩ x hx) hb.1.le hx.2 hi heq hK hB hz
  · intro u hu hz
    exact Mirror.rises p f h (basic u (Ico_subset_Icc_self hu) _ ⟨le_rfl,hjr.le⟩) hu.1 hjr.le hi hj'.le hz
  obtain ⟨x,y,z,hx,hx'⟩ := hg
  exact ⟨x,y,z,hj.2.le.trans hx,hx'⟩

end
end FourCycles.Slide
