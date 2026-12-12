module

public import FourCycles.SlideLocal
public import FourCycles.SlideSwitch

@[expose] public section

/-!
# The two stages of the interior slide

Carry the original nonpositive points until the section reaches
the stationary height. Just beyond it every turn in the restoring
region returns. Extend the strip there to include a turn on the
descending branch of the slope. This fixes its left boundary
until the section reaches the first crossing.
-/

namespace FourCycles.Slide
open Set Filter Response Response.Order Cubic.Ordinary
open scoped Topology
noncomputable section
variable {c : Perko.Chart} {s : Side c} {b l r m μ K d : ℝ} {w : Clock}

private theorem row_diff {F : Strip.Profile} {a x : ℝ}
    (h : AnalyticAt ℝ (Function.uncurry F) (a,x)) : DifferentiableAt ℝ (F a) x := by
  exact h.differentiableAt.comp x ((differentiableAt_const a).prodMk differentiableAt_id)

private theorem col_cont {F : Strip.Profile} {a x : ℝ}
    (h : AnalyticAt ℝ (Function.uncurry F) (a,x)) : ContinuousAt (fun t => F t x) a := by
  exact h.continuousAt.comp_of_eq (continuousAt_id.prodMk continuousAt_const) rfl

theorem AffineClock.collapse_of (h : AffineClock w μ) (hb : 0 < b) (hm : 0 < m)
    (basic : ∀ {u x}, u ∈ Icc 0 b → x ∈ Icc l r → Active (move s u) (x-u))
    (signs : ∀ {u}, u ∈ Icc 0 m → 0 ≤ (move s u).b 0)
    (test : ∀ {u x}, u ∈ Ico 0 b → x ≤ r → Active (move s u) (x-u) → TestLine (move s u) μ (x-u))
    (last : ∀ {x}, x ≤ r → Active (move s b) (x-b) → travel s w b x=0 → 0 < deriv (travel s w b) x)
    (extend : ∀ y ∈ Ioo m b, ∃ j, j < l ∧
      (∀ u ∈ Icc y b, ∀ x ∈ Icc j r, Active (move s u) (x-u)) ∧
      (∀ u ∈ Ico y b, travel s w u j=0 → deriv (travel s w u) j ≤ 0)) :
    ¬Strip.gap (travel s w) l r 0 := by
  intro hg
  have stop {j : ℝ} (hs : ∀ x ∈ Icc j r, Active (move s b) (x-b)) :
      ¬Strip.gap (travel s w) j r b := by
    apply no_rising_gap
    · intro x hx
      exact row_diff (h.smooth (hs x hx))
    exact fun x hx => last hx.2 (hs x hx)
  rcases le_or_gt b m with hbm | hmb
  · apply stop (fun _ hx => basic ⟨hb.le,le_rfl⟩ hx)
    exact h.slide hb.le (fun _ hu _ ha => basic hu ha)
      (fun _ hu _ ha => test hu ha.2 (basic (Ico_subset_Icc_self hu) ha))
      (fun _ ha => .inr (last ha.2 (basic ⟨hb.le,le_rfl⟩ ha)))
      (fun _ hu _ => .inr (signs ⟨hu.1,hu.2.le.trans hbm⟩)) hg
  have first {u : ℝ} (hu : u ∈ Icc 0 m) (x : ℝ) (hx : x ∈ Icc l r) :
      TestLine (move s u) μ (x-u) :=
    test ⟨hu.1,hu.2.trans_lt hmb⟩ hx.2 (basic ⟨hu.1,hu.2.trans hmb.le⟩ hx)
  have hg' : Strip.gap (travel s w) l r m :=
    h.slide hm.le (fun _ hu x hx => (first hu x hx).active)
      (fun _ hu => first (Ico_subset_Icc_self hu)) (fun x hx => .inl (first ⟨hm.le,le_rfl⟩ x hx))
      (fun _ hu _ => .inr (signs (Ico_subset_Icc_self hu))) hg
  have hf := first ⟨hm.le,le_rfl⟩
  obtain ⟨y,hy,hy'⟩ := advance_gap (l := l) (r := r) hmb (F := travel s w) (by
    intro x hx
    exact col_cont (h.smooth (hf x hx).active)) (by
    intro x hx he
    rw [travel_col]
    exact h.drift (hf x hx) he (.inr (signs ⟨hm.le,le_rfl⟩))) hg'
  obtain ⟨j,hj,he,he'⟩ := extend y hy
  have late {u x : ℝ} (hu : u ∈ Icc y b) (hx : x ∈ Icc j r) := he u hu x hx
  have hg'' : Strip.gap (travel s w) j r y := by
    obtain ⟨x,z,a,hx,hw⟩ := hy'
    exact ⟨x,z,a,hj.le.trans hx,hw⟩
  have hy₀ := (hm.trans hy.1).le
  apply stop (fun _ hx => late ⟨hy.2.le,le_rfl⟩ hx)
  apply h.slide hy.2.le (fun _ hu _ ha => late hu ha)
    (fun _ hu _ ha => test ⟨hy₀.trans hu.1,hu.2⟩ ha.2 (late (Ico_subset_Icc_self hu) ha))
    (fun _ ha => .inr (last ha.2 (late ⟨hy.2.le,le_rfl⟩ ha))) _ hg''
  exact fun u hu hz => .inl (he' u hu hz)

theorem AffineClock.collapse (h : AffineClock w μ) (hs : ∀ x ∈ Icc l r, Active s x)
    (p : Active s r) (f : p.datum.v.Folding) (hi : Interior (p.sample f rfl).wave.toWave μ K d)
    (hd : ∀ x ∈ Ioo 0 K, μ < f.S x) (hK : K < d)
    (hb : b ∈ Ioo 0 l) (hB : f.H b=K) (hl : l ≤ r)
    (h₀ : 0 ≤ s.a 0) (h₁ : 0 < s.b 0) (hm : 0 < m)
    (h₂ : ∀ x ∈ Icc 0 m, 0 ≤ s.b x) (h₃ : ∀ x ∈ Ioc m r, s.e*c.R (s.y x) < 0) :
    ¬Strip.gap (travel s w) l r 0 := by
  intro hg
  have hbr := hb.2.trans_le hl
  let g := p.fold f
  have basic {u a : ℝ} (hu : u ∈ Icc 0 b) (ha : a ∈ Icc l r) : Active (move s u) (a-u) :=
    (hs a ha).cut ⟨hu.1,hu.2.trans_lt (hb.2.trans_le ha.1)⟩
  have signs {u : ℝ} (hu : u ∈ Icc 0 m) : 0 ≤ (move s u).b 0 := by
    rw [moved_b,zero_add]; exact h₂ u hu
  have test {u a : ℝ} (hu : u ∈ Ico 0 b) (ha : a ≤ r) (hv : Active (move s u) (a-u)) :
      TestLine (move s u) μ (a-u) := by
    apply p.shift_test f hv hu.1 ha hi hd _ h₀ h₁
    exact (g.inc ⟨hu.1,(hu.2.trans hbr).le⟩ ⟨hb.1.le,hbr.le⟩ hu.2).trans_eq hB
  have last {a : ℝ} (ha : a ≤ r) (hv : Active (move s b) (a-b)) (hz : travel s w b a=0) :
      0 < deriv (travel s w b) a := shifted_crosses p f h hv hb.1.le ha hi hK hB hz
  apply h.collapse_of hb.1 hm (@basic) (@signs) (@test) (@last) _ hg
  intro y hy
  have hj : ∃ j ∈ Ioo b l, f.H j < d := by
    have hc := (g.height b ⟨hb.1.le,hbr.le⟩).continuousAt
    exact (Filter.Eventually.and (Ioo_mem_nhdsGT hb.2) ((hc.eventually_lt continuousAt_const
      (hB.trans_lt hK)).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨j,hj,hj'⟩ := hj
  have hjr := hj.2.trans_le hl
  have late {u a : ℝ} (hu : u ∈ Icc y b) (ha : a ∈ Icc j r) : Active (move s u) (a-u) := by
    have hmu := hy.1.trans_le hu.1
    exact p.inside (hm.trans hmu).le ⟨hu.2.trans_lt (hj.1.trans_le ha.1),ha.2⟩
      (fun x hx => h₃ x ⟨hmu.trans_le hx.1,hx.2.trans ha.2⟩)
  refine ⟨j,hj.2,fun u hu a ha => late hu ha,?_⟩
  intro u hu hz
  exact shifted_falls p f h (late (Ico_subset_Icc_self hu) ⟨le_rfl,hjr.le⟩)
    ((hm.trans hy.1).le.trans hu.1) hjr.le hi hj'.le hz

end
end FourCycles.Slide
