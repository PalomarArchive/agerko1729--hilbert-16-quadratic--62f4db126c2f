module

public import FourCycles.JacobiModified

@[expose] public section

/-!
# Crossing a join on a projective leg

Height decreases away from the turn on both signed legs. The
branch on the right in projective distance therefore uses the
smaller height in the one-sided comparison.
-/

noncomputable section
namespace FourCycles.Jacobi
open Set Filter Response Motion
open scoped Topology

namespace Motion.Leg.Rising

variable {M τ : ℝ → ℝ} {T E d : ℝ} {v : Traversal M τ E} {p : Leg v T d} {h : p.Law}
  (r : Rising h) (σ x : ℝ)

def Q := p.visits.lift σ r.replacement

def k := r.scale ∘ p.visits.heightAt σ

structure Probe where
  inner : RootData p.F σ x
  value : r.Q σ x = inner.Q x
  root : (r.k σ x*inner.M inner.y)^5*p.F.b inner.s = 1
  test : (r.Q σ =ᶠ[𝓝 x] inner.Q) ∧ inner.InteriorBounds ∨
    0 < x ∧ ∃ left : RootData p.F σ x,
      (r.Q σ =ᶠ[𝓝[<] x] left.Q) ∧ (r.Q σ =ᶠ[𝓝[>] x] inner.Q) ∧
      r.Q σ x = left.Q x ∧ inner.d inner.y ≤ left.d left.y ∧
      (inner.d inner.y = left.d left.y → inner.InteriorBounds)

variable {σ x}

theorem root (hx : point σ x ∈ Ioo (0:ℝ) 1) (hy : r.low < p.visits.heightAt σ x) :
    (r.k σ x*r.replacement (p.visits.heightAt σ x))^5*p.F.b (p.F.time σ x) = 1 := by
  rw [k,Function.comp_apply,scale,div_mul_cancel₀ _ (r.pos _).ne',h.b (p.F.time_open hx)]
  exact Profiles.root_pow (r.rise _ ⟨hy,(p.height_pos hx).2⟩)

theorem lift_eq {f : ℝ → ℝ} (he : r.replacement (p.visits.heightAt σ x) = f (p.visits.heightAt σ x)) :
    r.Q σ x = p.visits.lift σ f x := by
  unfold Q Visits.lift
  rw [he]

private theorem smooth (hx : point σ x ∈ Ioo (0:ℝ) 1) (hy : r.low < p.visits.heightAt σ x)
    (b : RootData p.F σ x) (hs : b.s = p.F.time σ x) (hv : b.y = p.visits.heightAt σ x)
    (hq : b.Q = p.visits.lift σ b.M) (ht : b.InteriorBounds)
    (he : r.replacement =ᶠ[𝓝 (p.visits.heightAt σ x)] b.M) : Nonempty (r.Probe σ x) := by
  have hm : r.Q σ =ᶠ[𝓝 x] b.Q := by
    rw [hq]
    filter_upwards [(p.visits.heightAt_deriv hx).continuousAt.eventually he] with z hz
    exact r.lift_eq hz
  refine ⟨⟨b,hm.eq_of_nhds,?_,Or.inl ⟨hm,ht⟩⟩⟩
  rw [hs,hv,←he.eq_of_nhds]
  exact r.root hx hy

private theorem joined (hs : σ=-1 ∨ σ=1) (hx : x ∈ Ioo (0:ℝ) (1/2)) (hy : r.low < p.visits.heightAt σ x)
    (b c : RootData p.F σ x) (hb : b.s = p.F.time σ x) (hv : b.y = p.visits.heightAt σ x)
    (hq : b.Q = p.visits.lift σ b.M) (hc : c.Q = p.visits.lift σ c.M)
    (hd : b.d b.y ≤ c.d c.y) (ht : b.d b.y = c.d c.y → b.InteriorBounds)
    (he : ∀ᶠ y in 𝓝 (p.visits.heightAt σ x),
      (y ≤ p.visits.heightAt σ x → r.replacement y = b.M y) ∧
      (p.visits.heightAt σ x ≤ y → r.replacement y = c.M y)) : Nonempty (r.Probe σ x) := by
  have hr := open_leg hs (Ioo_subset_Ico_self hx)
  have hh := p.visits.heightAt_anti hs p.fold.Y_cont
  have hl := (p.visits.heightAt_deriv hr).continuousAt.eventually he
  have hm := he.self_of_nhds
  have hi := Ioo_subset_Icc_self hx
  have hu : ∀ᶠ y in 𝓝 x, y ∈ Icc (0:ℝ) (1/2) := Icc_mem_nhds hx.1 hx.2
  have hv' := (r.lift_eq (hm.1 le_rfl)).trans (congrFun hq.symm x)
  refine ⟨⟨b,hv',?_,Or.inr ⟨hx.1,c,?_,?_,(r.lift_eq (hm.2 le_rfl)).trans (congrFun hc.symm x),hd,ht⟩⟩⟩
  · rw [hb,hv,←hm.1 le_rfl]
    exact r.root hr hy
  · rw [hc]
    filter_upwards [hu.filter_mono nhdsWithin_le_nhds,hl.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hez hz'
    exact r.lift_eq (hez.2 (hh hz hi hz').le)
  · rw [hq]
    filter_upwards [hu.filter_mono nhdsWithin_le_nhds,hl.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hez hz'
    exact r.lift_eq (hez.1 (hh hi hz hz').le)

theorem probe (hs : σ = -1 ∨ σ = 1) (hx : x ∈ Ico (0:ℝ) (1/2)) (hy : r.low < p.visits.heightAt σ x) :
    Nonempty (r.Probe σ x) := by
  let y := p.visits.heightAt σ x
  have hh := open_leg hs hx
  have hi : σ^2 = 1 := by rcases hs with rfl|rfl <;> norm_num
  let c := r.flatData hi hh
  by_cases hj : r.join < y
  · apply r.smooth hh hy c rfl rfl rfl (r.flat_test hi hh hj.le)
    filter_upwards [eventually_gt_nhds hj] with z hz
    exact r.after hz.le
  have hj' := le_of_not_gt hj
  have hu : y ∈ Ioo r.low p.fold.H := ⟨hy,hj'.trans_lt r.top⟩
  have hp : x ∈ Ioo (0:ℝ) (1/2) := by
    refine ⟨hx.1.lt_of_ne ?_,hx.2⟩
    intro he
    have he' : y = p.fold.H := by unfold y; rw [←he,p.height_turn]
    exact hu.2.ne he'
  let a := r.originalData hi hh hu
  let b := r.middleData hi hh hu
  rcases lt_trichotomy y r.cut with ha|ha|ha
  · apply r.smooth hh hy a rfl rfl rfl (r.original_test hi hh hu ha)
    filter_upwards [eventually_lt_nhds ha] with z hz
    exact r.before hz.le
  · rcases hj'.lt_or_eq with hb|hb
    · have hd : a.d a.y < b.d b.y := r.gap ⟨ha.ge,hu.2.le⟩
      apply r.joined hs hp hy a b rfl rfl rfl rfl hd.le (fun he => (hd.ne he).elim)
      filter_upwards [eventually_lt_nhds hb] with z hz
      exact ⟨fun h => r.before (h.trans_eq ha),fun h => r.between ⟨ha.ge.trans h,hz.le⟩⟩
    · have hd : a.d a.y < c.d c.y := neg_neg_of_pos (r.Dpos (Ioo_subset_Ioc_self hu))
      apply r.joined hs hp hy a c rfl rfl rfl rfl hd.le (fun he => (hd.ne he).elim)
      exact Eventually.of_forall (fun _ => ⟨fun h => r.before (h.trans_eq ha),fun h => r.after (hb.ge.trans h)⟩)
  · rcases hj'.lt_or_eq with hb|hb
    · apply r.smooth hh hy b rfl rfl rfl (r.middle_test hi hh hu hb.le)
      filter_upwards [Ioo_mem_nhds ha hb] with z hz
      exact r.between (Ioo_subset_Icc_self hz)
    · have hd : b.d b.y = c.d c.y := (congrArg h.η hb).trans r.η_zero
      apply r.joined hs hp hy b c rfl rfl rfl rfl hd.le (fun _ => r.middle_test hi hh hu hb.le)
      filter_upwards [eventually_gt_nhds ha] with z hz
      exact ⟨fun h => r.between ⟨hz.le,h.trans_eq hb⟩,fun h => r.after (hb.ge.trans h)⟩

namespace Probe

variable {r} (v₀ : r.Probe σ x)
include v₀

theorem cont : ContinuousAt (r.Q σ) x := by
  have hr := v₀.inner.diff.self_of_nhds.continuousAt
  rcases v₀.test with ⟨h,_⟩|⟨_,b,hb,h,he,_,_⟩
  · exact hr.congr_of_eventuallyEq h
  have hl := b.diff.self_of_nhds.continuousAt
  change Tendsto _ _ _
  rw [tendsto_def]
  intro S hS
  have hu := hr.eventually (v₀.value ▸ hS)
  have hv := hl.eventually (he ▸ hS)
  filter_upwards [hu,hv,eventually_nhdsWithin_iff.mp hb,eventually_nhdsWithin_iff.mp h] with y hy hz ha hd
  rcases lt_trichotomy y x with hh|rfl|hh
  · change r.Q σ y ∈ S
    rwa [ha hh]
  · change r.Q σ y ∈ S
    exact mem_of_mem_nhds hS
  · change r.Q σ y ∈ S
    rwa [hd hh]

def visit {t : ℝ} {e : SingularFlight d t} (b : RootData e σ x) (w : b.ExteriorBounds)
    (hb : -5*b.W/3 < b.v) (hm : b.M b.y^5*e.b b.s = 1) :
    RootVisit p.F e σ x (r.k σ x) (r.Q σ/b.Q) where
  inner := v₀.inner
  outer := b
  exterior := w
  speed := hb
  outerRoot := hm
  innerRoot := v₀.root
  positive := r.scalePos _
  value := congrArg (fun u => u/b.Q x) v₀.value
  test := by
    rcases v₀.test with ⟨h,h'⟩|⟨ha,b',hu,hv,he,hp,hd⟩
    · exact Or.inl ⟨h.div EventuallyEq.rfl,h'⟩
    exact Or.inr ⟨ha,b',hu.div EventuallyEq.rfl,hv.div EventuallyEq.rfl,congrArg (fun u => u/b.Q x) he,hp,hd⟩

end Probe

end Motion.Leg.Rising

end FourCycles.Jacobi
