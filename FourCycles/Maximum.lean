module

public import FourCycles.Normal
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.FunProp

@[expose] public section

/-!
# Maximization at fixed quadratic coefficients (§§1.2 and 5)
Only the affine coefficients are compactified. Compactness of the orbits
requires a separate dynamical argument.
-/

namespace FourCycles
noncomputable section

open Filter Set
open scoped Topology

/-- The coefficient region is open along every continuous variation. -/
theorem Params.eventually_admissible {X : Type*} [TopologicalSpace X]
    (p : X → Params) (x : X) (ha : (p x).admissible)
    (hq : ContinuousAt (fun y => (p y).q) x)
    (hC : ContinuousAt (fun y => (p y).C) x)
    (hA : ContinuousAt (fun y => (p y).A) x)
    (he : ContinuousAt (fun y => (p y).e) x)
    (hj : ContinuousAt (fun y => (p y).j) x) :
    ∀ᶠ y in 𝓝 x, (p y).admissible := by
  rcases ha with ⟨h₁, ⟨h₂, h₃, h₄, h₅⟩, h₆, h₇, h₈, h₉⟩
  have hk : 0 < (p x).k := by dsimp [Params.k]; linarith
  have hk' : ContinuousAt (fun y => (p y).k) x := continuousAt_const.sub hq
  have hβ : 0 < (p x).β := h₅.trans h₇
  have ht : ContinuousAt (fun y => (p y).θ) x := by
    unfold Params.θ
    fun_prop (disch := positivity)
  have hR (z : X → ℝ) (hz : ContinuousAt z x) (hz' : z x ≠ 0) :
      ContinuousAt (fun y => (p y).R (z y)) x := by
    have hN : ContinuousAt (fun y => (p y).xNull (z y)) x := by
      unfold Params.xNull
      fun_prop (disch := positivity)
    unfold Params.R
    fun_prop
  have ha' : ContinuousAt (fun y => (p y).α) x :=
    (hR _ hA h₁.ne').neg.div (continuousAt_const.add hA) (by positivity)
  have hb' : ContinuousAt (fun y => (p y).β) x :=
    (hR (fun _ => -1) continuousAt_const (by norm_num)).div
      (continuousAt_const.add hA) (by positivity)
  have hp' : ContinuousAt (fun y => (p y).p) x :=
    hA.div (continuousAt_const.add hA) (by positivity)
  have hs : ContinuousAt (fun y => (p y).pStar) x := by unfold Params.pStar; fun_prop
  have hf : ContinuousAt (fun y => (p y).f (p y).p) x := by
    unfold Params.f
    fun_prop (disch := positivity)
  filter_upwards [continuousAt_const.eventually_lt hA h₁, continuousAt_const.eventually_lt hq h₂,
    hq.eventually_lt continuousAt_const h₃, hC.eventually_ne h₄,
    continuousAt_const.eventually_lt ht h₅, continuousAt_const.eventually_lt ha' h₆,
    ht.eventually_lt hb' h₇, hs.eventually_lt hp' h₈, hf.eventually_lt (ht.div hb' hβ.ne') h₉]
    with y a b c d e f g i j
  exact ⟨a, ⟨b, c, d, e⟩, f, g, i, j⟩

/-- Parameters in a slice of fixed q and C, ordered A,e,j. -/
abbrev AffineCoeffs := ℝ × ℝ × ℝ

def Params.affine (p : Params) : AffineCoeffs := (p.A, p.e, p.j)

def sliceParams (q C : ℝ) (v : AffineCoeffs) : Params := ⟨q, C, v.1, v.2.1, v.2.2⟩

def competitors (q C : ℝ) : Set AffineCoeffs :=
  {v | (sliceParams q C v).admissible ∧ (sliceParams q C v).four}

/-- A limiting parameter need not be a competitor itself. -/
structure Extremal (p : Params) : Prop where
  approx : p.affine ∈ closure (competitors p.q p.C)
  maximal : ∀ v ∈ competitors p.q p.C, v.2.1 ≤ p.e

/-- The restricted maximizing sequence has compact closure by (5.24). -/
theorem compact_competitors (q C e₀ : ℝ) :
    IsCompact (closure {v ∈ competitors q C | e₀ ≤ v.2.1}) := by
  obtain ⟨B, hB⟩ := Params.coefficient_bound q C e₀
  let I := Icc (-B) B
  have hi : IsCompact I := isCompact_Icc
  have hk := hi.prod (hi.prod hi)
  apply hk.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hk.isClosed
  rintro v ⟨⟨hadm, _⟩, hl⟩
  obtain ⟨ha, he, hj⟩ := hB (sliceParams q C v) hadm rfl rfl hl
  exact ⟨abs_le.mp ha, abs_le.mp he, abs_le.mp hj⟩

/-- The supremum of e is reached on the closure, with q and C unchanged. -/
theorem exists_extremal (p : Params) (ha : p.admissible) (hf : p.four) :
    ∃ m : Params, m.q = p.q ∧ m.C = p.C ∧ p.e ≤ m.e ∧ Extremal m := by
  let S := {v ∈ competitors p.q p.C | p.e ≤ v.2.1}
  have hp : p.affine ∈ closure S := subset_closure ⟨⟨ha, hf⟩, le_rfl⟩
  have hc : ContinuousOn (fun v : AffineCoeffs => v.2.1) (closure S) :=
    (continuous_fst.comp continuous_snd).continuousOn
  obtain ⟨v, hv, hmax⟩ := (compact_competitors p.q p.C p.e).exists_isMaxOn ⟨_, hp⟩ hc
  have h₀ : p.e ≤ v.2.1 := hmax hp
  refine ⟨sliceParams p.q p.C v, rfl, rfl, h₀, ?_, ?_⟩
  · exact closure_mono (fun _ h => h.1) hv
  · intro w hw
    by_cases hl : p.e ≤ w.2.1
    · exact hmax (subset_closure ⟨hw, hl⟩)
    · exact (le_of_not_ge hl).trans h₀

/-- Two perturbations of a hyperbolic competitor. -/
def Params.shiftE (p : Params) (e : ℝ) : Params := { p with e := e }
def Params.shiftC (p : Params) (C : ℝ) : Params := { p with C := C }

/-- Persistence of the four hyperbolic cycles, restricted to the two lines needed here.
Openness of the coefficient inequalities is proved separately. -/
structure Persistence : Prop where
  along_e : ∀ p : Params, p.admissible → p.four → ∀ᶠ e in 𝓝 p.e, (p.shiftE e).four
  along_C : ∀ p : Params, p.admissible → p.four → ∀ᶠ C in 𝓝 p.C, (p.shiftC C).four

private theorem choose_larger {x : ℝ} {p : ℝ → Prop} (h : ∀ᶠ y in 𝓝 x, p y) :
    ∃ y, x < y ∧ p y := by
  have h₁ : ∀ᶠ y in 𝓝[>] x, x < y := self_mem_nhdsWithin
  exact (h₁.and (h.filter_mono nhdsWithin_le_nhds)).exists

theorem Persistence.increase_e (h : Persistence) (p : Params) (ha : p.admissible)
    (hf : p.four) : ∃ e, p.e < e ∧ (p.shiftE e).admissible ∧ (p.shiftE e).four := by
  have he := Params.eventually_admissible p.shiftE p.e ha continuousAt_const
    continuousAt_const continuousAt_const continuousAt_id continuousAt_const
  exact choose_larger (he.and (h.along_e p ha hf))

/-- Move off the exceptional surface *before* selection. -/
theorem Persistence.avoid_exception (h : Persistence) (p : Params) (ha : p.admissible)
    (hf : p.four) : ∃ p' : Params, p'.admissible ∧ p'.nonexceptional ∧ p'.four := by
  by_cases hc : p.nonexceptional
  · exact ⟨p, ha, hc, hf⟩
  have hC := Params.eventually_admissible p.shiftC p.C ha continuousAt_const
    continuousAt_id continuousAt_const continuousAt_const continuousAt_const
  obtain ⟨C, hgt, h₁, h₂⟩ := choose_larger (hC.and (h.along_C p ha hf))
  refine ⟨p.shiftC C, h₁, ?_, h₂⟩
  change C ≠ p.q / (1 - 2 * p.q)^2
  rw [← not_ne_iff.mp hc]
  exact hgt.ne'

/-- Lemma 5.13's Y direction with the independent j direction. -/
def Params.vary (p : Params) (ab : ℝ × ℝ) : Params :=
  ⟨p.q, p.C, p.A + ab.1 * p.direction.A, p.e + ab.1 * p.direction.e,
    p.j + ab.1 * p.direction.j + ab.2⟩

@[simp] theorem Params.vary_zero (p : Params) : p.vary 0 = p := by
  simp [Params.vary]

theorem Params.vary_eventually (p : Params) (ha : p.admissible) :
    ∀ᶠ ab in 𝓝 0, (p.vary ab).admissible := by
  apply Params.eventually_admissible p.vary 0 (by simpa using ha) <;>
    unfold Params.vary <;> fun_prop

/-- At a maximizing limit no sufficiently small one-sided variation can restore
four hyperbolic cycles. Equality in e is handled by increasing it once more. -/
theorem Extremal.no_restoration {p : Params} (hm : Extremal p) (ha : p.admissible)
    (hs : Persistence) : ∀ᶠ ab in 𝓝 0, 0 ≤ ab.1 → ¬ (p.vary ab).four := by
  filter_upwards [p.vary_eventually ha] with ab hadm hb hf
  obtain ⟨e, he, ha', hf'⟩ := hs.increase_e (p.vary ab) hadm hf
  have hle : e ≤ p.e := hm.maximal ((p.vary ab).shiftE e).affine ⟨ha', hf'⟩
  have hge : p.e ≤ (p.vary ab).e :=
    le_add_of_nonneg_right (mul_nonneg hb (p.direction_e_pos ha).le)
  exact hle.not_gt (hge.trans_lt he)

end
end FourCycles
