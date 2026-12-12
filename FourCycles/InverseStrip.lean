module

public import FourCycles.InverseTurn
public import FourCycles.SwingEscape

@[expose] public section

/-! # Continuing separated matches with prescribed landing energy -/
namespace FourCycles.Shooting
open Set Filter
open scoped Topology ContDiff
noncomputable section
variable {a : ℝ → ℝ} {f E H : ℝ → ℝ → ℝ} {R A l r s x : ℝ}

def inverseGap (a : ℝ → ℝ) (f E H : ℝ → ℝ → ℝ) (s x : ℝ) :=
  output (-a) (f s) (H s x)-E s x

structure InverseStrip (a : ℝ → ℝ) (f E H : ℝ → ℝ → ℝ) (R A l r : ℝ) : Prop where
  base : Strip a f R A
  endPt : 0 ≤ R
  drag : ∀ x ∈ Ioc 0 A, 0 < a x
  launch : ∀ s ∈ Icc 0 R, ∀ x ∈ Icc l r, ContDiffAt ℝ ω (Function.uncurry E) (s,x)
  land : ∀ s ∈ Icc 0 R, ∀ x ∈ Icc l r, ContDiffAt ℝ ω (Function.uncurry H) (s,x)
  positive : ∀ s ∈ Icc 0 R, ∀ x ∈ Icc l r, 0 < H s x
  start : ∀ x ∈ Icc l r, ∃ X, ∃ z : Swing a (f 0) X (H 0 x), z.h ≤ A
  inward : ∀ s ∈ Ico 0 R, ∀ x ∈ Icc l r, ∀ X (z : Swing a (f s) X (H s x)), z.h ≤ A →
    ∀ u : ForceVariation a f s X z.h,
    deriv (fun t => H t x) s < u.d.v.R 0 * ∫ y in 0..u.d.v.h, φ f s y/u.d.v.R y
  advance : ∀ s ∈ Ico 0 R, ∀ x ∈ Icc l r, ∀ z : Swing a (f s) (E s x) (H s x), z.h ≤ A →
    ∀ u : ForceVariation a f s (E s x) z.h, deriv (fun t => H t x) s-u.d.v.R 0*deriv (fun t => E t x) s <
      u.d.v.R 0 * ∫ y in 0..u.d.v.h, (1/u.d.v.R y-1/u.d.v.U y)*φ f s y
  bend : ∀ s ∈ Icc 0 R, ∀ x ∈ Icc l r, ∀ z : Swing a (f s) (E s x) (H s x), z.h ≤ A →
    deriv (inverseGap a f E H s) x=0 → 0 < deriv (deriv (inverseGap a f E H s)) x

namespace InverseStrip
variable (v : InverseStrip a f E H R A l r)
include v

theorem along (hs : s ∈ Icc 0 R) (hx : x ∈ Icc l r) :
    ∃ z : Swing a (f s) (output (-a) (f s) (H s x)) (H s x), z.h ≤ A := by
  have hd (t : ℝ) (ht : t ∈ Icc 0 R) : DifferentiableAt ℝ (fun y => H y x) t :=
    (Response.derivative_D (v.land _ ht _ hx)).differentiableAt
  obtain ⟨X,z,hz⟩ := v.base.along v.endPt v.drag
    (fun _ ht => (hd _ ht).continuousAt.continuousWithinAt) (fun _ ht => v.positive _ ht _ hx)
    (v.start _ hx) (by
      intro t ht Y z hz
      have ha := (v.base.smooth t (Ico_subset_Icc_self ht)).of_le hz
      obtain ⟨u⟩ := z.force_variation ha (fun y hy => v.drag _ ⟨hy.1,hy.2.trans hz⟩)
      exact z.inverse_inward (H := fun b => H b x) ha (hd _ (Ico_subset_Icc_self ht)) u hz
        (v.inward t ht x hx Y z hz u)) s hs
  rw [z.flip.output]
  exact ⟨z,hz⟩

theorem smooth (hs : s ∈ Icc 0 R) (hx : x ∈ Icc l r) :
    ContDiffAt ℝ ω (Function.uncurry (inverseGap a f E H)) (s,x) := by
  obtain ⟨z,hz⟩ := v.along hs hx
  have hf := (v.base.smooth s hs).of_le hz
  have h : Smooth (-a) f s z.flip.h := fun y hy => ⟨(hf y hy).1.neg,(hf y hy).2⟩
  have hi := (z.flip.smooth (p := (s,H s x)) h).1
  exact (hi.comp (s,x) (contDiffAt_fst.prodMk (v.land s hs x hx))).sub (v.launch s hs x hx)

theorem matched (hs : s ∈ Icc 0 R) (hx : x ∈ Icc l r) (hg : inverseGap a f E H s x=0) :
    ∃ z : Swing a (f s) (E s x) (H s x), z.h ≤ A := by
  rw [←sub_eq_zero.mp hg]
  exact v.along hs hx

theorem regular : FourCycles.Strip.Regular (inverseGap a f E H) 0 R l r := by
  apply Shooting.regular (fun _ hs _ hx => v.smooth hs hx)
  intro s hs x hx hg
  obtain ⟨z,hz⟩ := v.matched hs hx hg
  exact v.bend s hs x hx z hz

theorem persist (hg : FourCycles.Strip.gap (inverseGap a f E H) l r 0) :
    FourCycles.Strip.gap (inverseGap a f E H) l r R := by
  have hk := v.regular
  apply hk.persist (hk.opens ?_) v.endPt hg
  intro s hs x hx he
  have ht := Ico_subset_Icc_self hs
  obtain ⟨z,hz⟩ := v.matched ht hx he
  have ha := (v.base.smooth s ht).of_le hz
  obtain ⟨u⟩ := z.force_variation ha (fun y hy => v.drag _ ⟨hy.1,hy.2.trans hz⟩)
  exact .inr (.inr (z.inverse_open (H := fun t => H t x) (X := fun t => E t x) ha
    (Response.derivative_D (v.land s ht x hx)).differentiableAt u
    (Response.derivative_D (v.launch s ht x hx)).differentiableAt (v.advance s hs x hx z hz u)))

end InverseStrip
end
end FourCycles.Shooting
