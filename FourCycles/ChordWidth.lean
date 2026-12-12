module

public import FourCycles.Curvature
public import FourCycles.DoubleGraph
public import Mathlib.Analysis.Convex.Deriv

@[expose] public section

/-!
# Chord width and weighted flux (§§2 and 12.3)

The curvature of the orbit gives strict concavity of its physical chord
width. The difference of the mechanical energies on the two graphs
is a primitive of the weighted flux with zero values at both ends.
-/

noncomputable section
open Set Filter
open scoped Topology

namespace FourCycles.Perko.Chart

open DoubleParams (Pullback)

variable {p : Chart} {L : Loop p.field} {a b l h : ℝ}

def abscissa (L : Loop p.field) (t : ℝ) := (L.z t).1

def ratio (L : Loop p.field) (t : ℝ) :=
  p.field.X.eval (L.z t) / p.field.Y.eval (L.z t)

def energy (L : Loop p.field) (t : ℝ) :=
  (y L t) ^ (-2*p.q) * (v L t)^2 / 2

theorem energy_deriv (hy : ∀ t, 0 < y L t) (t : ℝ) :
    HasDerivAt (energy L)
      (y L t ^ (-2*p.q) * v L t * (p.damping (y L t)*v L t + p.R (y L t))) t := by
  have hr := Real.hasDerivAt_rpow_const (p := -2*p.q) (Or.inl (hy t).ne')
  refine ((((hr.comp t (y_velocity L t)).mul ((v_velocity L t).pow 2)).div_const 2)).congr_deriv ?_
  rw [Real.rpow_sub (hy t), Real.rpow_one]
  dsimp only [Function.comp_apply, Pi.pow_apply]
  generalize v L t = V
  field_simp [(hy t).ne']
  ring

private theorem branch (hy : ∀ t, 0 < y L t) (i : Pullback (y L) a b l h)
    {x : ℝ} (hx : x ∈ Ioo l h) (hn : p.field.Y.eval (L.z (i.x x)) ≠ 0) :
    HasDerivAt (abscissa L ∘ i.x) (ratio L (i.x x)) x ∧
    HasDerivAt (ratio L ∘ i.x)
      (-p.field.curvature (L.z (i.x x)) / p.field.Y.eval (L.z (i.x x))^3) x ∧
    HasDerivAt (energy L ∘ i.x)
      (x^(-2*p.q) / x * (p.damping x * v L (i.x x) + p.R x)) x := by
  let t := i.x x
  have hd : HasDerivAt (y L) (p.field.Y.eval (L.z t)) t := (L.ode t).snd
  have hv := hd.unique (y_velocity L t)
  have hi := i.deriv hx hd hn
  have hu : HasDerivAt (abscissa L) (p.field.X.eval (L.z t)) t := (L.ode t).fst
  refine ⟨hu.comp x hi, ?_, ?_⟩
  · refine ((L.slope_deriv t hn).comp x hi).congr_deriv ?_
    ring
  refine ((energy_deriv hy t).comp x hi).congr_deriv ?_
  have he := i.right x ⟨hx.1.le,hx.2.le⟩
  have hn' : v L t ≠ 0 := right_ne_zero_of_mul (hv ▸ hn)
  rw [hv]
  change y L t = x at he
  generalize v L t = V at hn' ⊢
  rw [he]
  field_simp

structure Width (p : Chart) (l h : ℝ) where
  w : ℝ → ℝ
  concave : StrictConcaveOn ℝ (Icc l h) w
  inside : ∀ x ∈ Ioo l h, 0 < w x
  top : w h = 0
  bottom : w l = 0
  E : ℝ → ℝ
  cont : ContinuousOn E (Icc l h)
  same : E l = E h
  flux : ∀ x ∈ Ioo l h, HasDerivAt E (x^(-2*p.q) / x * p.damping x * w x) x

theorem width_of_span (s : frame.Span L) (hy : ∀ t, 0 < y L t) :
    Nonempty (Width p (y L s.a) (y L s.b)) := by
  let l := y L s.a
  let h := y L s.b
  have he : y L s.c = l := congrArg Prod.snd s.closed
  have hm : StrictMonoOn (y L) (Icc s.a s.b) := by simpa only [height] using s.mono
  have hn : StrictAntiOn (y L) (Icc s.b s.c) := by simpa only [height] using s.anti
  obtain ⟨i⟩ := Pullback.of_mono s.ab.le L.continuous.snd.continuousOn hm rfl rfl
  obtain ⟨j⟩ := Pullback.of_anti s.bc.le L.continuous.snd.continuousOn hn rfl he
  have ht : i.x h = j.x h :=
    (i.left _ ⟨s.ab.le,le_rfl⟩).trans (j.left _ ⟨le_rfl,s.bc.le⟩).symm
  have hs : i.x l = s.a := i.left _ ⟨le_rfl,s.ab.le⟩
  have hu : j.x l = s.c := (congrArg j.x he.symm).trans (j.left _ ⟨s.bc.le,le_rfl⟩)
  have hi (x : ℝ) (hx : x ∈ Ioo l h) : 0 < p.field.Y.eval (L.z (i.x x)) := by
    simpa only [height,Field.eval] using s.up _ (i.interior hx)
  have hj (x : ℝ) (hx : x ∈ Ioo l h) : p.field.Y.eval (L.z (j.x x)) < 0 := by
    simpa only [height,Field.eval] using s.down _ (j.interior hx)
  let f := fun x => abscissa L (i.x x) - abscissa L (j.x x)
  let g := fun x => ratio L (i.x x) - ratio L (j.x x)
  let E := fun x => energy L (i.x x) - energy L (j.x x)
  have hdi (x : ℝ) (hx : x ∈ Ioo l h) := branch hy i hx (hi x hx).ne'
  have hdj (x : ℝ) (hx : x ∈ Ioo l h) := branch hy j hx (hj x hx).ne
  have hf (x : ℝ) (hx : x ∈ Ioo l h) : HasDerivAt f (g x) x :=
    (hdi x hx).1.sub (hdj x hx).1
  have hg (x : ℝ) (hx : x ∈ Ioo l h) : ∃ n < 0, HasDerivAt g n x := by
    refine ⟨_, ?_, (hdi x hx).2.1.sub (hdj x hx).2.1⟩
    apply sub_neg.mpr
    apply lt_trans (b := 0)
    · exact div_neg_of_neg_of_pos (neg_neg_of_pos (curvature_pos L hy _)) (pow_pos (hi x hx) _)
    · apply div_pos_of_neg_of_neg (neg_neg_of_pos (curvature_pos L hy _))
      exact (show Odd 3 by decide).pow_neg (hj x hx)
  have hg' : StrictAntiOn g (Ioo l h) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo l h)
      (fun x hx => (hg x hx).choose_spec.2.continuousAt.continuousWithinAt)
    rw [interior_Ioo]
    intro x hx
    rw [(hg x hx).choose_spec.2.deriv]
    exact (hg x hx).choose_spec.1
  have hc : ContinuousOn f (Icc l h) :=
    (L.continuous.fst.comp_continuousOn i.cont).sub (L.continuous.fst.comp_continuousOn j.cont)
  have hfc : StrictConcaveOn ℝ (Icc l h) f := by
    apply StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc l h) hc
    rw [interior_Icc]
    intro x hx z hz hxz
    rw [(hf z hz).deriv, (hf x hx).deriv]
    exact hg' hx hz hxz
  have hE : Continuous (energy L) := continuous_iff_continuousAt.mpr fun t =>
    (energy_deriv hy t).continuousAt
  refine ⟨⟨f,hfc,?_,by change f h = 0; simp [f,ht],
    by change f l = 0; simp [f,hs,hu,abscissa,s.closed], E,
    (hE.comp_continuousOn i.cont).sub (hE.comp_continuousOn j.cont),?_,?_⟩⟩
  · intro x hx
    have hix := i.right x ⟨hx.1.le,hx.2.le⟩
    have hjx := j.right x ⟨hx.1.le,hx.2.le⟩
    have hp := hi x hx
    have hq := hj x hx
    dsimp [field,Poly.eval] at hp hq
    rw [hix] at hp
    rw [hjx] at hq
    apply pos_of_mul_pos_left _ ((hy s.a).trans hx.1).le
    dsimp [f,abscissa]
    linarith only [hp,hq]
  · change E l = E h
    simp [E,ht,hs,hu,energy,v,y,s.closed]
  · intro x hx
    refine ((hdi x hx).2.2.sub (hdj x hx).2.2).congr_deriv ?_
    dsimp only [f, abscissa, v, y]
    rw [i.right x ⟨hx.1.le,hx.2.le⟩,j.right x ⟨hx.1.le,hx.2.le⟩]
    ring

end FourCycles.Perko.Chart
