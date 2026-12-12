module

public import FourCycles.DoubleWidth
public import FourCycles.ReturnMultiplier
public import FourCycles.Transport

@[expose] public section

/-!
# A neutral primitive loop in either time orientation

For affine changes with constant time scale the divergence transforms
by that same scale. Under time reversal the integral changes sign.
Thus neutrality of the germ yields a vanishing integral over a
primitive traversal in either chart.
-/

noncomputable section
namespace FourCycles
open Set

theorem Conjugacy.neutral_loop {F G : Field} (e : Conjugacy F G)
    (he : ∀ z, G.trace (e.map z) = e.scale * F.trace z) {Γ : Orbit} {P : ℝ → ℝ} {r : ℝ}
    (h : ReturnAt F Γ P r) (hn : deriv P r = 1) :
    ∃ L : Loop G, range L.z = e.map '' Γ ∧ (∀ t ∈ Ioo 0 L.T, L.z t ≠ L.z 0) ∧
      (∫ t in 0..L.T, G.trace (L.z t)) = 0 := by
  obtain ⟨T,hT,z,hz,hper,hr,hno,hm⟩ := h.multiplier
  let A := fun t => F.trace (z t)
  have hA : (∫ t in 0..T, A t) = 0 := by
    apply Real.exp_injective
    rw [← hm,hn,Real.exp_zero]
  have hB : (∫ t in 0..(-T), A t) = 0 := by
    have hf : Function.Periodic A T := fun t => congrArg F.trace (hper t)
    have hh := hf.intervalIntegral_add_eq (-T) 0
    rw [neg_add_cancel,zero_add,hA] at hh
    rw [intervalIntegral.integral_symm,hh,neg_zero]
  let w := fun t => e.map (z (e.scale*t))
  have hw (s : ℝ) : w (s/e.scale) = e.map (z s) := by
    dsimp only [w]; rw [mul_div_cancel₀ _ e.nz]
  have hp : Function.Periodic w (T/e.scale) := by
    intro t
    simp only [w,mul_add,mul_div_cancel₀ _ e.nz,hper _]
  have hmove : ∃ t u, w t ≠ w u := by
    refine ⟨(T/2)/e.scale,0/e.scale,?_⟩
    rw [hw,hw]
    exact e.map.injective.ne (hno _ ⟨by linarith,by linarith⟩)
  have hrange : range w = e.map '' Γ := by
    rw [← hr]
    apply Subset.antisymm
    · rintro _ ⟨u,rfl⟩; exact ⟨_,mem_range_self _,rfl⟩
    · rintro _ ⟨_,⟨u,rfl⟩,rfl⟩; exact ⟨_,hw u⟩
  have hI (b : ℝ) : (∫ t in 0..b, G.trace (w t)) = ∫ t in 0..(e.scale*b), A t := by
    simp only [w,he,intervalIntegral.integral_const_mul]
    simpa only [smul_eq_mul,mul_zero] using
      intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := b) A e.scale
  have hfirst (t : ℝ) (ht : 0 < |e.scale*t|) (ht' : |e.scale*t| < T) : w t ≠ w 0 := by
    intro he
    have hzt : z (e.scale*t) = z 0 := by simpa using e.map.injective he
    rcases lt_or_gt_of_ne (abs_pos.mp ht) with hneg | hpos
    · rw [abs_of_neg hneg] at ht'
      exact hno (e.scale*t+T) ⟨by linarith,by linarith⟩ ((hper _).trans hzt)
    · rw [abs_of_pos hpos] at ht'
      exact hno _ ⟨hpos,ht'⟩ hzt
  let S := |T/e.scale|
  have hs : 0 < S := abs_pos.mpr (div_ne_zero hT.ne' e.nz)
  have hp' : Function.Periodic w S := by
    unfold S
    rcases le_total 0 (T/e.scale) with h | h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_nonpos h]; exact hp.neg
  have heq : |e.scale| * S = T := by unfold S; rw [←abs_mul,mul_div_cancel₀ _ e.nz,abs_of_pos hT]
  refine ⟨⟨w,e.solution hz,hmove,S,hs,hp'⟩,hrange,?_,?_⟩
  · intro t ht
    refine hfirst t (abs_pos.mpr (mul_ne_zero e.nz ht.1.ne')) ?_
    rw [abs_mul,abs_of_pos ht.1,←heq]
    exact mul_lt_mul_of_pos_left ht.2 (abs_pos.mpr e.nz)
  change (∫ t in 0..S, G.trace (w t)) = 0
  rw [hI]
  rcases le_total 0 e.scale with h | h
  · rw [abs_of_nonneg h] at heq
    rwa [heq]
  · rw [abs_of_nonpos h] at heq
    rwa [show e.scale*S = -T by linarith only [heq]]

theorem Conjugacy.neutral_graph_confined {F : Field} {p : DoubleParams} (e : Conjugacy F p.field)
    (hp : p.regular) (he : ∀ z, p.field.trace (e.map z) = e.scale * F.trace z)
    {Γ : Orbit} {P : ℝ → ℝ} {r : ℝ} (h : ReturnAt F Γ P r) (hn : deriv P r = 1)
    {m : Plane} (hm : Surrounds Γ m) (hm' : F.eval m = 0)
    (hy : ∀ z ∈ Γ, 0 < (e.map z).2) :
    ∃ g : p.Graph (e.map m).2, g.confined ∧ g.exponent = 0 ∧
      (fun z => (e.map z).2) '' Γ = Icc g.l g.h := by
  obtain ⟨L,hL,hno,hI⟩ := e.neutral_loop he h hn
  obtain ⟨s⟩ := Perko.Chart.frame.nonempty_span L (Perko.Chart.hor_T p.chart)
  have hy' (t : ℝ) : 0 < (L.z t).2 := by
    obtain ⟨z,hz,hez⟩ := hL ▸ mem_range_self t
    rw [← hez]
    exact hy z hz
  obtain ⟨g,hg,hg',hτ⟩ := DoubleParams.graph_of_span p hp L s hy'
    (hL.symm ▸ Conjugacy.surrounds_map _ hm) (e.equilibrium hm')
  have hconf : g.confined := by
    constructor
    · intro hq
      rw [hg']
      exact p.projection_cap hp hq L hy' _
    · intro hq
      rw [hg]
      exact p.projection_floor hp hq L hy' _
  refine ⟨g,hconf,hτ.trans ((DoubleParams.span_integral_eq s hno).trans hI),?_⟩
  rw [hg,hg',←image_image Prod.snd,←hL,←range_comp]
  apply Subset.antisymm
  · rintro _ ⟨t,rfl⟩
    simpa only [Perko.Chart.height,Function.comp_apply,mem_Icc] using And.intro (s.lo t) (s.hi t)
  exact intermediate_value_univ s.a s.b L.continuous.snd

theorem Conjugacy.neutral_graph {F : Field} {p : DoubleParams} (e : Conjugacy F p.field)
    (hp : p.regular) (he : ∀ z, p.field.trace (e.map z) = e.scale * F.trace z)
    {Γ : Orbit} {P : ℝ → ℝ} {r : ℝ} (h : ReturnAt F Γ P r) (hn : deriv P r = 1)
    {m : Plane} (hm : Surrounds Γ m) (hm' : F.eval m = 0)
    (hy : ∀ z ∈ Γ, 0 < (e.map z).2) :
    ∃ g : p.Graph (e.map m).2, g.exponent = 0 ∧
      (fun z => (e.map z).2) '' Γ = Icc g.l g.h := by
  obtain ⟨g,_,hg,hr⟩ := e.neutral_graph_confined hp he h hn hm hm' hy
  exact ⟨g,hg,hr⟩

end FourCycles
