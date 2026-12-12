module

public import FourCycles.SourceWeakTerminal
public import FourCycles.SourceTransition
public import FourCycles.WeakReverse
public import FourCycles.GenericFourRay

@[expose] public section

/-!
# Four simple cycles after the weak transition

Use reversed time, so increasing the twist opens all neutral
maxima and changes the weak mark into a source. The negative
cubic coefficient provides one new simple cycle near that mark.
-/
open Set Filter
open scoped Topology
noncomputable section
namespace FourCycles
open Confinement

theorem Perko.Chart.Roots.SourceEnd.negative {c : Perko.Chart} {w : c.Roots}
    {m : Plane} (h : w.SourceEnd m) (hb : c.B < 0) (he : c.field.eval m = 0) :
    ∃ P : LyapOrder c.field m 2, P.c < 0 := by
  have ht : ZeroTrace w.params.field (w.change.map m) := by rw [h.mark]; exact h.weak.zt
  refine w.reverse_lyap hb h.zero ht he ?_
  rw [h.mark]
  obtain ⟨P,v,hv,hP⟩ := h.weak.cubic h.ratio.ne'
  exact ⟨P,hP.symm ▸ mul_pos hv (sub_pos.mpr h.ratio)⟩

theorem Confinement.LyapOrder.sign_neg {F : Field} {a : Plane} {n : ℕ} (P : LyapOrder F a n)
    (hz : ZeroTrace F a) (he : F.eval a = 0) (h : P.c < 0) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), delta F a x < 0 := by
  obtain ⟨g,hg,hg₀,hval⟩ := P.displacement hz he
  have hn : g 0 < 0 := by
    rw [hg₀]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hz.Tpos h) P.pos
  filter_upwards [hval,(hg.eventually_mem (Iio_mem_nhds hn)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with x hx hn hp
  unfold delta
  rw [hx]
  exact mul_neg_of_pos_of_neg (pow_pos hp _) hn

namespace DoubleParams
variable {p : DoubleParams} {a : Plane} {b x : ℝ}

theorem twist_trace (p : DoubleParams) (a : Plane) (b u : ℝ) :
    (p.twist (b-u)).field.trace a = (p.twist b).field.trace a-u*a.2 := by
  dsimp [twist,Perko.Chart.field,Field.trace,Poly.dx,Poly.dy]
  ring

theorem crossed_focus (he : p.field.eval a = 0) (ha : 0 < a.2) (hz : ZeroTrace (p.twist b).field a) :
    ∀ᶠ u in 𝓝[<] (0:ℝ), a ∈ (p.twist (b-u)).field.good ∧ 0 < (p.twist (b-u)).field.trace a := by
  have hg : (p.twist b).field.trace a ^ 2 < 4*(p.twist b).field.det a := by
    rw [hz.trace]
    linarith only [hz.det]
  have ht : Continuous (fun t => (p.twist t).field.trace a ^ 2) := by
    dsimp [twist,Perko.Chart.field,Field.trace,Poly.dx,Poly.dy]
    fun_prop
  have hd : Continuous (fun t => 4*(p.twist t).field.det a) := by
    dsimp [twist,Perko.Chart.field,Field.det,Poly.dx,Poly.dy]
    fun_prop
  have hnear := (ht.continuousAt.eventually_lt hd.continuousAt hg).filter_mono
    (show 𝓝[>] b ≤ 𝓝 b from nhdsWithin_le_nhds)
  filter_upwards [(Deformation.beyond b).eventually hnear,self_mem_nhdsWithin] with u hu hu'
  refine ⟨⟨(p.twist_stationary _ _).mpr he,hu⟩,?_⟩
  rw [twist_trace,hz.trace,zero_sub]
  exact neg_pos.mpr (mul_neg_of_neg_of_pos hu' ha)

theorem beyond_four (B : Band p a) (hb : 0 < b) (hB : (p.twist b).B < 0)
    (w : (p.twist b).Roots) (h : w.SourceEnd a) (hh : (p.twistMotion a).surviving B 1 b x) :
    ∀ᶠ u in 𝓝[<] (0:ℝ), 0 < (p.twist (b-u)).field.trace a ∧
      4 ≤ ((p.twist (b-u)).field.hyperbolicNest a).encard := by
  let d := p.twistMotion a
  have he := (p.twist_stationary b a).mpr B.stationary
  obtain ⟨P,hP⟩ := h.negative hB he
  have hc : d.curv b := fun x hx hv hn => h.curvature hB he B.positive hx hv hn
  obtain ⟨L,R,hL,hr,h₃⟩ := d.weak_three B hb hc hh (P.sign_neg h.zero he hP)
  have ht : Tendsto (fun u : ℝ => (Flow.coefficients (p.twist (b-u)).field,a)) (𝓝[<] 0)
      (𝓝 (Flow.coefficients (p.twist b).field,a)) :=
    (p.twist_coefficients.continuous.continuousAt.prodMk continuousAt_const).tendsto.comp
      ((Deformation.beyond b).mono_right nhdsWithin_le_nhds)
  have hs := ht.eventually (P.small_source h.zero hP hL)
  filter_upwards [hs,d.opens_three B hc hr h₃,crossed_focus B.stationary B.positive h.zero] with u hu hf hv
  simp only [Flow.field_coefficients] at hu
  exact ⟨hv.2,generic_four hv.1 (p.twist (b-u)).hor_T hL hf.1 (hu hv.1 hv.2) hf.2⟩

end DoubleParams
end FourCycles
