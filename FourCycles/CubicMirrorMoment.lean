module

public import FourCycles.CubicMirrorJet

@[expose] public section

/-!
# Expansion of the closure moment

The weight of the shifted cubic moment is stationary at
the neutral ratio 3/5. A compact-interval integral gives
the first-order correction without differentiating fitted
polynomial coefficients with respect to the data.
-/

noncomputable section
namespace FourCycles.Cubic.Moment

open Set Filter MeasureTheory Short
open scoped Interval Topology

private theorem polynomial (a b y : ℝ) :
    (∫ x in (0:ℝ)..1, x^2*(x^2-y)^2*(a+b*x^2)) =
      a*(1/7-2*y/5+y^2/3)+b*(1/9-2*y/7+y^2/5) := by
  let F := fun x : ℝ => b/9*x^9+(a-2*b*y)/7*x^7+(b*y^2-2*a*y)/5*x^5+a*y^2/3*x^3
  have hd (x : ℝ) : HasDerivAt F (x^2*(x^2-y)^2*(a+b*x^2)) x := by
    have he := hasDerivAt_id' x
    apply (((((he.pow 9).const_mul (b/9)).add ((he.pow 7).const_mul ((a-2*b*y)/7))).add
      ((he.pow 5).const_mul ((b*y^2-2*a*y)/5))).add ((he.pow 3).const_mul (a*y^2/3))).congr_deriv
    norm_num; ring
  have hc : Continuous (fun x : ℝ => x^2*(x^2-y)^2*(a+b*x^2)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun _ _ => hd _) (hc.intervalIntegrable _ _)]
  unfold F; ring

private theorem below {q : Data} (g : q.Range) (ha : 1/2 ≤ q.A) {x : ℝ} (hx : x ∈ Icc 0 1) : 1/8 ≤ q.D x := by
  have h₂ : x^2 ∈ Icc (0:ℝ) 1 := ⟨sq_nonneg x,by nlinarith only [hx.1,hx.2]⟩
  let c := x^2-q.y
  have hc : |c| ≤ 1 := abs_le.mpr (by unfold c; constructor <;> linarith [q.middle.1,q.middle.2,h₂.1,h₂.2])
  have hc' : c^2 ≤ 1 := by nlinarith only [hc,sq_abs c,abs_nonneg c]
  let f := x^2*c^2
  have hf : 0 ≤ f := by unfold f; positivity
  have hf' : f ≤ 1 := by simpa only [one_mul] using mul_le_mul h₂.2 hc' (sq_nonneg c) zero_le_one
  have he : q.D x = q.S (x^2)^2-q.b^2*f := by unfold Data.D f c; ring
  have hg : 1/2 ≤ q.S (x^2) := by
    unfold Data.S
    linarith only [mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr h₂.2),
      mul_le_mul_of_nonneg_right g.high h₂.1]
  have h₃ : q.b^2 ≤ 1/16 := by nlinarith only [g.small,sq_abs q.b,abs_nonneg q.b]
  rw [he]
  nlinarith only [hg,h₃,mul_le_mul_of_nonneg_left hf' (sq_nonneg q.b)]

private abbrev Space := (ℝ × ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ
private def kernel (p : Space) (x : ℝ) :=
  let S := p.1.1*(1-x^2)+p.1.2.1*x^2
  let f := x^2*(x^2-p.1.2.2.2)^2
  f*(2*S*(p.2.1*(1-x^2)-p.2.2.1)+p.2.1*(p.1.2.2.2-x^2)+2*p.2.2.2*f) /
    max (1/8) (S^2-p.1.2.2.1^2*f)

private def I (p : Space) := ∫ x in (0:ℝ)..1, kernel p x

private theorem kernel_cont : Continuous kernel.uncurry := by
  unfold Function.uncurry kernel
  apply Continuous.div (by fun_prop) (by fun_prop)
  exact fun _ => (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/8) (le_max_left _ _)).ne'

private theorem cont : Continuous I := by
  unfold I
  simp_rw [intervalIntegral.integral_of_le zero_le_one,←integral_Icc_eq_integral_Ioc]
  exact continuous_parametric_integral_of_continuous kernel_cont isCompact_Icc

private theorem base (a b : ℝ) : I ((1,1,0,3/5),a,b,0) = (64/2625)*a-(8/175)*b := by
  have he : kernel ((1,1,0,3/5),a,b,0) = fun x => x^2*(x^2-3/5)^2*((13/5*a-2*b)+(-3*a)*x^2) := by
    funext x
    dsimp only [kernel]
    rw [show (1:ℝ)*(1-x^2)+1*x^2 = 1 by ring]
    norm_num; left; ring
  rw [I,he,polynomial]; ring

def Data.raw (q : Data) := (q.A,q.H,q.b,q.y)

private theorem identity {q : Data} (g : q.Range) (ha : 1/2 ≤ q.A) (r : ℝ) :
    r*(q.U-(8/175+(2/3)*(q.y-3/5)^2)) = I (q.raw,r*(q.H-q.A),r*(q.H-1),r*q.b^2) := by
  let F := fun x : ℝ => x^2*(x^2-q.y)^2*(2+0*x^2)
  have hc : Continuous F := by unfold F; fun_prop
  have hi : (∫ x in (0:ℝ)..1, F x) = 8/175+(2/3)*(q.y-3/5)^2 := by unfold F; rw [polynomial]; ring
  rw [←hi,Data.U,←intervalIntegral.integral_sub g.toClosed.int.2.1 (hc.intervalIntegrable _ _),
    ←intervalIntegral.integral_const_mul,I]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro x hx
  have he := below g ha hx
  have hd := (g.valid x hx).ne'
  unfold Data.u kernel Data.raw F
  dsimp only
  rw [show (q.A*(1-x^2)+q.H*x^2)^2-q.b^2*(x^2*(x^2-q.y)^2) = q.D x by unfold Data.D Data.S; ring,
    max_eq_right he]
  field_simp
  unfold Data.D Data.S; ring

structure Regular (q : ℝ → Data) : Prop where
  range : ∀ᶠ t in clock, (q t).Range ∧ 1/2 ≤ (q t).A
  scale : Tendsto (fun t => (q t).A) clock (𝓝 1)
  height : Tendsto (fun t => (q t).H) clock (𝓝 1)
  skew : Tendsto (fun t => (q t).b) clock (𝓝 0)
  shape : Tendsto (fun t => (q t).y) clock (𝓝 (3/5))

namespace Regular
variable {q : ℝ → Data} (h : Regular q)
include h

theorem bounded : Bdd (fun t => (q t).V) := by
  refine ⟨64,?_⟩
  filter_upwards [h.range] with t ht
  have hg := ht.1.integrals
  linarith only [hg.2.1,hg.2.2 ht.2]

theorem expansion {a b : ℝ} {r : ℝ → ℝ}
    (hA : Tendsto (fun t => r t*((q t).H-(q t).A)) clock (𝓝 a))
    (hH : Tendsto (fun t => r t*((q t).H-1)) clock (𝓝 b))
    (hb : Tendsto (fun t => r t*(q t).b^2) clock (𝓝 0))
    (hy : Tendsto (fun t => r t*((q t).y-3/5)^2) clock (𝓝 0)) :
    Tendsto (fun t => r t*((q t).U-8/175)) clock (𝓝 ((64/2625)*a-(8/175)*b)) := by
  have hp := h.scale.prodMk_nhds (h.height.prodMk_nhds (h.skew.prodMk_nhds h.shape))
  have ht := hp.prodMk_nhds (hA.prodMk_nhds (hH.prodMk_nhds hb))
  have hl := (cont.continuousAt.tendsto.comp ht).add (hy.const_mul (2/3))
  rw [base,mul_zero,add_zero] at hl
  apply hl.congr'
  filter_upwards [h.range] with t ht
  change I ((q t).raw,_,_,_)+_ = _
  rw [←identity ht.1 ht.2]
  ring

theorem limit : Tendsto (fun t => (q t).U) clock (𝓝 (8/175)) := by
  have ht := h.expansion (r := fun _ => 1) (a := 0) (b := 0)
    (by simpa using h.height.sub h.scale) (by simpa using h.height.sub_const 1)
    (by simpa using h.skew.pow 2) (by simpa using (h.shape.sub_const (3/5)).pow 2)
  have hv := ht.add_const (8/175)
  simp only [mul_zero,sub_zero,zero_add] at hv
  apply hv.congr'
  exact .of_forall (by intro t; ring)
end Regular

end FourCycles.Cubic.Moment
