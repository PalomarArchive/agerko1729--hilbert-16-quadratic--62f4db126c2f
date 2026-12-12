module

public import FourCycles.BelowFirstCut
public import FourCycles.CutComparison

@[expose] public section

/-!
# The neutral test throughout the two-stage deformation (§6.3)

During the coupled stage the earlier reversal lies beyond the
interior cut. During the subsequent exterior shift the slope
ranges are disjoint up to the cut.
-/
namespace FourCycles.DoubleParams.Below
open Set Excursion
noncomputable section
variable {p : DoubleParams} {r x y t l k : ℝ}

namespace Coupled
variable {v : Transition p} {e : (v.outgoing l 0).Sample p r} {i : (v.incoming l).Sample p r}
  (b : Coupled e i)
include b

theorem modified_compare (hj : J p < 0) (hc : 3/2 < δ p) (hl : l≤1)
    (h : TimedFlight.Last e.obs i.obs t) : TimedFlight.Comparison e.obs i.obs t := by
  have he : Ioo (e.obs.x t) e.obs.v.h ⊆ Ioo 0 e.obs.v.h := Ioo_subset_Ioo_left (e.obs.inside h.ht).1.le
  have hi : Ioo (i.obs.x t) i.obs.v.h ⊆ Ioo 0 i.obs.v.h := Ioo_subset_Ioo_left (i.obs.inside h.ht).1.le
  obtain ⟨u,hu,hv,hu',hk⟩ := b.earlier hj hc hl h
  have he' := hu.2.trans_le (min_le_left _ _)
  have hi' := hu.2.trans_le (min_le_right _ _)
  have hu₀ : u ∈ Ioo 0 e.obs.v.h := ⟨hu.1,he'.trans (e.obs.inside h.ht).2⟩
  have hu₁ : u ∈ Ioo 0 i.obs.v.h := ⟨hu.1,hi'.trans (i.obs.inside h.ht).2⟩
  have hr := sub_nonneg.mpr hl
  have hn := hu'.trans_le (mul_nonpos_of_nonneg_of_nonpos hr
    (b.range.low_neg hj hc ⟨b.epos hu₀,(b.ep _ hu₀).2⟩).1.le)
  have head (x : ℝ) (hx : x ∈ Ioo (i.obs.x t) i.obs.v.h) : v.Y < i.y x :=
    hv.trans (b.inc (Ioo_subset_Icc_self hu₁) (Ioo_subset_Icc_self (hi hx)) (hi'.trans hx.1))
  have high (x : ℝ) (hx : x ∈ Ioo (i.obs.x t) i.obs.v.h) :
      HasDerivAt (deriv i.obs.W) (curv p (i.y x)) x :=
    (i.ddAway x (hi hx) (head x hx).ne').congr_deriv (v.above l (head x hx)).2
  have slope (x : ℝ) (hx : x ∈ Ioo (i.obs.x t) i.obs.v.h) :
      deriv i.obs.W x=p.slope (i.y x) := (i.d _ (hi hx)).deriv.trans (v.above l (head x hx)).1
  refine ⟨fun _ hx => (e.d _ hx).differentiableAt,fun _ hx => (i.d _ hx).differentiableAt,
    fun _ hx => (e.dd _ (he hx)).differentiableAt,fun _ hx => (high _ hx).differentiableAt,
    fun _ hx => b.after h hx,?_,?_,?_⟩
  · intro x hx hg
    rw [(e.dd _ (he hx)).deriv]
    rw [(e.d _ (he hx)).deriv] at hg
    exact b.range.modified_down hc hl (b.ep _ (he hx)) ((p.gamma_lt b.range.hp).le.trans hg)
  · intro x hx hg
    rw [(high _ hx).deriv]
    rw [slope x hx] at hg
    have hd := hn.trans (sub_pos.mpr ((p.gamma_lt b.range.hp).trans_le hg))
    have ht := b.high_secant hj hc hu.1 (hi'.trans hx.1) hx.2 hn hd
    exact pos_of_mul_pos_left ((sub_pos.mpr hd).trans ht) (sub_pos.mpr (hi'.trans hx.1)).le
  intro x hx y hy hf hg
  rw [(e.dd _ (he hx)).deriv,(high _ hy).deriv]
  rw [(e.d _ (he hx)).deriv,slope y hy] at hg
  change slopeL p l (e.y x)=p.slope (i.y y) at hg
  obtain ⟨hf₁,hf₂⟩ := b.range.lowL l (b.ep _ (he hx))
  obtain ⟨hp,ht⟩ := b.low_secant hj hc hu.1 (he'.trans hx.1) hx.2
  have hpos := (mul_pos hp (sub_pos.mpr (he'.trans hx.1))).trans ht
  have hlt := (hu'.trans_le (mul_le_mul_of_nonneg_left (sub_pos.mp hpos).le hr)).trans hf₁
  rw [hg] at hlt hf₁
  have hd := b.high_secant hj hc hu.1 (hi'.trans hy.1) hy.2 hn hlt
  apply (mul_lt_mul_of_pos_left hf₂ h.pos).trans
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr (hi'.trans hy.1)).le
  have hy' : e.obs.ratio i.obs t*(y-u) < x-u := by linarith only [hk,hf]
  linarith only [(mul_le_mul_of_nonneg_left ((mul_lt_mul_of_pos_left hy' hp).trans ht).le hr),hf₁,hu',hd]

end Coupled

theorem Range.negative_stage (s : Range p) (hj : J p<0) (hc : 3/2<δ p) (v : Transition p)
    (hl : l ∈ Icc 0 1) : Test p (v.outgoing l 0) (v.incoming l) := by
  refine ⟨fun _ hy hg => s.modified_down hc hl.2 hy ((p.gamma_lt s.hp).le.trans hg),?_⟩
  intro r e i b x hx
  exact b.pair.order b.duration b.turn (fun _ h => b.modified_compare hj hc hl.2 h) hx

namespace Coupled
variable {v : Transition p} {e : (v.outgoing 1 k).Sample p r} {i : (v.incoming 1).Sample p r}
  (b : Coupled e i)
include b

theorem past (hj : J p<0) (hc : 3/2<δ p) (hx : x ∈ Ioo 0 i.obs.v.h)
    (hs : p.γ ≤ deriv i.obs.W x) :
    DifferentiableAt ℝ (deriv i.obs.W) x ∧ 0 < deriv (deriv i.obs.W) x := by
  rw [(i.d _ hx).deriv] at hs
  have hy : v.Y < i.y x := by
    by_contra! hh
    have ht : (v.incoming 1).P (i.y x)=slopeL p 1 (i.y x) := ite_eq_left hh
    rw [ht] at hs
    exact (b.range.highL (b.ip _ hx)).not_ge hs
  rw [(v.above 1 hy).1] at hs
  obtain ⟨w,hw,hn⟩ := v.fall _ hy
  obtain ⟨u,hu,he⟩ := intermediate_value_Ioo hx.1.le (i.cont.mono (Icc_subset_Icc_right hx.2.le))
    (show w ∈ Ioo (i.y 0) (i.y x) from ⟨i.start.trans_lt (v.Yp.trans hw.1),hw.2⟩)
  rw [←he] at hn
  have ht := hn.trans_le (sub_nonneg.mpr hs)
  have hd := b.high_secant hj hc hu.1 hu.2 hx.2 hn ht
  have hh := (i.ddAway x hx hy.ne').congr_deriv (v.above 1 hy).2
  refine ⟨hh.differentiableAt,?_⟩
  rw [hh.deriv]
  exact pos_of_mul_pos_left ((sub_pos.mpr ht).trans hd) (sub_pos.mpr hu.2).le

theorem final_compare (hj : J p<0) (hc : 3/2<δ p)
    (h : TimedFlight.Last e.obs i.obs t) : TimedFlight.ComparisonAt e.obs i.obs t := by
  have he : Ioo (e.obs.x t) e.obs.v.h ⊆ Ioo 0 e.obs.v.h := Ioo_subset_Ioo_left (e.obs.inside h.ht).1.le
  have hi : Ioo (i.obs.x t) i.obs.v.h ⊆ Ioo 0 i.obs.v.h := Ioo_subset_Ioo_left (i.obs.inside h.ht).1.le
  have hf (x : ℝ) (hx : x ∈ Ioo (e.obs.x t) e.obs.v.h) :
      p.γ < deriv e.obs.W x ∧ deriv (deriv e.obs.W) x<0 := by
    rw [(e.d _ (he hx)).deriv,(e.dd _ (he hx)).deriv]
    have hh := b.range.lowL 1 (b.ep _ (he hx))
    simp only [sub_self,zero_mul,sub_pos] at hh
    exact hh
  refine ⟨fun _ hx => (e.d _ hx).differentiableAt,fun _ hx => (i.d _ hx).differentiableAt,
    fun _ hx => (e.dd _ (he hx)).differentiableAt,fun _ hx => i.pc _ (hi hx),
    fun _ hx => b.after h hx,fun _ hx _ => (hf _ hx).2,?_,?_⟩
  · exact fun _ hx hg => (b.past hj hc (hi hx) ((p.gamma_lt b.range.hp).le.trans hg)).2
  intro x hx y hy _ hg
  obtain ⟨hs,hd⟩ := hf x hx
  obtain ⟨h₁,h₂⟩ := b.past hj hc (hi hy) (hs.le.trans_eq hg)
  exact ⟨h₁,(mul_neg_of_pos_of_neg h.pos hd).trans h₂⟩

end Coupled

theorem Range.negative_end (s : Range p) (hj : J p<0) (hc : 3/2<δ p) (v : Transition p)
    (k : ℝ) : Test p (v.outgoing 1 k) (v.incoming 1) := by
  refine ⟨fun _ hy hg => s.modified_down hc le_rfl hy ((p.gamma_lt s.hp).le.trans hg),?_⟩
  intro r e i b x hx
  exact b.pair.orderAt b.duration b.turn (fun _ h => b.final_compare hj hc h) hx
end
end FourCycles.DoubleParams.Below
