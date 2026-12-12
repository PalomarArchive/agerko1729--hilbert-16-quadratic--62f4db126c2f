module

public import FourCycles.UpperChart
public import FourCycles.OneNest
public import FourCycles.RegularNests

@[expose] public section

/-!
# Exhaustive reduction to two normalized field families

After hyperbolic perturbation, the mark is above the horizontal line
and has nonzero trace. Only the one-direction case can have q outside
(−1/2,1). In that case the opposite-root field has a unique cycle there.
-/

namespace FourCycles
open Perko
noncomputable section

def Params.reduced (p : Params) : Prop :=
  0 < p.A ∧ -(1/2) < p.q ∧ p.q ≠ 0 ∧ p.q < 1 ∧ p.C ≠ 0 ∧
    (1 + 4*p.k*p.C < 0 ∨ 0 < p.θ)

def DoubleParams.reduced (p : DoubleParams) : Prop :=
  1 < p.K ∧ p.q ≠ 0 ∧ p.q ≠ -1 ∧ p.q ≠ 1 ∧ 1+2*p.q ≠ 0 ∧
    (p.L < -1/(4*(1+2*p.q)^2) ∨ (-(1/2) < p.q ∧ p.q < 1 ∧ 0 < p.L))

theorem Params.reduced_range {p : Params} (h : p.reduced) : p.saddleRange :=
  ⟨h.1, (sub_pos.mpr h.2.2.2.1).ne', h.2.2.1, by linarith [h.2.1]⟩

theorem Params.exclude_outer {p : Params} (hf : p.field.upperFour) (hp : p.oneDirection)
    (hq : p.q < -(1/2) ∨ 1 < p.q) : False := by
  obtain ⟨a,hy,_,h₄⟩ := hf
  have he := Saddle.regular_nest (p.saddleRange_of_cases (.inr hp)) hy
  have hs := One.nest_unique p hp hq he
  have h := (h₄.trans (p.field.hyperbolic_count a)).trans (Set.encard_le_one_iff_subsingleton.mpr hs)
  norm_num at h

namespace Perko.Chart
variable {c : Chart}

theorem Roots.reduced (w : c.Roots) (hc : c.regularChart) (hf : c.field.upperFour)
    (hu : c.useful) : w.params.reduced := by
  obtain ⟨hq,_,hk,hC,hB,_,_,_,_⟩ := hc
  have hA : 0 < w.params.A := div_pos w.hr w.hs
  have hCn : w.params.C ≠ 0 := div_ne_zero hC (pow_ne_zero _ hB)
  rcases hu with hg | ⟨hl,hm,hs⟩
  · have hgap : (1+4*w.params.k*w.params.C)*c.B^2 = c.gap := by
      dsimp [Roots.params,Params.k,gap]; field_simp
    have hn := neg_of_mul_neg_left (hgap.trans_lt hg) (sq_nonneg c.B)
    have hhalf : c.q ≠ -(1/2) := by intro he; apply w.P_ne; linarith
    rcases lt_or_gt_of_ne hhalf with hlow | hlow
    · have hd : w.params.oneDirection := ⟨hA,.inl (show c.q < 0 by linarith),hhalf,hn⟩
      exact (Params.exclude_outer (w.upperFour hf) hd (.inl hlow)).elim
    rcases lt_or_gt_of_ne hk with hhigh | hhigh
    · exact ⟨hA,hlow,hq,hhigh,hCn,.inl hn⟩
    have hd : w.params.oneDirection := ⟨hA,.inr hhigh,hhalf,hn⟩
    exact (Params.exclude_outer (w.upperFour hf) hd (.inr hhigh)).elim
  have hp : 0 < 1+2*c.q := by linarith
  have hpos : 0 < c.B^2 * ((1-c.q)*(1+2*c.q)^2) := by positivity
  have hid : w.params.θ * (c.B^2 * ((1-c.q)*(1+2*c.q)^2)) = c.score := by
    dsimp only [Params.θ, Params.k, Roots.params, score]
    have hn : 1-c.q ≠ 0 := (sub_pos.mpr hm).ne'
    have hn' : 1+c.q*2 ≠ 0 := by linarith
    field_simp
  exact ⟨hA,hl,hq,hm,hCn,.inr (pos_of_mul_pos_left (hs.trans_eq hid.symm) hpos.le)⟩

theorem BothRoots.reduced (w : c.BothRoots) (hc : c.regularChart)
    (hu : c.useful) : w.params.reduced := by
  have hk : 1 < w.params.K := (lt_div_iff₀ w.hr).mpr (by simpa using w.hrs)
  refine ⟨hk,hc.1,hc.2.1,hc.2.2.1,w.P_ne,?_⟩
  have hp := w.P_ne
  have hb := w.B_ne
  have hpr : 0 < (1+2*c.q)^2 := sq_pos_of_ne_zero hp
  rcases hu with hg | ⟨hl,hm,hs⟩
  · left
    change w.params.L < -1/(4*(1+2*c.q)^2)
    apply (lt_div_iff₀ (mul_pos (by norm_num) hpr)).mpr
    apply (mul_lt_mul_iff_left₀ (sq_pos_of_ne_zero hb)).mp
    linarith only [w.L_score,c.score_gap,mul_neg_of_pos_of_neg hpr hg]
  exact .inr ⟨hl,hm,pos_of_mul_pos_left (hs.trans_eq w.L_score.symm) (by positivity)⟩

end Perko.Chart

/-- Both normalized field families count distinct isolated images of
physical periodic solutions. Time reversal preserves hyperbolicity. -/
theorem root_charts {F : Field} {a : Plane} (h : 4 ≤ (F.nest a).encard) :
    (∃ p : Params, p.reduced ∧ p.field.upperFour) ∨
      (∃ p : DoubleParams, p.reduced ∧ p.field.upperFour) := by
  obtain ⟨c,hc,hf,hu⟩ := scalar_useful h
  obtain ⟨v,hv,ht,hh⟩ : ∃ v : Chart, v.regularChart ∧ v.field.upperFour ∧ v.useful := by
    rcases c.reflect_upper hf with hm | hm
    · exact ⟨c,hc,hm,hu⟩
    · exact ⟨c.reflect,c.reflect_regular hc,hm,c.reflect_useful hu⟩
  obtain ⟨b,hp,hs,h₄⟩ := ht
  have ht : v.field.upperFour := ⟨b,hp,hs,h₄⟩
  rcases Chart.classify_roots (Chart.strong_mark h₄) hp
    hv.2.2.2.2.1 hv.2.2.2.2.2.1 hv.2.2.2.2.2.2.1 with ⟨⟨w⟩⟩ | ⟨⟨w⟩⟩
  · exact .inl ⟨w.params,w.reduced hv ht hh,w.upperFour ht⟩
  · exact .inr ⟨w.params,w.reduced hv hh,w.upperFour ht⟩

end
end FourCycles
