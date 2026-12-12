module

public import FourCycles.RootCharts

@[expose] public section

/-!
# Keeping the angular and homogeneous signs during normalization

The reduction distinguishes the four cases before
passing to a regular scalar chart. The horizontal normalization
at a vanishing mixed coefficient uses an open sign condition.
-/

open Set Filter
open scoped Topology
namespace FourCycles
open Perko
noncomputable section

namespace Retention

theorem strongFour_fixed {F : Field} {a : Plane} (h : 4 ≤ (F.nest a).encard) :
    ∃ G : Field, G.discT = F.discT ∧ G.quad = F.quad ∧ G.strongFour := by
  obtain ⟨w,z,_,_,hv⟩ := one_nest_physical (n := 4) (by norm_num) h
  obtain ⟨t,ht⟩ := hv.exists
  let G := perturb F w t
  let b := z t
  by_cases hh : G.trace b = 0
  · let u : Affine := ⟨1,0,-b.1⟩
    let v := Affine.const 0
    have hu := affine_persistence G b u v 4 (by norm_num)
      (by simp [u,Affine.eval]) (by simp [v]) ht
    obtain ⟨s,hs,h₄⟩ := ((frequently_gt_nhds (0:ℝ)).and_eventually hu).exists
    refine ⟨affineLine G u v s,rfl,rfl,b,?_,h₄⟩
    rw [affineLine_trace,hh]
    simpa [u,v,Affine.const] using hs.ne'
  exact ⟨G,rfl,rfl,b,hh,ht⟩

end Retention

namespace Signed
variable {F : Field}

def vary (G : Field) (t : ℝ) : Field := {G with Y := {G.Y with xy := t}}

theorem scalar {S : Field → Prop} (hf : F.strongFour) (hs : S F)
    (hc : ∀ {X Y}, ChartChange X Y → S X → S Y)
    (ho : ∀ (G : Field), S G → G.Y.xx=0 → G.Y.xy=0 → ∀ᶠ t in 𝓝 0, S (vary G t)) :
    ∃ c : Chart, c.field.strongFour ∧ S c.field := by
  obtain ⟨G,⟨e⟩,hx⟩ := Horizontal.exists_horizontal F
  have hg := hc e hs
  by_cases hh : G.Y.xy = 0
  · have he : vary G 0 = G := by dsimp [vary]; rw [←hh]
    have hp : Continuous (fun t => Flow.coefficients (vary G t)) := by
      apply continuous_pi
      intro i
      fin_cases i <;> simp [Flow.coefficients,vary] <;> (try apply And.intro) <;> fun_prop
    have hev := Retention.eventually_strongFour (e.strongFour hf) he hp.continuousAt
    obtain ⟨t,ht,h₄,hS⟩ := ((frequently_gt_nhds (0:ℝ)).and_eventually (hev.and (ho G hg hx hh))).exists
    let v := Horizontal.scalarChange (vary G t) hx ht.ne'
    exact ⟨_,v.strongFour h₄,hc v hS⟩
  let v := Horizontal.scalarChange G hx hh
  exact ⟨_,v.strongFour (e.strongFour hf),hc v hg⟩

theorem one (hf : F.strongFour) (ht : F.discT < 0) :
    ∃ c : Chart, c.field.strongFour ∧ c.gap < 0 := by
  obtain ⟨c,hc,hd⟩ := scalar (S := fun G => G.discT<0) hf ht (fun e h => e.disc_neg h) (by
    intro G hg _ hh
    have he : vary G 0 = G := by dsimp [vary]; rw [←hh]
    have hd : Continuous (fun t => (vary G t).discT) := by dsimp only [vary, Field.discT]; fun_prop
    exact hd.continuousAt.eventually_lt continuousAt_const (he.symm ▸ hg))
  exact ⟨c,hc,by unfold Chart.gap; linarith only [c.one_direction_angle hd]⟩

theorem negative (hf : F.strongFour) (h : F.negativeDefinite) :
    ∃ c : Chart, c.field.strongFour ∧ -(1/2) < c.q ∧ c.q < 0 ∧ 0 < c.C ∧ 0 ≤ c.score := by
  obtain ⟨c,hc,hd⟩ := scalar hf h (fun e h => e.negativeDefinite h) (by
    intro G hg hx hh
    have hd := hg (1,0) (by simp)
    simp [Field.H_apply,Field.hXX,hx,hh] at hd)
  obtain ⟨hq,hC⟩ := c.negative_coefficients hd
  obtain ⟨v,⟨e⟩,hl,hu,hs⟩ := c.least_index hq hC
  obtain ⟨a,ha,h₄⟩ := e.strongFour hc
  have he := v.half_ne (Chart.strong_mark h₄) ha hs
  exact ⟨v,⟨a,ha,h₄⟩,lt_of_le_of_ne hl he.symm,hu,
    (v.negative_coefficients (e.negativeDefinite hd)).2,hs⟩

theorem positive (hf : F.strongFour) (ht : 0 < F.discT) (h : F.positiveDefinite) :
    ∃ c : Chart, c.field.strongFour ∧ 0 < c.q ∧ c.q < 1 ∧ c.C < 0 ∧ 0 ≤ c.score := by
  obtain ⟨c,hc,ht,hd⟩ := scalar (S := fun G => 0 < G.discT ∧ G.positiveDefinite)
    hf ⟨ht,h⟩ (fun e h => ⟨e.disc_pos h.1,e.positiveDefinite h.2⟩) (by
      intro G hg hx hh
      have hd := hg.2 (1,0) (by simp)
      simp [Field.H_apply,Field.hXX,hx,hh] at hd)
  obtain ⟨v,⟨e⟩,hl,hu,hs⟩ := c.small_saddle hd ht
  exact ⟨v,e.strongFour hc,hl,hu,(v.positive_coefficients (e.positiveDefinite hd)).2,hs⟩

theorem indefinite (hf : F.strongFour) (ht : 0 < F.discT) (h : F.indefinite) :
    ∃ c : Chart, c.field.strongFour ∧ 0 < c.q ∧ c.q < 1 ∧ 0 < c.C ∧ 0 ≤ c.score := by
  obtain ⟨c,hc,ht,hd⟩ := scalar (S := fun G => 0 < G.discT ∧ G.indefinite)
    hf ⟨ht,h⟩ (fun e h => ⟨e.disc_pos h.1,e.indefinite h.2⟩) (by
      rintro G ⟨hg,⟨x,hx⟩,⟨y,hy⟩⟩ _ hh
      have he : vary G 0 = G := by dsimp [vary]; rw [←hh]
      have hd : Continuous (fun t => (vary G t).discT) := by dsimp only [vary, Field.discT]; fun_prop
      have hm (x : Plane) : Continuous (fun t => (vary G t).H x) := by
        simp only [Field.H_apply,Field.hXX,Field.hXY,Field.hYY,vary]
        fun_prop
      rw [←he] at hg hx hy
      filter_upwards [continuousAt_const.eventually_lt hd.continuousAt hg,
        continuousAt_const.eventually_lt (hm x).continuousAt hx,
        (hm y).continuousAt.eventually_lt continuousAt_const hy] with t ht hx hy
      exact ⟨ht,⟨x,hx⟩,y,hy⟩)
  obtain ⟨v,⟨e⟩,hl,hu,hC⟩ := c.indefinite_saddle hd ht
  exact ⟨v,e.strongFour hc,hl,hu,hC,by unfold Chart.score; positivity⟩

end Signed
end
end FourCycles
