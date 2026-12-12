module

public import FourCycles.NegativeResidues

@[expose] public section

/-! # Reduction of the negative sink to the two-pole problem in §10 -/

namespace FourCycles
open Set Filter
open scoped Topology
noncomputable section

namespace DoubleParams

def upperSource (u : DoubleParams) : Prop :=
  ∃ a : Plane, 0 < a.2 ∧ 0 < u.field.trace a ∧ 4 ≤ (u.field.hyperbolicNest a).encard

def largeNegative (u : DoubleParams) : Prop :=
  1 < u.K ∧ u.q < -(1/2) ∧ 0 < u.C ∧ 0 < u.L ∧ 0 < u.U ∧ 0 < u.V

def moveQ (u : DoubleParams) (x : ℝ) := { u with q := u.q+x }

theorem avoid_one {u : DoubleParams} (hp : u.largeNegative) (hf : u.upperSource) :
    ∃ v : DoubleParams, v.regular ∧ v.largeNegative ∧ v.upperSource := by
  obtain ⟨hK,hq,hC,hL,hU,hV⟩ := hp
  by_cases hne : u.q ≠ -1
  · exact ⟨u,⟨hK,by linarith,by linarith,hne,by linarith⟩,⟨hK,hq,hC,hL,hU,hV⟩,hf⟩
  have heq : u.q = -1 := not_not.mp hne
  let X := fun t => (u.moveQ t).field
  have hs : u.moveQ 0 = u := by simp [moveQ]
  have hX : X 0 = u.field := by simp [X,hs]
  have hp : 1+2*u.q ≠ 0 := by linarith
  have hc : ContinuousAt (fun t => Flow.coefficients (X t)) 0 := by
    apply continuousAt_pi.mpr
    intro i
    fin_cases i <;> simp [Flow.coefficients,X,moveQ,field,chart,Perko.Chart.field] <;>
      fun_prop (disch := simp [hp])
  obtain ⟨a,hy,ha,hnum⟩ := hf
  obtain ⟨c,h₀,hcont,hh⟩ := Retention.counts hX hc a 4 (by norm_num) hnum
  have he : ContinuousAt (fun t => (X t).trace (c t)) 0 :=
    Retention.trace_continuous.continuousAt.comp (hc.prodMk hcont)
  have hL' : ContinuousAt (fun t => (u.moveQ t).L) 0 := by
    dsimp [L,moveQ]; fun_prop (disch := simp [hp])
  have hR (y : ℝ) (hy : 0 < y) : ContinuousAt (fun t => (u.moveQ t).R y) 0 := by
    dsimp [R,Perko.Chart.R,chart,moveQ,Perko.Chart.field,Field.eval,Poly.eval]
    fun_prop (disch := simp [hp,hy.ne'])
  have hU' : ContinuousAt (fun t => (u.moveQ t).U) 0 := (hR 1 one_pos).div_const _
  have hV' : ContinuousAt (fun t => (u.moveQ t).V) 0 := (hR u.K (by linarith)).neg.div_const _
  have hw : ∀ᶠ t in 𝓝 (0:ℝ), (u.moveQ t).largeNegative ∧ (u.moveQ t).upperSource := by
    filter_upwards [hh,he.eventually_const_lt (by simpa [hX,h₀] using ha),
      hcont.snd.eventually_const_lt (by simpa [h₀] using hy),
      hL'.eventually_const_lt (by simpa [hs] using hL),
      hU'.eventually_const_lt (by simpa [hs] using hU),
      hV'.eventually_const_lt (by simpa [hs] using hV),
      eventually_lt_nhds (show 0 < -(1/2)-u.q by linarith)] with t hnum hA hY hL hU hV hQ
    exact ⟨⟨hK,show u.q+t < -(1/2) by linarith,hC,hL,hU,hV⟩,⟨c t,hY,hA,hnum⟩⟩
  obtain ⟨t,ht,h,h'⟩ := ((frequently_gt_nhds 0).and_eventually hw).exists
  refine ⟨u.moveQ t,?_,h,h'⟩
  have hv := h.2.1
  exact ⟨hK,by linarith,by linarith,show u.q+t ≠ -1 by linarith,by linarith⟩

end DoubleParams

theorem negative_transfer {p : Params} (hp : Saddle.NegativeSink p) (hf : p.four) :
    ∃ v : DoubleParams, v.regular ∧ v.largeNegative ∧ v.upperSource := by
  obtain ⟨u⟩ := Oblique.negative_frame (hp.short_index hf) hp.neg (hp.four_bounds hf).1
  obtain ⟨w⟩ := u.both hp hf
  have hB : 0 < u.v.B := u.Bpos
  have hQ : u.v.q < -(1/2) := u.Qlow
  have hC : 0 < u.v.C := u.Cpos
  have hs : 0 < u.v.score := u.score
  have hL := pos_of_mul_pos_left (hs.trans_eq w.L_score.symm) (by positivity)
  have hK : 1 < w.params.K := (one_lt_div w.hr).mpr w.hrs
  have ht : w.params.largeNegative :=
    ⟨hK,hQ,div_pos hC (sq_pos_of_pos hB),hL,u.residues w hp hf⟩
  apply DoubleParams.avoid_one ht
  obtain ⟨a,hy,htr,hn⟩ := u.above hf
  refine ⟨w.change.map a,?_,?_,hn.trans (w.change.hyperbolic_le a
    (w.matrix.linear.contDiff.add contDiff_const))⟩
  · rw [w.ordinate]; exact div_pos hy w.hr
  rw [w.trace]
  exact div_pos_of_neg_of_neg htr (mul_neg_of_neg_of_pos (neg_neg_of_pos hB) w.hr)

end
end FourCycles
