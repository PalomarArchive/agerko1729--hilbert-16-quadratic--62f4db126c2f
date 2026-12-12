module

public import FourCycles.SourceWeakTerminal
public import FourCycles.SourceRotation

@[expose] public section

/-!
# The continued opposite-root chart

In the large-ratio case the leading damping coefficient remains
negative as the positive root moves through the mark. The normalized
parameters depend continuously on the position of that root.
-/
open Set Filter
open scoped Topology
noncomputable section
namespace FourCycles.DoubleParams
variable {p : DoubleParams} {s u : ℝ}

theorem radius_pos (hK : -1 < p.K) (hs : 1 ≤ s) : 0 < p.openRadius s := by
  unfold openRadius
  linarith only [mul_nonneg (show 0 ≤ 1+p.K by linarith only [hK]) (sub_nonneg.mpr hs)]

theorem reach_strict (hK : -1 < p.K) (hK' : p.K < 0) (hu : 1 ≤ u) (h : u < s) :
    p.reach u < p.reach s := by
  have hu' := zero_lt_one.trans_le hu
  have hs := hu'.trans h
  unfold reach
  rw [div_lt_div_iff₀ (sq_pos_of_pos hu') (sq_pos_of_pos hs)]
  have hpos : 0 < (s-u)*(u*p.openRadius s-p.K*s) :=
    mul_pos (sub_pos.mpr h) (sub_pos.mpr ((mul_neg_of_neg_of_pos hK' hs).trans
      (mul_pos hu' (radius_pos hK (hu.trans h.le)))))
  unfold openRadius at hpos
  linarith only [hpos]

theorem reach_cont (hs : 0 < s) : ContinuousAt p.reach s := by
  unfold reach
  have hn := (sq_pos_of_pos hs).ne'
  fun_prop

theorem reach_after (hK : -1 < p.K) (hK' : p.K < 0) (hs : 1 ≤ s) :
    Tendsto (fun u => p.reach s-p.reach u) (𝓝[>] s) (𝓝[<] 0) := by
  have hc : ContinuousAt (fun u => p.reach s-p.reach u) s :=
    continuousAt_const.sub (reach_cont (zero_lt_one.trans_le hs))
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · simpa only [sub_self] using hc.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact sub_neg.mpr (reach_strict hK hK' hs hu)

def otherSize (p : DoubleParams) (u : ℝ) := -p.K*u/p.openRadius u

def along (p : DoubleParams) (u : ℝ) : Params :=
  let B := p.reach u-1
  let v := p.otherSize u
  ⟨p.q,p.C/B^2,u/v,p.e/(B^2*v),(p.j+p.reach u*p.chart.g)/(B*v)^2⟩

theorem along_roots (hK : -1 < p.K) (hK' : p.K < 0) (hP : 1+2*p.q ≠ 0)
    (hs : 1 ≤ s) : ∃ w : (p.twist (p.reach s)).Roots, w.r = s ∧ w.params = p.along s := by
  obtain ⟨w,hw,hA⟩ := opposite_roots hK' hP hs (radius_pos hK hs)
  have h : w.s = p.otherSize s := by
    change w.r/w.s = _ at hA
    rw [hw,div_eq_div_iff w.hs.ne' (neg_pos.mpr hK').ne'] at hA
    exact (eq_div_iff (radius_pos hK hs).ne').mpr (by linarith only [hA])
  refine ⟨w,hw,?_⟩
  unfold Perko.Chart.Roots.params
  rw [hw,h]
  rfl

def weakSigns (p : Params) : Prop := p.θ < p.β ∧ p.pStar < p.p ∧ p.f p.p < p.θ/p.β

theorem along_signs (hK : -1 < p.K) (hK' : p.K < 0) (hs : 1 ≤ s)
    (hi : Saddle.LowIndex (p.along s)) (h : weakSigns (p.along s)) :
    ∀ᶠ u in 𝓝 s, weakSigns (p.along u) := by
  have hpos := zero_lt_one.trans_le hs
  have hb : p.reach s-1 ≠ 0 := (sub_neg.mpr (opp_reach hK' hs (radius_pos hK hs)).2).ne
  have hv : p.otherSize s ≠ 0 := (div_pos (mul_pos (neg_pos.mpr hK') hpos) (radius_pos hK hs)).ne'
  have hB : ContinuousAt (fun t => p.reach t-1) s := (reach_cont hpos).sub continuousAt_const
  have hV : ContinuousAt p.otherSize s := by
    apply (continuousAt_const.mul continuousAt_id).div _ (radius_pos hK hs).ne'
    unfold openRadius
    fun_prop
  have hA : ContinuousAt (fun t => (p.along t).A) s := continuousAt_id.div hV hv
  have hC : ContinuousAt (fun t => (p.along t).C) s := continuousAt_const.div (hB.pow 2) (pow_ne_zero _ hb)
  have he : ContinuousAt (fun t => (p.along t).e) s :=
    continuousAt_const.div ((hB.pow 2).mul hV) (mul_ne_zero (pow_ne_zero _ hb) hv)
  have hj : ContinuousAt (fun t => (p.along t).j) s :=
    (continuousAt_const.add ((reach_cont hpos).mul continuousAt_const)).div
      ((hB.mul hV).pow 2) (pow_ne_zero _ (mul_ne_zero hb hv))
  have hd : 1+(p.along s).A ≠ 0 := by linarith [hi.reg.1]
  have hθ : ContinuousAt (fun t => (p.along t).θ) s := hC.add continuousAt_const
  have hβ : ContinuousAt (fun t => (p.along t).β) s := by
    have hm (t : ℝ) : (p.along t).R (-1) = (p.along t).C-(p.along t).e+(p.along t).j-
        (p.along t).A^2*(1+p.q)*(1+2*p.q)⁻¹^2 := (p.along t).R_at_neg_one hi.reg.2.2.2
    unfold Params.β
    simp_rw [hm]
    exact (((hC.sub he).add hj).sub (((hA.pow 2).mul continuousAt_const).mul continuousAt_const)).div
      (continuousAt_const.add hA) hd
  have hr : ContinuousAt (fun t => (p.along t).p) s := hA.div (continuousAt_const.add hA) hd
  have hf : ContinuousAt (fun t => (p.along t).f (p.along t).p) s :=
    ((continuousAt_const.sub hr).mul (continuousAt_const.sub hr)).div_const _
  have hstar : ContinuousAt (fun t => (p.along t).pStar) s := continuousAt_const
  exact (hθ.eventually_lt hβ h.1).and ((hstar.eventually_lt hr h.2.1).and
    (hf.eventually_lt (hθ.div hβ (hi.θ.trans h.1).ne') h.2.2))

end FourCycles.DoubleParams

namespace FourCycles.Saddle.LowIndex
open DoubleParams
variable {p : Params} (hi : LowIndex p)
include hi

theorem large_A (hp : p.pStar < p.p) : 1 < p.A := by
  have he : 1/2 < p.pStar := by unfold Params.pStar Params.k;linarith [hi.hi]
  have h := (lt_div_iff₀ (show 0 < 1+p.A by linarith [hi.reg.1])).mp (he.trans hp)
  linarith only [h]

theorem large_K (hp : p.pStar < p.p) : -1 < p.negativeDouble.K ∧ p.negativeDouble.K < 0 :=
  ⟨(lt_div_iff₀ hi.reg.1).mpr (by linarith only [hi.large_A hp]),div_neg_of_neg_of_pos neg_one_lt_zero hi.reg.1⟩

theorem rotated {t : ℝ} (ht : t ∈ Ico 0 1) (w : (p.negativeDouble.twist t).Roots) : LowIndex w.params := by
  have hq : w.params.q = p.q := rfl
  have hk : w.params.k = p.k := rfl
  have hC : p.C ≤ w.params.C := by
    change p.C ≤ p.C/(t-1)^2
    apply (le_div_iff₀ (sq_pos_of_neg (sub_neg.mpr ht.2))).mpr
    have hs : (t-1)^2 ≤ 1 := by nlinarith only [mul_nonneg ht.1 (sub_nonneg.mpr ht.2.le),ht.1]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hs hi.C.le
  have hθ : p.θ ≤ w.params.θ := by unfold Params.θ; rw [hq,hk]; exact add_le_add_left hC _
  exact ⟨⟨div_pos w.hr w.hs,hi.reg.2⟩,hi.lo,hi.hi,hi.C.trans_le hC,hi.θ.trans_le hθ⟩

end FourCycles.Saddle.LowIndex
