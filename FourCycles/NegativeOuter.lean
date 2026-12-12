module

public import FourCycles.NegativeFrame

@[expose] public section

/-! # Exclusion in the larger negative saddle with opposite roots -/

namespace FourCycles.Perko.Chart
open Set Filter
open scoped Topology
noncomputable section
variable {v : Chart}

def aboveSink (v : Chart) : Prop :=
  ∃ a : Plane, 0 < a.2 ∧ v.field.trace a < 0 ∧ 4 ≤ (v.field.hyperbolicNest a).encard

theorem Roots.four_sink (w : v.Roots) (hf : v.aboveSink) (hB : 0 < v.B)
    (hr : w.params.saddleRange) : w.params.four := by
  obtain ⟨a,hy,ht,h₄⟩ := hf
  have hu : 0 < (w.change.map a).2 := by rw [w.ordinate]; exact div_pos hy w.hs
  have hv := h₄.trans (w.change.hyperbolic_le a (w.matrix.linear.contDiff.add contDiff_const))
  refine ⟨_,hu,⟨(disk_marks _).subset_good (strong_mark hv),?_⟩,?_⟩
  · rw [w.trace]
    exact div_neg_of_neg_of_pos ht (mul_pos hB w.hs)
  rwa [Params.hyperbolic_upper hr hu] at hv

theorem negative_opposite (hf : v.aboveSink) (hb : 0 < v.B) (hq : v.q < -(1/2))
    (he : v.q ≠ -1) (ht : 0 < v.score) : 0 ≤ v.g := by
  by_contra! hg
  have hp : 1+2*v.q < 0 := by linarith
  have hk : 0 < 1-v.q := by linarith
  have hmult := mul_pos_of_neg_of_neg hp hg
  have hd : 0 < v.d^2+4*v.B*(1+2*v.q)*v.g := by
    linarith only [mul_pos hb hmult,sq_nonneg v.d]
  obtain ⟨a,ha,htr,hn⟩ := hf
  rcases classify_roots (strong_mark hn) ha hb.ne' hmult.ne' hd.ne' with ⟨⟨w⟩⟩ | ⟨⟨w⟩⟩
  · have hA : 0 < w.params.A := div_pos w.hr w.hs
    have hreg : w.params.saddleRange := ⟨hA,hk.ne',show v.q ≠ 0 by linarith,hp.ne⟩
    have hscore : w.params.θ*(v.B^2*((1-v.q)*(1+2*v.q)^2)) = v.score := by
      dsimp only [Params.θ,Params.k,Roots.params,score]
      have hv : 1+v.q*2 ≠ 0 := by linarith
      field_simp
    have hθ : 0 < w.params.θ := pos_of_mul_pos_left (ht.trans_eq hscore.symm) (by positivity)
    have h₄ := w.four_sink ⟨a,ha,htr,hn⟩ hb hreg
    have hr : Saddle.NegativeSink w.params :=
      ⟨hreg,he,show v.q < 0 by linarith,Params.alpha_of_four hreg h₄,hθ.le⟩
    exact (hr.short_index h₄).not_ge hq.le
  have hh := mul_pos (mul_pos hb w.hr) (w.hr.trans w.hrs)
  linarith only [w.prod,hmult,hh]

def lowerFamily (v : Chart) (t : ℝ) := { v with q := v.q+t, g := v.g-t }

/-- Open survival of the physical sink removes both exceptional equalities. -/
theorem negative_same (hf : v.aboveSink) (hb : 0 < v.B) (hq : v.q < -(1/2))
    (ht : 0 < v.score) : 0 < v.g := by
  let X := fun t => (v.lowerFamily t).field
  have hX : X 0 = v.field := by simp [X,lowerFamily]
  have hc : ContinuousAt (fun t => Flow.coefficients (X t)) 0 := by
    apply continuousAt_pi.mpr
    intro i
    fin_cases i <;> simp [Flow.coefficients,X,lowerFamily,field] <;> fun_prop
  obtain ⟨a,hy,ha,hnum⟩ := hf
  obtain ⟨c,h₀,hcont,hh⟩ := Retention.counts hX hc a 4 (by norm_num) hnum
  have he : ContinuousAt (fun t => (X t).trace (c t)) 0 :=
    Retention.trace_continuous.continuousAt.comp (hc.prodMk hcont)
  have hs : ContinuousAt (fun t => (v.lowerFamily t).score) 0 := by
    dsimp [score,lowerFamily]; fun_prop
  have hn : ∀ᶠ t in 𝓝[>] (0:ℝ), v.q+t ≠ -1 := by
    by_cases hn : v.q = -1
    · filter_upwards [self_mem_nhdsWithin] with t (h : 0 < t)
      linarith
    exact ((continuousAt_const.add continuousAt_id).eventually_ne
      (show v.q+0 ≠ -1 by simpa)).filter_mono nhdsWithin_le_nhds
  have hw : ∀ᶠ t in 𝓝 (0:ℝ), (v.lowerFamily t).aboveSink ∧
      v.q+t < -(1/2) ∧ 0 < (v.lowerFamily t).score := by
    filter_upwards [hh,he.eventually_lt_const (by simpa [hX,h₀] using ha),
      hcont.snd.eventually_const_lt (by simpa [h₀] using hy),
      hs.eventually_const_lt (by simpa [lowerFamily] using ht),
      eventually_lt_nhds (show 0 < -(1/2)-v.q by linarith)] with t hnum hA hY hS hQ
    exact ⟨⟨c t,hY,hA,hnum⟩,by linarith,hS⟩
  have hts : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht',hne,h,hq',hs⟩ := (hts.and (hn.and (hw.filter_mono nhdsWithin_le_nhds))).exists
  have hpos : 0 ≤ v.g-t := negative_opposite h hb hq' hne hs
  exact (show 0 < t from ht').trans_le (sub_nonneg.mp hpos)

end
end FourCycles.Perko.Chart
