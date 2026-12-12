module

public import FourCycles.SourceEnd
public import FourCycles.SourceTime

@[expose] public section

/-!
# From three low-index source orbits to four hyperbolic sink cycles

This route through the terminal weak focus gives the source
reduction in §§10.4 and 11.4 without a separate deformation outside
the class of quadratic fields.
-/
open Set Filter
open scoped Topology
noncomputable section
namespace FourCycles.Saddle.LowIndex
open DoubleParams
variable {p : Params} (hi : LowIndex p) {a : Plane} {t : ℝ}
include hi

theorem curv_before (hs : p.pStar < p.p) (he : p.negativeDouble.field.eval a = 0)
    (ha : 1 < a.2) (ht : t ∈ Ico 0 (p.negativeDouble.reach a.2)) :
    (p.negativeDouble.twistMotion a).curv t := by
  let d := p.negativeDouble
  obtain ⟨hK,hK'⟩ := hi.large_K hs
  obtain ⟨u,hu,rfl⟩ := opp_reach_exists ha.le (Ico_subset_Icc_self ht)
  have hlt : u < a.2 := hu.2.lt_of_ne fun e => ht.2.ne (congrArg d.reach e)
  have h := opp_reach hK' hu.1 (radius_pos hK hu.1)
  obtain ⟨w,hw,_⟩ := along_roots hK hK' hi.reg.2.2.2 hu.1
  have hi' := hi.rotated h w
  have hB : (d.twist (d.reach u)).B < 0 := sub_neg.mpr h.2
  intro x hx hh hn
  exact w.neutral_response hB hi'.reg hi'.index hi'.response
    ((d.twist_stationary _ _).mpr he) (hw.trans_lt hlt) hx hh hn

omit hi in
theorem sink_transfer {c : Perko.Chart} (w : c.Roots) (hp : w.params.saddleRange)
    (hb : c.B < 0) (hy : 0 < a.2) (ht : 0 < c.field.trace a)
    (hf : 4 ≤ (c.field.hyperbolicNest a).encard) : 0 < w.params.α ∧ w.params.four := by
  let m := w.change.map a
  have hpos : 0 < m.2 := by unfold m; rw [w.ordinate]; exact div_pos hy w.hs
  have hneg : w.params.field.trace m < 0 := by
    unfold m
    rw [w.trace]
    exact div_neg_of_pos_of_neg ht (mul_neg_of_neg_of_pos hb w.hs)
  have h₄ : 4 ≤ (w.params.field.hyperbolicNest m).encard :=
    hf.trans (w.change.hyperbolic_le a (w.matrix.linear.contDiff.add contDiff_const))
  have hm := Perko.Chart.strong_mark h₄
  have hα : 0 < w.params.α := by
    rcases Params.sign_of_upper_mark hp hpos hm with h|h|h
    · exact h.2
    · exact (hneg.ne h.1).elim
    exact (hneg.not_ge h.1.le).elim
  rw [Params.hyperbolic_upper hp hpos] at h₄
  exact ⟨hα,m,hpos,⟨(disk_marks _).subset_good hm,hneg⟩,h₄⟩

theorem sink_after (hs : p.pStar < p.p) (ha : 1 < a.2)
    (B : Band p.negativeDouble a) {x : ℝ}
    (hc : (p.negativeDouble.twistMotion a).surviving B 1 (p.negativeDouble.reach a.2) x) :
    ∃ q : Params, q.q = p.q ∧ LowIndex q ∧ q.strict ∧ q.four := by
  let d := p.negativeDouble
  let b := d.reach a.2
  obtain ⟨hK,hK'⟩ := hi.large_K hs
  have hb : b ∈ Ico 0 1 := opp_reach hK' ha.le (radius_pos hK ha.le)
  have hb' : 0 < b := by
    have h := reach_strict hK hK' le_rfl ha
    simpa only [show p.negativeDouble.reach 1 = 0 by simp [reach]] using h
  have hpos := B.l.pos.trans hc.1.1
  have hhit : SelfHit (d.twist b).field a x := by simpa only [one_mul,twistMotion] using hc.2.1
  have hnon : 1 ≤ deriv (rayReturn (d.twist b).field a) x := by
    simpa only [one_mul,sub_nonneg,twistMotion] using hc.2.2.1
  obtain ⟨w,hw,he⟩ := along_roots hK hK' hi.reg.2.2.2 ha.le
  have hB : (d.twist b).B < 0 := sub_neg.mpr hb.2
  have h := w.source_end hB (hi.rotated hb w) ((d.twist_stationary b a).mpr B.stationary)
    hw.symm hpos hhit hnon
  have hsign : weakSigns (d.along a.2) := by
    rw [←he]
    obtain ⟨v,hv⟩ := h.shape
    exact ⟨h.beta,hv.star,h.ratio⟩
  have hne := along_signs hK hK' ha.le (he ▸ h.index) hsign
  have hnear := (reach_after hK hK' ha.le).eventually (beyond_four B hb' hB w h hc)
  have good : ∀ᶠ u in 𝓝[>] a.2, 1 ≤ u ∧ weakSigns (d.along u) ∧
      0 < (d.twist (d.reach u)).field.trace a ∧ 4 ≤ ((d.twist (d.reach u)).field.hyperbolicNest a).encard := by
    filter_upwards [hne.filter_mono nhdsWithin_le_nhds,hnear,self_mem_nhdsWithin] with u h₁ h₂ h₃
    have hcancel : b-(p.negativeDouble.reach a.2-p.negativeDouble.reach u) = d.reach u := by
      change b-(b-d.reach u) = d.reach u
      ring
    rw [hcancel] at h₂
    exact ⟨(ha.trans h₃).le,h₁,h₂⟩
  obtain ⟨u,hu,hweak,ht,hfour⟩ := good.exists
  obtain ⟨v,_,heq⟩ := along_roots hK hK' hi.reg.2.2.2 hu
  have hbound := opp_reach hK' hu (radius_pos hK hu)
  have hv := hi.rotated hbound v
  obtain ⟨hα,hf⟩ := sink_transfer v hv.reg (sub_neg.mpr hbound.2) B.positive ht hfour
  exact ⟨v.params,rfl,hv,⟨hα,heq.symm ▸ hweak⟩,hf⟩

/-- If the given upper nest has more than two cycles, there is
a four-cycle hyperbolic sink nest at the same angular index. -/
theorem sink_or_two {m : Plane} (he : p.field.eval m = 0) (hy : p.A < m.2) :
    (p.field.nest m).encard ≤ 2 ∨ ∃ q : Params, q.q = p.q ∧ LowIndex q ∧ q.strict ∧ q.four := by
  rcases le_or_gt p.p p.pStar with hu|hu
  · exact .inl (hi.bounded_two hu he hy)
  let d := p.negativeDouble
  let w := p.initialRoots hi.reg.1 hi.reg.2.2.2
  have hwp : w.params = p := p.initial_params _ _
  let a := w.change.map.symm m
  have hma : w.change.map a = m := w.change.map.apply_symm_apply _
  have hmark : d.field.eval a = 0 := by
    apply w.change.symm.equilibrium
    rwa [hwp]
  have ha : 1 < a.2 := by
    have h := w.ordinate a
    rw [hma] at h
    change m.2 = a.2/(1/p.A) at h
    rw [one_div,div_inv_eq_mul] at h
    exact (mul_lt_mul_iff_left₀ hi.reg.1).mp (by simpa only [one_mul,h] using hy)
  have hs := hi.large_K hu
  let b := d.reach a.2
  have hb : 0 ≤ b := (opp_reach hs.2 ha.le (radius_pos hs.1 ha.le)).1
  let v := d.twistMotion a
  by_cases hex : ∃ (B : Band d a) (x : ℝ), v.surviving B 1 b x
  · obtain ⟨B,x,h⟩ := hex
    exact .inr (hi.sink_after hu ha B h)
  have htest : v.terminalTest 1 b := by
    refine ⟨?_,fun B x hx => hex ⟨B,x,hx⟩⟩
    intro t ht
    simpa only [one_mul,Deformation.curv] using hi.curv_before hu hmark ha ht
  have ht := v.count_terminal (zero_lt_one.trans ha) one_ne_zero hb htest
  have eq := w.change.nest_count a
  rw [hma,hwp] at eq
  exact .inl (eq.symm.trans_le ht)

theorem to_sink (ha : p.α < 0) (hf : p.field.upperFour) :
    ∃ q : Params, q.q = p.q ∧ LowIndex q ∧ q.strict ∧ q.four := by
  obtain ⟨m,hy,_,h₄⟩ := hf
  have h := Perko.Chart.strong_mark h₄
  rcases hi.sink_or_two ((disk_marks p.field).subset_good h).1 (Params.source_height hi.reg ha hy h) with hs|hs
  · have hv := (h₄.trans (p.field.hyperbolic_count m)).trans hs
    norm_num at hv
  exact hs

end FourCycles.Saddle.LowIndex
