module

public import FourCycles.HeightDrop

@[expose] public section

/-! # Positivity of the paired difference in Lemma 5.2 -/

namespace FourCycles.Saddle.Shape
open Set
noncomputable section
variable {p : Params} (w : Shape p)

theorem unit_ν (hb : w.b = p.k) {x : ℝ} (hx : x < 1) : w.ν x = w.ρ x := by
  have hc : w.c = 1 := by simp [c,hb]
  have hP : w.P = 1 := by simp [P,Params.f,hb]
  simp [ν_eq,κ,hc,hP,(sub_pos.mpr hx).ne']

theorem unit_dif {n : ℝ} (hb : w.b = p.k) (s : w.peak.Pair n) :
    w.dif n = (2-3*p.k)*(1/(w.b-z (w.peak.partner n)) + 1/(z n-w.b)) := by
  obtain ⟨hl,hu,hv⟩ := w.positions s
  have hc : w.c = 1 := by simp [c,hb]
  rw [dif,w.unit_ν hb (hl.trans w.one),w.unit_ν hb (hv.trans_le w.P_le),
    w.ρ_eq hl.ne,w.ρ_eq hu.ne',hc,show w.b-z n = -(z n-w.b) by ring,div_neg,hb]
  ring

theorem unit_ratio {n : ℝ} (hb : w.b = p.k) (s : w.peak.Pair n) :
    ∃ a : ℝ, 0 < a ∧ w.ratio n = 1+(2-3*p.k)*a := by
  obtain ⟨t,ht,h⟩ := w.slope s le_rfl s.right
  have r := s.shrink ⟨ht.1,ht.2.le⟩
  obtain ⟨hl,hu,_⟩ := w.positions r
  have hh := w.factor_pos r
  have hn := s.right
  refine ⟨(1/(w.b-z (w.peak.partner t)) + 1/(z t-w.b))*w.factor t*(n-w.peak.b),by positivity,?_⟩
  rw [w.ratio_b,w.unit_dif hb r] at h
  linear_combination -h

theorem unit_pos (hp : p.saddleRange) {n : ℝ} (hb : w.b = p.k) (s : w.peak.Pair n)
    (hk : 2/3 ≤ p.k) (ha : p.p ≤ p.k) (hstrict : 2/3 < p.k ∨ p.p < p.k) : 0 < w.Δ n := by
  obtain ⟨t,ht,h⟩ := w.mean hp s
  have r := s.shrink ⟨ht.1,ht.2.le⟩
  obtain ⟨hl,hu,_⟩ := w.positions r
  obtain ⟨u,hp',hg⟩ := w.unit_ratio hb r
  have hg' : w.ratio t ≤ 1 := by rw [hg]; nlinarith
  have hr : 0 < w.ratio t := div_pos (w.H_pos (w.B_pos.trans ht.1)) (w.H_pos r.left.1)
  have hg₁ : 1 ≤ w.X t := le_add_of_nonneg_right (div_nonneg (by linarith) (by linarith))
  have hg₂ : w.X (w.peak.partner t) ≤ 1 := add_le_of_nonpos_right
    (div_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
  have hh := mul_le_of_le_one_right hr.le hg₂
  have hs : 0 < w.δ t := by
    apply sub_pos.mpr
    rcases hstrict with hs | hs
    · exact hh.trans_lt ((show w.ratio t < 1 by rw [hg]; nlinarith).trans_le hg₁)
    exact (hh.trans hg').trans_lt (lt_add_of_pos_right _ (div_pos (by linarith) (by linarith)))
  rw [← h]; exact mul_pos hs (mul_pos (w.rate_pos hp r) (sub_pos.mpr s.right))

theorem unit_equal (hp : p.saddleRange) {n : ℝ} (hb : w.b = p.k) (s : w.peak.Pair n)
    (hk : p.k = 2/3) (ha : p.p = p.k) : w.Δ n = 0 := by
  obtain ⟨t,ht,h⟩ := w.mean hp s
  obtain ⟨u,_,hu⟩ := w.unit_ratio hb (s.shrink ⟨ht.1,ht.2.le⟩)
  have he : w.ratio t = 1 := by rw [hu,hk]; ring
  rw [← h]; simp [δ,X,he,ha,hb]

theorem A_le_B (hb : p.p ≤ w.b) : p.A ≤ w.B := by
  by_contra! hh
  exact ((w.z_B.symm.trans_lt (z_order w.B_pos hh)).not_ge hb)

theorem paired_gt (hp : p.saddleRange) {l n : ℝ} (hl : 0 < l) (hlA : l < p.A)
    (hAn : p.A < n) (he : height p l = height p n) (hB : p.A ≤ w.B)
    (hd : ∀ t, w.peak.Pair t → 0 < w.Δ t) : w.U l < w.U n := by
  have hln := hlA.trans hAn
  have hlB := hlA.trans_le hB
  by_cases hn : n ≤ w.B
  · exact w.peak.inc ⟨hl,hlB.le⟩ ⟨hl.trans hln,hn⟩ hln
  have hn' := le_of_not_ge hn
  by_contra! h
  have hh := w.peak.inc ⟨hl,hlB.le⟩ ⟨w.B_pos,le_rfl⟩ hlB
  have hc : ContinuousOn w.U (Icc w.B n) := fun y hy =>
    (w.derivative (w.B_pos.trans_le hy.1)).continuousAt.continuousWithinAt
  obtain ⟨t,ht,hU⟩ := intermediate_value_Icc' hn' hc ⟨h,hh.le⟩
  obtain ⟨s,hs⟩ := w.peak.pair_of_eq hl (hlB.trans_le ht.1) hU.symm
  have h₀ := hd t s
  rw [Δ,hs,he,sub_pos] at h₀
  exact h₀.not_ge ((height_mono p hp).monotoneOn (hB.trans ht.1) hAn.le ht.2)

end
end FourCycles.Saddle.Shape

namespace FourCycles.Saddle
open Set
noncomputable section
variable {p : Params}

theorem D_pos (hp : p.saddleRange) {l n : ℝ} (hl : 0 < l) (hlA : l < p.A)
    (hAn : p.A < n) (he : height p l = height p n) (hk : 2/3 ≤ p.k)
    (ha : p.p ≤ p.k) (hstrict : 2/3 < p.k ∨ p.p < p.k) : 0 < D p l n := by
  have hk' : 0 < p.k := by linarith
  have hln := hlA.trans hAn
  apply div_pos _ (sub_pos.mpr (Real.rpow_lt_rpow hl.le hln hk'))
  rw [sub_pos]
  rcases lt_or_ge p.k 1 with hu | hu
  · let w : Shape p := ⟨p.k,hk',hu,le_rfl⟩
    have ht := w.paired_gt hp hl hlA hAn he (w.A_le_B ha)
      (fun _ s => w.unit_pos hp rfl s hk ha hstrict)
    simpa only [Shape.U,w,Params.f,sub_self,mul_zero,zero_div,zero_mul,sub_zero] using ht
  have hq : p.q ≤ 0 := by unfold Params.k at hu; linarith
  have hm : StrictMonoOn (J p) (Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi _) (fun y hy => (J_deriv p hy).continuousAt.continuousWithinAt)
    rw [interior_Ioi]
    intro y hy
    rw [(J_deriv p hy).deriv]
    have ha := mul_nonpos_of_nonpos_of_nonneg hq (le_of_lt hy)
    have hs := S_pos p hy
    have ht : 0 < y := hy
    have he : 0 < p.k-p.q*y := by linarith
    unfold Jd; positivity
  exact hm hl (hl.trans hln) hln

end
end FourCycles.Saddle
