module

public import FourCycles.HighReduction

@[expose] public section

/-!
# The smaller saddle in the positive definite case

The two other real directions have indices on opposite sides of one.
Both changes preserve the upper half-plane of a marked periodic orbit.
The pole test in the middle direction suffices to bound the smaller
saddle index if the two residues in that saddle chart are positive.
-/

namespace FourCycles.Definite
open Set Filter Oblique
open scoped Topology
noncomputable section

/-- Positive corrected coefficient singles out the smaller saddle. -/
structure Small (p : Params) : Prop where
  A : 0 < p.A
  q : 0 < p.q
  k : 0 < p.k
  C : p.C < 0
  θ : 0 < p.θ

namespace Small
variable {p : Params} (h : Small p)
include h

theorem qlt : p.q < 1 := sub_pos.mp h.k
theorem range : p.saddleRange := p.saddleRange_of_positive h.A h.q h.qlt
theorem tpos : 0 < p.t := inv_pos.mpr (by linarith [h.q])

theorem discriminant : disc p = p.t^2+4*p.k*p.θ := by
  unfold disc Params.t Params.θ
  have hk := h.k.ne'
  have hq := h.range.2.2.2
  field_simp
  ring

theorem arguments : 0 < Real.sqrt (disc p) ∧ Real.sqrt (disc p) < 1 := by
  have hd : 0 < disc p := by rw [h.discriminant]; exact add_pos (sq_pos_of_pos h.tpos) (mul_pos (mul_pos (by norm_num) h.k) h.θ)
  have he : disc p < 1 := by unfold disc; linarith only [mul_neg_of_pos_of_neg h.k h.C]
  exact ⟨Real.sqrt_pos.mpr hd,by nlinarith only [he,Real.sq_sqrt hd.le]⟩

theorem roots : p.k*(minus p)^2-minus p=p.C ∧ p.k*(plus p)^2-plus p=p.C := by
  have hk := h.k.ne'
  have hd := Real.sq_sqrt (Real.sqrt_pos.mp h.arguments.1).le
  change Real.sqrt (disc p)^2 = 1+4*p.k*p.C at hd
  unfold minus plus
  constructor <;> field_simp <;> linarith only [hd]

theorem angle : 0 < minus p ∧ minus p < plus p ∧ p.k*plus p < 1 := by
  obtain ⟨hd,he⟩ := h.arguments
  have hk := h.k
  unfold minus plus
  refine ⟨div_pos (by linarith) (by positivity),div_lt_div_of_pos_right (by linarith) (by positivity),?_⟩
  field_simp
  linarith

theorem determinant {r : ℝ} (hr : r ∈ Icc (minus p) (plus p)) : 0 < c p r := by
  obtain ⟨hl,_,hu⟩ := h.angle
  have he := (mul_le_mul_of_nonneg_left hr.2 h.k.le).trans_lt hu
  unfold Params.k at he
  unfold c
  linarith only [he,mul_pos h.q (hl.trans_le hr.1)]

theorem cminus : 0 < c p (minus p) := h.determinant (left_mem_Icc.mpr h.angle.2.1.le)
theorem cplus : 0 < c p (plus p) := h.determinant (right_mem_Icc.mpr h.angle.2.1.le)

theorem converted {r : ℝ} (hr : p.k*r^2-r=p.C) (hc : 0 < c p r) :
    p.k*p.θ = (Q p r-p.q)*p.t^2*mixed p r*c p r^2 := by
  have hk := h.k
  have hq := h.range.2.2.2
  have ht : σ p r = 1 := ite_eq_right hc.not_gt
  unfold mixed
  rw [ht,one_mul]
  unfold Params.θ Params.t Q
  rw [← hr]
  field_simp [hq, mul_comm p.q 2]
  unfold c Params.k
  ring

theorem direction_low : 0 < Q p (minus p) ∧ Q p (minus p) < p.q ∧ mixed p (minus p) < 0 := by
  let r := minus p
  have hc := h.cminus
  have hh : 2*p.k*r < 1 := by
    rw [show 2*p.k*r = 1-Real.sqrt (disc p) from mul_div_cancel₀ _ (mul_ne_zero two_ne_zero h.k.ne')]
    linarith [h.arguments.1]
  have hlt : Q p r < 1 := by
    apply (div_lt_one hc).mpr
    unfold c Params.k at *
    linarith only [hh]
  have hσ : σ p r = 1 := ite_eq_right hc.not_gt
  have hm : mixed p r < 0 := by
    rw [mixed,hσ,one_mul]
    linarith only [mul_lt_mul_of_pos_left hlt h.q,h.qlt]
  have hk := mul_pos h.k h.θ
  rw [h.converted h.roots.1 hc] at hk
  have hn : Q p r < p.q := by
    by_contra! hle
    exact hk.not_ge (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (sub_nonneg.mpr hle) (sq_nonneg _)) hm.le) (sq_nonneg _))
  exact ⟨div_pos h.angle.1 hc,hn,hm⟩

theorem direction_high : 1 < Q p (plus p) ∧ 0 < mixed p (plus p) := by
  let r := plus p
  have hc := h.cplus
  have hh : 1 < 2*p.k*r := by
    rw [show 2*p.k*r = 1+Real.sqrt (disc p) from mul_div_cancel₀ _ (mul_ne_zero two_ne_zero h.k.ne')]
    linarith [h.arguments.1]
  have hgt : 1 < Q p r := by
    apply (one_lt_div hc).mpr
    unfold c Params.k at *
    linarith only [hh]
  have hk := mul_pos h.k h.θ
  rw [h.converted h.roots.2 hc] at hk
  exact ⟨hgt,pos_of_mul_pos_right (pos_of_mul_pos_left hk (sq_nonneg _))
    (mul_nonneg (sub_pos.mpr (h.qlt.trans hgt)).le (sq_nonneg _))⟩

theorem beta_gt (ha : 0 < p.α) (hb : 0 ≤ p.β) (hg : Paired.gap p) : p.θ < p.β := by
  have hp : 0 < p.p := div_pos h.A (by linarith [h.A])
  have hp' : p.p < 1 := (div_lt_one (by linarith [h.A])).mpr (by linarith)
  have hk' : p.k < 1 := sub_lt_self _ h.q
  obtain ⟨l,r,hl,hl',hr,hr',he⟩ := hg
  have hi : 0 < Paired.L p l := div_pos (sq_pos_of_pos hl) (sub_pos.mpr hl')
  have ho : 0 < Paired.R p r := div_pos (sq_pos_of_pos (hp.trans hr)) (sub_pos.mpr hr)
  have hM (z : ℝ) (hz : 0 < z) (hz' : z < 1) (hne : z ≠ p.p) : 0 < Paired.gm p z := by
    have h₀ := mul_pos (mul_pos h.k hp) (sub_pos.mpr hz')
    have h₁ := mul_pos (mul_pos (sub_pos.mpr hk') (sub_pos.mpr hp')) hz
    refine div_pos (mul_pos (mul_pos hp (sub_pos.mpr hz')) ?_)
      (mul_pos h.k (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)))
    linarith only [h₀,h₁]
  have hF (z : ℝ) (hz : 0 < z) (hz' : z < 1) : p.f z < 1 := by
    apply (div_lt_one h.k).mpr
    linarith only [mul_pos hz (sub_pos.mpr hz'),mul_pos h.k hz]
  have h₁ : 0 < Paired.mean p (Paired.gm p) l r :=
    div_pos (add_pos (mul_pos hi (hM _ hl (hl'.trans hp') hl'.ne))
      (mul_pos ho (hM _ (hp.trans hr) hr' hr.ne'))) (add_pos hi ho)
  have h₂ : Paired.mean p p.f l r < 1 := (div_lt_one (add_pos hi ho)).mpr (by
    linarith only [mul_lt_mul_of_pos_left (hF l hl (hl'.trans hp')) hi,
      mul_lt_mul_of_pos_left (hF r (hp.trans hr) hr') ho])
  linarith only [mul_pos (div_pos ha h.A) h₁,he,mul_le_mul_of_nonneg_left h₂.le hb]

theorem high (hf : p.four) (hb : 0 ≤ p.β) (hq : 1/3 < p.q) : False := by
  have ha := Params.alpha_of_four h.range hf
  obtain ⟨s,hs⟩ := Saddle.short_of_four p h.range hf
  have hg := s.gap_of_short h.range (by linarith [h.q]) h.k ha hs
  have hβ := h.beta_gt ha hb hg
  have hk : Saddle.SinkRange p := ⟨h.A,h.q,h.k,ha,h.θ,hβ⟩
  obtain ⟨hq',hA⟩ := hk.high hq hs
  have hp : 2/3 < p.p := (lt_div_iff₀ (by linarith)).mpr (by linarith)
  have hp' : p.p < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have ht : p.pStar < p.p := by unfold Params.pStar Params.k; linarith
  have hl : p.f p.p < 0 := div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (sub_pos.mpr hp') (by unfold Params.k; linarith)) h.k
  have hu : chartRange p (1/2) :=
    ⟨h.A,⟨h.q,hq',h.C.ne,h.θ⟩,ha,hβ,ht,hl.trans (div_pos h.θ (h.θ.trans hβ))⟩
  have hQ : 3/2 < Q p (plus p) := by
    have hh := h.direction_high.2
    rw [mixed,show σ p (plus p) = 1 from ite_eq_right h.cplus.not_gt,one_mul] at hh
    apply lt_of_mul_lt_mul_left _ h.q.le
    linarith only [hh,hq']
  obtain ⟨u,rfl,_⟩ := lower_of_data_wide hu h.roots.2 h.cplus hQ h.direction_high.2
  obtain ⟨m,hm,hm',hc⟩ := hf
  have hh := u.unique_of_large (u.b_pos hg) (u.b_large hg hq.le).le hm' hm
  have hsub : u.p.field.cyclesIn m upperHalfPlane ⊆ u.p.field.nest m := fun _ h => h.1.1
  exact (by norm_num : ¬ (4:ℕ∞) ≤ 1) (hc.trans ((encard_mono hsub).trans hh))

/-- A strong sink with nonnegative second residue and four hyperbolic
cycles satisfies all strict inequalities of the reduced problem. -/
theorem sink (hf : p.four) (hb : 0 ≤ p.β) : p.admissible := by
  have ha := Params.alpha_of_four h.range hf
  obtain ⟨s,hs⟩ := Saddle.short_of_four p h.range hf
  have hg := s.gap_of_short h.range (by linarith [h.q]) h.k ha hs
  have hβ := h.beta_gt ha hb hg
  have hk : Saddle.SinkRange p := ⟨h.A,h.q,h.k,ha,h.θ,hβ⟩
  have hq : p.q < 1/3 := by
    by_contra! hn
    have hp := h.q
    have hA := h.A
    have hp' := h.qlt
    have hc : ContinuousAt (fun t => Flow.coefficients (p.shiftQ t).field) p.q := by
      apply continuousAt_pi.mpr
      intro i
      fin_cases i <;> simp [Flow.coefficients,Params.shiftQ,Params.field] <;> fun_prop (disch := positivity)
    have hθ : ContinuousAt (fun t => (p.shiftQ t).θ) p.q := by
      unfold Params.θ Params.k Params.shiftQ; dsimp; fun_prop (disch := positivity)
    have hB : ContinuousAt (fun t => (p.shiftQ t).β) p.q := by
      unfold Params.β Params.R Params.xNull Params.shiftQ; dsimp; fun_prop (disch := positivity)
    have hv := Retention.normal_four (p := p.shiftQ) (x := p.q) (by simpa [Params.shiftQ] using hf) hc
    obtain ⟨t,ht,ht',h₁,h₂,h₃⟩ := ((frequently_gt_nhds p.q).and_eventually
      ((eventually_lt_nhds h.qlt).and ((hθ.eventually_const_lt h.θ).and
        ((hB.eventually_const_lt (h.θ.trans hβ)).and hv)))).exists
    have hw : Small (p.shiftQ t) := ⟨h.A,h.q.trans ht,sub_pos.mpr ht',h.C,h₁⟩
    exact hw.high h₃ h₂.le (hn.trans_lt ht)
  exact ⟨h.A,⟨h.q,hq,h.C.ne,h.θ⟩,hk.strict hs hq⟩

end Small
end
end FourCycles.Definite
