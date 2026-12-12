module

public import FourCycles.SharpGrowth
public import FourCycles.LargeShift

@[expose] public section

/-! # Sharp bounds on both corrected roots near m = 2 (§7.2) -/

namespace FourCycles.One
open Saddle Set
noncomputable section
variable {p : Params} {b : Positive.Profile} {l n : ℝ}

def maxMean (p : Params) := max p.A (Real.sqrt (index p*p.A))

theorem variance (hp : p.saddleRange) (hq : 0 < p.q) (hk : 0 < p.k)
    (hl : 0 < l) (hln : l < n) : (SinhPair.w p l n)^2 ≤ SinhPair.E p l n := by
  let w := SinhPair.w p l n
  let f := fun t => I₂ p t-2*w*I₁ p t+w^2*I₀ p t
  have he {t : ℝ} (ht : 0 < t) : HasDerivAt f ((t-w)^2*(S p t)^2/t^3) t := by
    convert! ((I₂_deriv hp ht).sub ((I₁_deriv ht).const_mul (2*w))).add ((I₀_deriv hp ht).const_mul (w^2)) using 1
    field_simp; ring
  have hv : MonotoneOn f (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
      (fun t ht => (he ht).continuousAt.continuousWithinAt)
      (fun t ht => (he (interior_subset ht)).differentiableAt.differentiableWithinAt)
    intro t ht
    have ht' : 0 < t := interior_subset ht
    rw [(he ht').deriv]; positivity
  obtain ⟨hd,_,_,h₁,h₂⟩ := SinhPair.normalized hq hk hl hln
  have hw := hv hl (hl.trans hln) hln.le
  have h₃ : w*(I₁ p n-I₁ p l)=w^2*(I₀ p n-I₀ p l) := by rw [h₁]; ring
  unfold f at hw
  change w^2 ≤ SinhPair.E p l n
  apply le_of_mul_le_mul_right _ hd
  linarith only [hw,h₃,h₂]

theorem SourceDomain.basic (d : SourceDomain p b) (h : Positive.Represents p b) :
    0 < index p ∧ index p < 2 ∧ p.A < 2 ∧ b.ρ < 4 := by
  have hq := h.q ▸ b.q_pos
  have hk : 0 < p.k := sub_pos.mpr (h.q ▸ b.q_lt)
  have hm : 0 < index p := div_pos hk hq
  have hm' : index p < 2 := by rw [index,div_lt_iff₀ hq,Params.k]; linarith only [d.q]
  have hA : p.A < 2 := by
    refine d.radius.trans ?_
    rw [largeRadius,div_lt_iff₀ (by positivity)]
    linarith only [hm']
  refine ⟨hm,hm',hA,?_⟩
  rcases le_or_gt p.A (index p) with ha | ha
  · have hs : Real.sqrt (index p*p.A) ≤ 2 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by norm_num,?_⟩
      linarith only [hm',mul_le_mul_of_nonneg_left hA.le hm.le]
    linarith only [d.lower ha,hs]
  linarith only [d.upper ha,hA]

theorem w_max (hp : p.saddleRange) (hq : 1/3 < p.q) (hk : 0 < p.k)
    (h : Pair p l n) : SinhPair.w p l n ≤ maxMean p := by
  rcases le_total p.A (index p) with ha|ha
  · exact (SinhPair.w_sqrt hp hq hk ha h).trans (le_max_right _ _)
  exact (SinhPair.w_le hp hq hk ha h).trans (le_max_left _ _)

def sharpShift (p : Params) (b : Positive.Profile) : Prop :=
  b.ρ < (1+3*(2-index p))*maxMean p ∧ 1/b.S < 3*(2-index p)/b.ρ

private theorem bounds {w E ρ S δ M : ℝ} (hw : 0 < w) (hρ : 0 < ρ) (hS : 0 < S)
    (hδ : 0 < δ) (hM : w ≤ M) (hv : w^2 ≤ E) (he : 0 ≤ E+(S-ρ)*w-ρ*S)
    (hh : E ≤ δ*(S-ρ)*w) : ρ < (1+δ)*M ∧ 1/S < δ/ρ := by
  have hl : ρ*w ≤ E := by
    rcases le_total w ρ with hr|hr
    · linarith only [he,mul_le_mul_of_nonneg_right hr hS.le]
    linarith only [hv,mul_le_mul_of_nonneg_right hr hw.le]
  have hu : E < δ*S*w := by linarith only [hh,mul_pos (mul_pos hδ hρ) hw]
  have h₁ : ρ < (1+δ)*w := by
    apply lt_of_mul_lt_mul_right _ hS.le
    linarith only [he,hu,mul_pos hρ hw]
  refine ⟨h₁.trans_le (mul_le_mul_of_nonneg_left hM (by positivity)),?_⟩
  rw [div_lt_div_iff₀ hS hρ,one_mul]
  exact lt_of_mul_lt_mul_right (hl.trans_lt hu) hw.le

theorem sharp_source (hp : p.saddleRange) (h : Positive.Represents p b)
    (hd : 0 < b.d) (dom : SourceDomain p b) (hm : 5/3 ≤ index p) (ha : 1/2 < p.A)
    {a : Plane} (hr : RegularNest p a) (hn : ¬ (p.field.nest a).Subsingleton) :
    sharpShift p b := by
  have hq := h.q ▸ b.q_pos
  have hk : 0 < p.k := sub_pos.mpr (h.q ▸ b.q_lt)
  obtain ⟨_,hm',hA,hρ⟩ := dom.basic h
  have hS : b.ρ < b.S := by
    have hh := dom.cutoff
    rw [cutoff_eq h] at hh
    nlinarith only [hh,hm,hρ]
  have hF : F p p.A ≤ 0 := by
    apply initial_nonpos hp hq hk
    apply le_trans _ ha.le
    rw [div_le_iff₀ (by positivity),Params.k]
    linarith only [dom.q]
  by_contra hf
  apply hn
  apply hr.of_duration
  right
  apply work_duration h hp hF hd
  apply work_grows_of_bracket hp h
  intro l n z hb
  have hln := z.lower.trans z.upper
  obtain ⟨u,d,hdx,h₁,h₂⟩ := SinhPair.log_derivatives hp hq hk hm' z
  obtain ⟨_,hw,hE,_⟩ := SinhPair.normalized hq hk z.pos hln
  obtain ⟨hrate,hwrate⟩ := u.strong_rate hA.le hm
  let w := SinhPair.w p l n
  let E := SinhPair.E p l n
  let δ := 3*(2-index p)
  have hδ : 0 < δ := by unfold δ; positivity
  have ht : δ*(b.S-b.ρ)*w < E := lt_of_not_ge (fun hh => hf
    (bounds hw b.ρ_pos b.S_pos hδ (w_max hp dom.q hk z)
      (variance hp hq hk z.pos hln) hb hh))
  change -_ ≤ δ*_ at hwrate
  refine ⟨_,?_,(h₂.add (h₁.const_mul (b.S-b.ρ))).sub_const (b.ρ*b.S)⟩
  have hh := mul_lt_mul_of_pos_right ht (mul_pos hdx hrate)
  have hu := mul_le_mul_of_nonneg_left hwrate (mul_pos (mul_pos (sub_pos.mpr hS) hw) hdx).le
  unfold w E at hh
  linarith only [hh,hu]

end
end FourCycles.One
