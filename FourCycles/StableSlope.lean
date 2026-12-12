module

public import FourCycles.StableOccupation

@[expose] public section

/-! # Slopes of attracting opposite-root profiles (§§8–9)

The regular part is quadratic in the fractional abscissa. Dividing that
quadratic at the section gives a convenient second expression when the
section itself lies on its negative part.
-/

namespace FourCycles.One
open Set Filter Saddle
open scoped Topology
noncomputable section
namespace Stable
variable {p : Params} {x : ℝ}

def Q (p : Params) (X : ℝ) := p.β*(1-X)*(p.k-X)-p.k*p.θ
def N (p : Params) (x : ℝ) := p.α*(p.k*p.A+p.q*x)/(x-p.A)^2
def R (p : Params) (x : ℝ) := (Q p (frac x)-N p x)/(frac x-p.p)
def dr (p : Params) (x : ℝ) :=
  (p.β*(2*frac x-1-p.k)/(1+x)^2-deriv (N p) x-R p x/(1+x)^2)/(frac x-p.p)

structure Conditions (p : Params) : Prop where
  A : 0 < p.A
  q : 0 < p.q
  k : 0 < p.k
  alpha : 0 < p.α
  beta : 0 < p.β
  large : threshold p ≤ p.p → Q p p.p < 0 ∧ p.k < p.p

theorem Conditions.of_match {b : Positive.Profile} (h : Positive.Represents p b)
    (hd : b.d < 0) (s : Flights p) : Conditions p := by
  obtain ⟨hP,hJ,hS,ht⟩ := sink_occupation h hd s
  have hA := h.A ▸ b.A_pos
  have hq := h.q ▸ b.q_pos
  have hk : 0 < p.k := sub_pos.mpr (h.q ▸ b.q_lt)
  have hp := p.saddleRange_of_positive hA hq (h.q ▸ b.q_lt)
  have hb : 1 < b.cutoff := by
    unfold Positive.Profile.cutoff Positive.Profile.k
    rw [h.q]
    unfold Params.k at hk
    linarith only [div_pos hk hq]
  have hα := sink_residue h hd
  have hβ := beta_pos h ((by nlinarith : 1 < b.cutoff^2).trans (hP.trans (hJ.trans hS)))
  refine ⟨hA,hq,hk,hα,hβ,fun hv => ?_⟩
  obtain ⟨hi,hr⟩ := ht (.inr hv)
  have hw : p.k < p.p := by
    rw [index,div_lt_iff₀ hq] at hi
    rw [Params.p,lt_div_iff₀ (by linarith)]
    unfold Params.k at hi ⊢
    linarith only [hi]
  refine ⟨?_,hw⟩
  have ha : p.p < 1 := frac_lt hA
  have hl : 0 < level p := div_pos (mul_pos (sub_pos.mpr ha) (sub_pos.mpr hw)) hk
  have he := scaleRatio_eq h
  rw [←h.A] at he
  change scaleRatio p = b.u*(Pi b - 1) at he
  have hu : b.u / level p < scaleRatio p := by
    rw [he,div_eq_mul_inv]
    apply mul_lt_mul_of_pos_left _ b.u_pos
    rw [one_div] at hr
    linarith
  have hz := hu.trans (show scaleRatio p < p.β from sub_lt_self _ (div_pos hα hA))
  rw [h.u_eq,div_lt_iff₀ hl,level,←mul_div_assoc,lt_div_iff₀ hk] at hz
  unfold Q
  linarith only [hz]

theorem Conditions.range (h : Conditions p) : p.saddleRange :=
  p.saddleRange_of_positive h.A h.q (sub_pos.mp h.k)

private theorem frac_d (hx : 0 < x) : HasDerivAt frac (1/(1+x)^2) x := by
  have hf := (hasDerivAt_id' x).div ((hasDerivAt_id' x).const_add 1) (by positivity)
  convert! hf using 1
  ring

theorem diff (h : Conditions p) (hx : 0 < x) : frac x-p.p = (x-p.A)/((1+x)*(1+p.A)) := by
  have := h.A
  unfold frac Params.p
  field_simp; ring

theorem diff_ne (h : Conditions p) (hx : 0 < x) (ha : x ≠ p.A) : frac x-p.p ≠ 0 := by
  rw [diff h hx]
  have := h.A
  exact div_ne_zero (sub_ne_zero.mpr ha) (by positivity)

theorem formula (h : Conditions p) (hx : 0 < x) (ha : x ≠ p.A) :
    slope p x = p.γ + frac x^2*R p x/(1+p.A) := by
  have hA := h.A
  have hS := S_pos p hx
  unfold Saddle.slope regularD Sd Jd poleD heightD R N Q
  rw [diff h hx]
  unfold frac
  field_simp
  unfold Params.k
  ring

theorem N_d (hx : x ≠ p.A) :
    HasDerivAt (N p) (-p.α*(2*p.k*p.A+p.q*(x+p.A))/(x-p.A)^3) x := by
  have he := hasDerivAt_id' x
  have hf := (((he.const_mul p.q).const_add (p.k*p.A)).const_mul p.α).div
    ((he.sub_const p.A).pow 2) (pow_ne_zero _ (sub_ne_zero.mpr hx))
  convert! hf using 1
  norm_num; field_simp; ring

theorem N_pos (h : Conditions p) (hx : 0 < x) (ha : x ≠ p.A) : 0 < N p x :=
  div_pos (mul_pos h.alpha (add_pos (mul_pos h.k h.A) (mul_pos h.q hx)))
    (sq_pos_of_ne_zero (sub_ne_zero.mpr ha))

theorem N_rate (h : Conditions p) (hx : 0 < x) (ha : x ≠ p.A) :
    deriv (N p) x*(frac x-p.p) < 0 := by
  rw [(N_d ha).deriv,diff h hx]
  have hA := h.A
  have hk := h.k
  have hq := h.q
  have hα := h.alpha
  have he := sq_pos_of_ne_zero (sub_ne_zero.mpr ha)
  rw [show -p.α*(2*p.k*p.A+p.q*(x+p.A))/(x-p.A)^3*((x-p.A)/((1+x)*(1+p.A))) =
    -(p.α*(2*p.k*p.A+p.q*(x+p.A))/((x-p.A)^2*((1+x)*(1+p.A)))) by field_simp]
  exact neg_neg_of_pos (by positivity)

theorem R_d (h : Conditions p) (hx : 0 < x) (ha : x ≠ p.A) : HasDerivAt (R p) (dr p x) x := by
  have he := frac_d hx
  have ht := (((he.const_sub 1).const_mul p.β).mul (he.const_sub p.k)).sub_const (p.k*p.θ)
  have hz := diff_ne h hx ha
  have hf := (ht.sub (N_d ha).differentiableAt.hasDerivAt).div (he.sub_const p.p) hz
  convert! hf using 1
  simp only [dr,R,Q,Pi.mul_apply,Pi.sub_apply]
  field_simp; ring

theorem slope_d (h : Conditions p) (hx : 0 < x) (ha : x ≠ p.A) :
    HasDerivAt (slope p) ((2*frac x/(1+x)^2*R p x+frac x^2*dr p x)/(1+p.A)) x := by
  have he : slope p =ᶠ[𝓝 x] fun y => p.γ+frac y^2*R p y/(1+p.A) := by
    filter_upwards [eventually_gt_nhds hx,eventually_ne_nhds ha] with y hy hne
    exact formula h hy hne
  have hf := ((((frac_d hx).pow 2).mul (R_d h hx ha)).div_const (1+p.A)).const_add p.γ
  convert! hf.congr_of_eventuallyEq he using 1
  norm_num; ring

theorem R_divided (h : Conditions p) (hx : 0 < x) (ha : x ≠ p.A) :
    R p x = p.β*(frac x+p.p-1-p.k)+(Q p p.p-N p x)/(frac x-p.p) := by
  have := diff_ne h hx ha
  unfold R Q
  field_simp; ring

theorem dr_divided (h : Conditions p) (hx : 0 < x) (ha : x ≠ p.A) :
    dr p x = p.β/(1+x)^2+
      ((N p x-Q p p.p)/(1+x)^2-deriv (N p) x*(frac x-p.p))/(frac x-p.p)^2 := by
  have := diff_ne h hx ha
  rw [dr,R_divided h hx ha]
  field_simp; ring

theorem dr_pos (h : Conditions p) (hx : 0 < x) (ha : x < p.A) (hr : 0 ≤ R p x) :
    0 < dr p x := by
  have hh := N_rate h hx ha.ne
  have hm : frac x-p.p < 0 := sub_neg.mpr (frac_mono hx ha)
  have hn := pos_of_mul_neg_left hh hm.le
  have hb := h.beta
  by_cases ht : threshold p ≤ p.p
  · rw [dr_divided h hx ha.ne]
    have hi := sub_pos.mpr ((h.large ht).1.trans (N_pos h hx ha.ne))
    have hw := sub_pos.mpr (hh.trans (div_pos hi (by positivity : 0 < (1+x)^2)))
    have he := sq_pos_of_ne_zero hm.ne
    positivity
  unfold threshold at ht
  have hg := h.k
  have hi : 2*frac x-1-p.k < 0 := by linarith
  have hp := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hb hi) (by positivity : 0 < (1+x)^2)
  exact div_pos_of_neg_of_neg (by linarith [div_nonneg hr (sq_nonneg (1+x))]) hm

theorem left_rise (h : Conditions p) (hx : x ∈ Ioo 0 p.A) (hs : p.γ ≤ slope p x) :
    0 < deriv (slope p) x := by
  have he := h.A
  have hf := frac_pos hx.1
  rw [formula h hx.1 hx.2.ne,le_add_iff_nonneg_right,le_div_iff₀ (by positivity),zero_mul,
    mul_nonneg_iff_of_pos_left (sq_pos_of_pos hf)] at hs
  have := dr_pos h hx.1 hx.2 hs
  rw [(slope_d h hx.1 hx.2.ne).deriv]
  positivity

theorem upward (h : Conditions p) {x y v : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y < p.A)
    (hv : p.γ ≤ v) (hs : v ≤ slope p x) : v < slope p y := by
  apply sub_pos.mp
  exact Excursion.upcross (f := fun z => slope p z-v) hxy
    (fun z hz => ((slope_d h (hx.trans_le hz.1) (hz.2.trans_lt hy).ne).sub_const v).differentiableAt)
    (fun z hz he => by
      rw [deriv_sub_const]
      exact left_rise h ⟨hx.trans_le hz.1,hz.2.trans_lt hy⟩ (hv.trans_eq (sub_eq_zero.mp he).symm))
    (sub_nonneg.mpr hs)

/-- On either wing above abscissa two the slope increases strictly
with the abscissa when the section radius is at least two. -/
theorem large_rise (h : Conditions p) (ht : threshold p ≤ p.p)
    (hx : 2 ≤ x) (ha : x ≠ p.A) (hlarge : 2 ≤ p.A) : 0 < deriv (slope p) x := by
  have hA := h.A
  have hx' : 0 < x := by linarith
  have hX : 2/3 ≤ frac x := (le_div_iff₀ (by linarith)).mpr (by linarith)
  have hp : 2/3 ≤ p.p := (le_div_iff₀ (by linarith)).mpr (by linarith)
  have hu := frac_pos hx'
  have hg := diff_ne h hx' ha
  have hb := h.beta
  have he := h.large ht
  have hz : 0 < 3*frac x + 2*(p.p-1-p.k) := by linarith only [hX,he.2]
  have hv := sub_pos.mpr (he.1.trans (N_pos h hx' ha))
  have hw : 0 < 2*p.p - frac x := by linarith [frac_lt hx']
  have hl := neg_pos.mpr (N_rate h hx' ha)
  rw [(slope_d h hx' ha).deriv,dr_divided h hx' ha,R_divided h hx' ha]
  have hs : 0 < (p.β*frac x*(3*frac x+2*(p.p-1-p.k))/(1+x)^2+
      ((N p x-Q p p.p)*frac x*(2*p.p-frac x)/(1+x)^2+
        frac x^2*(-(deriv (N p) x*(frac x-p.p))))/(frac x-p.p)^2)/(1+p.A) := by
    have he := sq_pos_of_ne_zero hg
    positivity
  convert! hs using 1
  field_simp; ring

end Stable

end
end FourCycles.One
