module

public import FourCycles.RightCurvature

@[expose] public section

/-! # Position of the two regular roots in the source chart (§7.2) -/

namespace FourCycles.Source.Right
open Set Filter Saddle
open scoped Topology
noncomputable section
variable {p : Params} {b : Positive.Profile}

def lambda (p : Params) (b : Positive.Profile) := 1+p.β/b.u
def excess (p : Params) (b : Positive.Profile) := -p.α/(b.u*One.index p)

structure Realizes (p : Params) (b : Positive.Profile) (a : Shape) : Prop where
  m : a.m=One.index p
  A : a.A=p.A
  product : a.B*a.C=lambda p b

theorem excess_pos (d : One.SourceBounds p b) (h : Positive.Represents p b) (hd : 0 < b.d) :
    0 < excess p b :=
  div_pos (neg_pos.mpr (One.shift_residue h hd)) (mul_pos b.u_pos (d.toSourceDomain.basic h).1)

theorem lambda_bounds (hp : p.saddleRange) (d : One.SourceBounds p b)
    (h : Positive.Represents p b) (hd : 0 < b.d) :
    (1+2*One.index p)^2 < lambda p b ∧
      (One.index p < p.A → lambda p b*(p.A-One.index p) < p.A*(One.index p*p.A+1+2*One.index p)) := by
  have hm := (d.toSourceDomain.basic h).1
  have ha := hp.1
  have hu := b.u_pos
  have hS := d.cutoff
  rw [One.cutoff_eq h] at hS
  have hS' : 1 < b.S := by nlinarith only [hS,hm]
  have hr : p.A < b.ρ := h.A ▸ sub_pos.mp hd
  constructor
  · refine hS.trans ?_
    unfold lambda
    have hv := One.beta_eq h
    have ht : b.u*(b.S-1)<p.β := by
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1+p.A by positivity)
      rw [hv]
      linarith only [mul_pos (mul_pos hu (sub_pos.mpr hS')) (sub_pos.mpr hr)]
    have ht' : b.S-1 < p.β/b.u := (lt_div_iff₀ hu).mpr (by linarith only [ht])
    linarith only [ht']
  intro ha'
  have hq := h.q ▸ b.q_pos
  have hk : 0 < p.k := sub_pos.mpr (h.q ▸ b.q_lt)
  have hπ : lambda p b < b.ρ*b.S/p.A := by
    have hv := One.scaleRatio_eq h
    unfold One.scaleRatio at hv
    have hz := div_neg_of_neg_of_pos (One.shift_residue h hd) ha
    unfold lambda
    have he : p.β/b.u < b.ρ*b.S/p.A-1 := (div_lt_iff₀ hu).mpr (by linarith only [hv,hz])
    linarith only [he]
  have hv := hπ.trans (d.product ha')
  rw [One.level_eq hp hq hk,one_div_div] at hv
  have ht := mul_lt_mul_of_pos_right hv (sub_pos.mpr ha')
  rw [add_mul,div_mul_cancel₀ _ (sub_pos.mpr ha').ne'] at ht
  linarith only [ht]

theorem regular_roots {m A L : ℝ} (hm : 0 < m) (hm' : m < 2)
    (ha : 0 < A) (ha' : A < threshold m)
    (hv : (1+2*m)^2 < L) (hu : m < A → L*(A-m) < A*(m*A+1+2*m)) :
    ∃ B C, Range m A B C ∧ B*C=L := by
  let P := fun x => m*x^2+(1+2*m-L)*x+m*L
  have he : max A m < 1+2*m := by
    apply max_lt
    · refine ha'.trans ?_
      unfold threshold
      rw [div_lt_iff₀ (by positivity)]
      nlinarith only [hm]
    linarith only [hm]
  have hlo : 0 < P (max A m) := by
    rcases le_or_gt A m with z|z
    · rw [max_eq_right z,show P m=m*(1+m)^2 by unfold P; ring]
      positivity
    rw [max_eq_left z.le]
    unfold P
    linarith only [hu z]
  have hhi : P (1+2*m)<0 := by
    rw [show P (1+2*m)=(1+m)*((1+2*m)^2-L) by unfold P; ring]
    exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hv)
  obtain ⟨B,hB,hB'⟩ := intermediate_value_Icc' he.le (show ContinuousOn P _ by unfold P; fun_prop)
    ⟨hhi.le,hlo.le⟩
  have ht := lt_of_le_of_ne hB.1 (by rintro rfl; exact hlo.ne' hB')
  have hw := lt_of_le_of_ne hB.2 (by rintro rfl; exact hhi.ne hB')
  have hb := (le_max_right A m).trans_lt ht
  have hb' := hm.trans hb
  let C := L/B
  have hp : B*C=L := mul_div_cancel₀ L hb'.ne'
  have hc : 1+2*m<C := by
    rw [show C=L/B from rfl,lt_div_iff₀ hb']
    linarith only [hv,mul_lt_mul_of_pos_left hw (show 0 < 1+2*m by positivity)]
  refine ⟨B,C,⟨hm,hm',ha,ha',(le_max_left A m).trans_lt ht,hb,hw,hc,?_⟩,hp⟩
  unfold C P at *
  field_simp
  linarith only [hB']

theorem exists_model (hp : p.saddleRange) (d : One.SourceBounds p b)
    (h : Positive.Represents p b) (hd : 0 < b.d) : ∃ a : Shape, Realizes p b a := by
  obtain ⟨hm,hm',_⟩ := d.toSourceDomain.basic h
  obtain ⟨hv,hu⟩ := lambda_bounds hp d h hd
  obtain ⟨B,C,hh,hp'⟩ := regular_roots hm hm' hp.1 d.radius hv hu
  exact ⟨⟨_,_,B,C,hh⟩,rfl,rfl,hp'⟩

namespace Realizes
variable {a : Shape} (z : Realizes p b a)
include z

theorem k_eq (h : Positive.Represents p b) : p.k=a.m/a.k := by
  rw [Shape.k,z.m]
  exact index_k (h.q ▸ b.q_pos) (sub_pos.mpr (h.q ▸ b.q_lt))

theorem factor (x : ℝ) : a.m*(x-a.B)*(x-a.C) = a.m*x^2+(1+2*a.m-lambda p b)*x+a.m*lambda p b := by
  rw [← z.product]
  linear_combination x*a.bounds.roots

theorem slope_eq (hp : p.saddleRange) (h : Positive.Represents p b) {x : ℝ} (hx : p.A < x) :
    Saddle.slope p x=p.γ+b.u*p.k*a.slope (excess p b) x := by
  have hm := a.bounds.lower
  have hu := b.u_pos
  have ht := hp.1.trans hx
  have hS := S_pos p ht
  have hl := sub_pos.mpr hx
  have hq := h.q ▸ b.q_pos
  have hk : p.k=p.q*a.m := by rw [z.m,One.index,mul_div_cancel₀ _ hq.ne']
  have hg := z.factor x
  unfold lambda at hg
  field_simp at hg
  have hM : (-p.θ*Sd p x+p.β*Jd p x)/heightD p x=b.u*p.k*a.M x := by
    rw [← h.u_eq]
    unfold Sd Jd heightD Shape.M Shape.l Shape.w
    rw [z.A,hk]
    field_simp
    linarith only [hg]
  have hN : p.α*poleD p x/heightD p x=b.u*p.k*excess p b*a.N x := by
    unfold poleD heightD excess Shape.N Shape.l Shape.w
    rw [← z.m,z.A,hk]
    field_simp; ring
  unfold Saddle.slope regularD Shape.slope
  rw [add_div,hM,hN]
  ring

theorem force_deriv (hp : p.saddleRange) (h : Positive.Represents p b) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (rightForce p) (p.γ+b.u*p.k*a.slope (excess p b) (right p t)) t := by
  have hq := h.q ▸ b.q_pos
  have hk : 0 < p.k := sub_pos.mpr (h.q ▸ b.q_lt)
  obtain ⟨hx,_,hd⟩ := all_right hp hq hk ht
  have he := (One.W_regular hp (by linarith) (hp.1.trans hx) hx.ne').comp t hd
  rwa [mul_inv_cancel_right₀ (heightD_right p (hp.1.trans hx) hx).ne',z.slope_eq hp h hx] at he

end Realizes

theorem shift_large (hp : p.saddleRange) (hc : 1+4*p.k*p.C < 0) (h : Positive.Represents p b) :
    1/4 < p.γ+b.u*p.k := by
  have he : p.γ+b.u*p.k= -p.k*p.C := by
    rw [h.u_eq,Params.γ,Params.t,Params.θ]
    field_simp [hp.2.1,hp.2.2.2]; ring
  linarith only [he,hc]

end
end FourCycles.Source.Right
