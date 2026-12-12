module

public import FourCycles.DefiniteSource

@[expose] public section

/-!
# Middle-chart reduction at a larger-saddle source

A sufficiently large negative corrected root puts a point of
positive damping on the negative half of the new divergence line.
At the mark the damping is also positive. Strict concavity then
forces opposite damping roots in the middle chart.
-/

open Set
namespace FourCycles.Definite
noncomputable section
open Oblique
variable {p : Params}

/-- The middle-chart sink case of §8.3. -/
def MiddleSink : Prop :=
  ∀ v : Params, v.saddleRange → 1 < v.q → v.C < 0 → 0 < v.α → ¬v.field.upperFour

/-- The attracting branch with corrected roots of opposite signs. -/
def LargerSink : Prop :=
  ∀ (v : Params) (b : Positive.Profile), Positive.Represents v b →
    0 < 1+4*v.k*v.C → b.d < 0 → ¬v.field.upperFour

theorem node_direction {b : Positive.Profile} (hr : Positive.Represents p b)
    (hd : 0 < 1+4*p.k*p.C) :
    ∃ v : Direction p, 1 < v.v.q ∧ v.v.B < 0 := by
  have hA := hr.A ▸ b.A_pos
  have hq := hr.q ▸ b.q_pos
  have hu := hr.q ▸ b.q_lt
  have hk : 0 < p.k := sub_pos.mpr hu
  have hn : 1+2*p.q ≠ 0 := by linarith
  have ht : p.θ < 0 := by linarith only [hr.u_eq,b.u_pos]
  have hC : p.C < 0 := by
    rw [Saddle.theta_eq] at ht
    have hγ : 0 < p.γ := by unfold Params.γ Params.t; positivity
    linarith only [ht,div_pos hγ hk]
  let r := plus p
  have hh : 0 < disc p := hd
  have hv := Real.sqrt_pos.mpr hh
  have hs := Real.sq_sqrt hh.le
  change Real.sqrt (disc p)^2 = 1+4*p.k*p.C at hs
  have hs' : Real.sqrt (disc p) < 1 := by nlinarith only [hs,mul_neg_of_pos_of_neg hk hC]
  have h₁ : 0 < r := by unfold r plus; positivity
  have h₂ : 2*p.k*r = 1+Real.sqrt (disc p) := mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hk.ne')
  have hc : 0 < c p r := by unfold c; unfold Params.k at h₂; linarith only [h₂,hs',mul_pos hq h₁]
  have hR : p.k*r^2-r = p.C := by unfold r plus; field_simp; linarith only [hs]
  have hQ : 1 < Q p r := by
    apply (one_lt_div hc).mpr
    unfold c
    unfold Params.k at h₂
    linarith only [h₂,hv]
  have hσ : σ p r = 1 := ite_eq_right hc.not_gt
  have he : p.k*p.θ = (Q p r-p.q)*p.t^2*mixed p r*c p r^2 := by
    rw [mixed,hσ,one_mul]
    unfold Params.θ Q Params.t
    rw [← hR]
    field_simp [hn,mul_comm p.q 2]
    unfold c Params.k
    ring
  have hm : mixed p r < 0 := by
    by_contra! h
    have hv := mul_neg_of_pos_of_neg hk ht
    rw [he] at hv
    have hg := sub_pos.mpr (hu.trans hQ)
    exact hv.not_ge (by positivity)
  exact ⟨⟨r,hA,hq,hk,hR,hc,zero_lt_one.trans hQ,hm.ne⟩,hQ,hm⟩

namespace Direction
variable (d : Direction p)

theorem shift_all (y : ℝ) :
    d.Y y = d.H*(y+p.t*(d.v.q-p.q)*(p.A-1)+p.t*d.v.B*((p.α+p.β)/d.N)) := by
  let t := -d.v.d/d.v.B
  have hb : d.v.B ≠ 0 := d.tilt
  have hs : d.v.d = -d.v.B*(0+t) := by unfold t; field_simp; ring
  rw [d.shift hs]
  have ha := d.along 1
  have he := d.along 0
  have hu := d.Y_diff 1 0
  have h₀ : d.Y 1 = d.H + d.Y 0 := by linarith only [hu]
  rw [poly,divpoly,hs,h₀] at ha
  rw [poly,divpoly,hs] at he
  have hv : d.H*(d.X 0 + d.X t) = t-2*d.Y 0 := by
    have h := d.Hpos
    unfold X
    field_simp
    ring
  have hg : d.X 0+d.X t-(p.A-1) = (p.α+p.β)/d.N := by
    apply (eq_div_iff d.Nnz).mpr
    apply mul_left_cancel₀ d.Ppos.ne'
    linear_combination he - ha + d.v.B*d.H*hv + (1-d.X 0-d.X t)*d.eqN
  rw [hg]

def weight := (d.v.q-p.q)/(p.k*d.P)

theorem weight_eq : d.weight*d.N = p.θ := by
  apply mul_left_cancel₀ d.k.ne'
  rw [d.coeff,weight,N]
  have hk := d.k
  have hP := d.Ppos
  field_simp

theorem weight_pos (hq : 1 < d.v.q) : 0 < d.weight :=
  div_pos (sub_pos.mpr ((sub_pos.mp d.k).trans hq)) (mul_pos d.k d.Ppos)

theorem weight_lt : d.weight < 1 := by
  apply (div_lt_one (mul_pos d.k d.Ppos)).mpr
  change d.v.q-p.q < (1-p.q)*(1+2*d.v.q)
  linarith only [d.wpos]

theorem shift_factor : d.weight*(1+p.t*d.v.B) = p.t*(d.v.q-p.q)*p.q/p.k := by
  have he : 1+p.t*d.v.B = p.t*p.q*d.P := by
    rw [d.B_eq]
    change _ = p.t*p.q*(1+2*d.v.q)
    linear_combination -p.t_mul d.den.ne'
  rw [he,weight]
  have hP := d.Ppos
  have hk := d.k
  field_simp

theorem negative_probe {b : Positive.Profile} (hr : Positive.Represents p b)
    (hq : 1 < d.v.q) (hB : d.v.B < 0) (hd : 0 < b.d) (hc : ¬b.criterion) :
    ∃ x < 0, 0 < d.poly x := by
  have hu : p.θ < 0 := by linarith only [hr.u_eq,b.u_pos]
  have hs : max b.d (p.k*(p.A-1)/p.q) < b.s := by
    have he := lt_of_not_ge hc
    change max b.d ((1-b.q)*(b.A-1)/b.q) < b.s at he
    rwa [hr.A,hr.q] at he
  have hj := (lt_of_lt_of_le hd (le_max_left _ _)).trans hs
  have hl : p.A-1 < p.q/p.k*b.s := by
    have he := (div_lt_iff₀ d.q).mp ((le_max_right _ _).trans_lt hs)
    rw [div_mul_eq_mul_div,lt_div_iff₀ d.k]
    linarith only [he]
  have hrep (x : ℝ) : p.β*(x-p.A)+p.α*(x+1) =
      p.θ*(b.d*(x+1)-b.s*(x-p.A)+b.d*b.s) := by
    have he := hr.correction_eq x
    rw [hr.u_eq] at he
    unfold Positive.correction at he
    unfold Positive.Profile.d Positive.Profile.s
    rw [hr.A]
    linarith only [he]
  have hsum : (p.α+p.β)/d.N = d.weight*(b.d-b.s) := by
    rw [div_eq_iff d.Nnz,mul_right_comm,d.weight_eq]
    linarith only [hrep 0,hrep 1]
  let y := -1-d.weight*b.s
  have hp : 0 < p.t*(d.v.q-p.q) := mul_pos d.tpos (sub_pos.mpr ((sub_pos.mp d.k).trans hq))
  have hy : d.Y y < 0 := by
    rw [d.shift_all,hsum]
    apply mul_neg_of_pos_of_neg d.Hpos
    have hh := mul_lt_mul_of_pos_left hl hp
    have hm := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg d.tpos hB) (mul_pos (d.weight_pos hq) hd)
    have hg := congrArg (fun a => a*b.s) d.shift_factor
    unfold y
    simp only [div_eq_mul_inv] at hh hg
    linarith only [hh,hm,hg]
  have he : d.divpoly y = p.θ*(d.weight-1)*b.d*b.s := by
    have hh := hrep y
    unfold divpoly
    unfold y at *
    linear_combination -hh + (1+d.weight*b.s+p.A)*b.s*d.weight_eq
  refine ⟨d.Y y,hy,?_⟩
  rw [d.along,he]
  exact mul_pos d.Ppos (mul_pos (mul_pos (mul_pos_of_neg_of_neg hu (sub_neg.mpr d.weight_lt)) hd) hj)

theorem opposite_of_probe (hB : d.v.B < 0) (h : p.field.upperFour) (hp : p.saddleRange)
    (ha : p.α < 0) (hx : ∃ x < 0, 0 < d.poly x) : Nonempty d.v.Roots := by
  obtain ⟨x,hx,hf⟩ := hx
  obtain ⟨a,hy,_,hn⟩ := h
  have hm := (disk_marks p.field).subset_good (Perko.Chart.strong_mark hn)
  let y := (d.change.map a).2
  have hpos : 0 < y := d.upper hm hy
  have ht := (source_iff hp hy hn).1.mpr ha
  have hu : 0 < d.poly y := by
    have he : d.poly y = dampingNumerator p d.r a := by
      rw [show y = (chart p d.r a).2 by unfold y change; rw [raw_apply]]
      exact (damping_eq _ _ d.root d.det.ne' a).symm
    rw [he,dampingNumerator,hm.1]
    have hv : (chart p d.r a).2 = y := by unfold y change; rw [raw_apply]
    rw [hv]
    simpa only [lin,Prod.snd_zero,Prod.fst_zero,mul_zero,sub_self,sub_zero] using mul_pos hpos ht
  have hg : d.v.g < 0 := by
    by_contra! hh
    have hz : 0 ≤ (y-x)*(d.P*d.v.g+d.v.B*x*y) :=
      mul_nonneg (sub_nonneg.mpr (hx.trans hpos).le)
        (add_nonneg (mul_nonneg d.Ppos.le hh) (mul_pos (mul_pos_of_neg_of_neg hB hx) hpos).le)
    have h₁ := mul_pos hpos hf
    have h₂ := mul_neg_of_neg_of_pos hx hu
    unfold poly at h₁ h₂
    linarith only [hz,h₁,h₂]
  have hd : d.regular := ⟨hg.ne,(add_pos_of_nonneg_of_pos (sq_nonneg _)
    (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hB) d.Ppos) hg)).ne'⟩
  rcases d.classify hd ⟨a,hy,ht.ne',hn⟩ with he | ⟨⟨w⟩⟩
  · exact he
  have hv := mul_pos (mul_pos (neg_pos.mpr hB) w.hr) (w.hr.trans w.hrs)
  rw [← w.prod] at hv
  exact ((mul_neg_of_pos_of_neg d.Ppos hg).not_gt hv).elim

end Direction

theorem larger_source (h : MiddleSink) {b : Positive.Profile} (hr : Positive.Represents p b)
    (hang : 0 < 1+4*p.k*p.C) (hb : 0 < b.d) (hc : ¬b.criterion) : ¬p.field.upperFour := by
  intro hf
  obtain ⟨d,hq,hB⟩ := node_direction hr hang
  have hp := p.saddleRange_of_positive d.A d.q (sub_pos.mp d.k)
  have ha : p.α < 0 := by
    apply neg_of_mul_neg_right _ (add_pos zero_lt_one d.A).le
    rw [hr.shift_eq]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos b.u_pos) hb) (add_pos d.A b.S_pos)
  obtain ⟨w⟩ := d.opposite_of_probe hB hf hp ha (d.negative_probe hr hq hB hb hc)
  have hC : w.params.C < 0 := by
    change d.v.C / d.v.B^2 < 0
    apply div_neg_of_neg_of_pos _ (sq_pos_of_neg hB)
    change p.q * (p.q*d.v.q-1) < 0
    apply mul_neg_of_pos_of_neg d.q
    linarith only [d.B_eq,hB,sub_pos.mp d.k]
  exact h w.params (d.opposite_reg w hq.ne') hq hC
    (((d.stability w hp hq.ne' hf).1 hB).2.mp ha) (w.upperFour (d.four hf))

/-- Necessity in the positive definite branch, reduced to three
specific attracting configurations. -/
theorem positive_signed (ha : LargerSink) (hm : MiddleSink) (hb : Below)
    (p : Params) (h : p.reduced) (ht : 0 < p.θ) (hq : 0 < p.q)
    (hC : p.C < 0) (hf : p.field.upperFour) : ∃ v : Params, v.admissible ∧ v.C < 0 ∧ v.four := by
  have hs : Small p := ⟨h.1,hq,sub_pos.mpr h.2.2.2.1,hC,ht⟩
  obtain ⟨z,g,hl,hn,hh⟩ := hs.regularize hf
  rcases lt_or_ge z.β 0 with hv | hv
  · obtain ⟨v,b,hr,hd,hf',h₀ | ⟨h₀,hc⟩⟩ := g.negative_residue hl hh hv
    · exact (ha v b hr hd h₀ hf').elim
    exact (larger_source hm hr hd h₀ hc hf').elim
  rcases Params.upper_cases g.range hh with ⟨_,hc⟩ | h₀
  · exact ⟨z,g.sink hc hv,g.C,hc⟩
  exact (g.source hb hn hh hv h₀).elim

theorem positive (ha : LargerSink) (hm : MiddleSink) (hb : Below)
    (p : Params) (h : p.reduced) (ht : 0 < p.θ) (hq : 0 < p.q)
    (hC : p.C < 0) (hf : p.field.upperFour) : ∃ v : Params, v.admissible ∧ v.four := by
  obtain ⟨v,hv,_,h₄⟩ := positive_signed ha hm hb p h ht hq hC hf
  exact ⟨v,hv,h₄⟩

end
end FourCycles.Definite
