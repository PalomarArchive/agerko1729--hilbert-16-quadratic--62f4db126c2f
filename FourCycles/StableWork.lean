module

public import FourCycles.StableResidual
public import FourCycles.StableExcess

@[expose] public section

/-! # The work obstruction at a maximum of the displaced difference -/

namespace FourCycles.One.Stable
open Set Saddle Response.Order
noncomputable section
variable {p : Params} {b : Positive.Profile} {ν x y t l n m r i j : ℝ}

def potential (p : Params) (b : Positive.Profile) (t : ℝ) :=
  One.work p b t+p.γ*F p t^2/2

namespace Mix
variable (w : Mix p) (h : Positive.Represents p b)
include w

theorem potential_c : ContinuousOn (potential p b) (Ioi 0) := by
  have hp := w.toConditions.range
  intro t ht
  have hf := F_deriv_regular p hp.2.1 hp.2.2.1 (by linarith [w.q]) ht
  exact ((work_deriv hp ht).continuousAt.add
    (((hf.continuousAt.pow 2).const_mul _).div_const _)).continuousWithinAt

include h
theorem potential_d (ht : 0 < t) (he : t ≠ p.A) :
    HasDerivAt (potential p b) (W p t*heightD p t) t := by
  have hp := w.toConditions.range
  have hf := F_deriv_regular p hp.2.1 hp.2.2.1 (by linarith [w.q]) ht
  apply ((work_force h hp ht he).add (((hf.pow 2).const_mul p.γ).div_const 2)).congr_deriv
  norm_num;ring

private theorem primitive {v : Wave r} {g : ℝ → ℝ} (he : v.W = W p ∘ g)
    (h₀ : g 0 = p.A) (hg : ContinuousOn g (Icc 0 (v.U 0)))
    (hi : ∀ t ∈ Ioc 0 (v.U 0), 0 < g t ∧ g t ≠ p.A ∧ HasDerivAt g (heightD p (g t))⁻¹ t) :
    v.Primitive (fun u => potential p b (g u)-potential p b p.A) := by
  refine ⟨by simp [h₀],(w.potential_c.comp hg ?_).sub continuousOn_const,?_⟩
  · intro t ht
    rcases ht.1.eq_or_lt with rfl | hh
    · rw [h₀];exact w.A
    exact (hi _ ⟨hh,ht.2⟩).1
  intro t ht
  obtain ⟨hx,hy,hg⟩ := hi t (Ioo_subset_Ioc_self ht)
  rw [he]
  convert! ((w.potential_d h hx hy).comp t hg).sub_const _ using 1
  simp only [Function.comp_apply,mul_assoc,mul_inv_cancel₀ (heightD_ne p hx hy),mul_one]

theorem primitives (a : Waves p l n r) (hr : Rows p l n m) :
    a.e.Primitive (fun u => potential p b (left p u)-potential p b p.A) ∧
    a.i.Primitive (fun u => potential p b (right p u)-potential p b p.A) := by
  have hp := w.toConditions.range
  constructor
  · apply w.primitive h a.we (left_zero p hp)
    · rw [a.he];exact left_cont p hp hr.low.1 hr.low.2
    intro t ht
    obtain ⟨hl,hq,_,hd⟩ := left_spec p hp hr.low.1 hr.low.2 (a.he ▸ ht)
    exact ⟨hr.low.1.trans_le hl,hq.ne,hd⟩
  apply w.primitive h a.wi (right_zero p hp)
  · rw [a.hi];exact right_cont p hp hr.high
  intro t ht
  obtain ⟨hl,_,_,hd⟩ := right_spec p hp hr.high (a.hi ▸ ht)
  exact ⟨w.A.trans hl,hl.ne',hd⟩

theorem work_pos (hd : b.d < 0) (s : Flights p) (hi : 1 < index p) (ht : 0 < t) :
    0 < One.work p b t := by
  have hq := w.q
  have hk := w.k
  have ha := w.A
  have hu := b.u_pos
  have hr := b.ρ_pos
  have hn := b.S_pos
  have hs := S_pos p ht
  have hg : 0 < 1-2*p.q := by
    rw [index,lt_div_iff₀ hq,Params.k] at hi
    linarith only [hi]
  have H := sink_occupation h hd s
  have hh := (H.2.2.2 (.inr w.high)).2
  have he : p.A < 1+1/level p := by
    have ht := sub_pos.mpr w.station
    rw [level_eq w.toConditions.range hq hk,one_div_div,←sub_lt_iff_lt_add',lt_div_iff₀ ht]
    nlinarith only [hi,ha,mul_pos (sub_pos.mpr hi) (sq_pos_of_pos ha),mul_pos ha w.idx]
  have hv : 0 < b.S-b.ρ := sub_pos.mpr
    ((((sub_neg.mp hd).trans_eq h.A).trans he).trans (hh.trans (H.2.1.trans H.2.2.1)))
  unfold One.work I₁ I₂ I₀
  rw [ite_eq_right hg.ne',neg_div,mul_neg,sub_neg_eq_add]
  positivity

end Mix

theorem crest_work (w : Mix p) (u : Positive.Represents p b) (hd : b.d < 0)
    (s : Flights p) (hm : 1 < index p) (a : Waves p l n r) (hr : Rows p l n m)
    (h : a.e.Crest a.i t ν i j) :
    ν^2*One.work p b (right p j)-One.work p b (left p i) <
      (ν*H p (right p j)-H p (left p i))*(-F p (left p i)-ν*F p (right p j))/2 := by
  let x := left p i
  let y := right p j
  have hw := w.toConditions.range
  have hp : Peak p ν x y := peak a hr w.toConditions h
  obtain ⟨hK,hL⟩ := w.primitives u a hr
  have he := h.witness hK hL
  rw [a.wi,a.we] at he
  change ν^2*(potential p b y-potential p b p.A)-(potential p b x-potential p b p.A) <
    (i-a.e.U t)*(ν*W p y-W p x) at he
  have hj : j ∈ Ioc 0 (a.i.U 0) := ⟨(a.i.Umem h.mem).1.trans h.right.1,h.right.2⟩
  have hY : height p y = j := (right_spec p hw hr.high (a.hi ▸ hj)).2.2.1
  rw [height_eq p (by linarith [w.q] : p.q ≠ -1)] at hY
  have hν := h.nu
  have hv := sub_nonneg.mpr hp.order
  have hh : i-a.e.U t ≤ ν*(-F p y) := by
    rw [h.aligned]
    exact mul_le_mul_of_nonneg_left (by linarith [w.initial,(a.i.Umem h.mem).1]) hν.le
  have hg : 0 < p.γ := by rw [←Positive.gamma_eq];exact (Positive.gamma_bounds w.q).1
  have hA := w.work_pos u hd s hm w.A
  have hx : 0 < potential p b p.A := by unfold potential;positivity
  have hz := mul_pos (show 0 < 1-ν^2 by nlinarith [h.toLast.nu_lt]) hx
  have hy := mul_nonneg (sub_nonneg.mpr (hp.excess_F w).le) hv
  have h₁ := he.trans_le (mul_le_mul_of_nonneg_right hh hv)
  unfold potential at hz h₁
  change ν^2*One.work p b y-One.work p b x < (ν*H p y-H p x)*(-F p x-ν*F p y)/2
  unfold H
  linarith only [hz,hy,h₁]

end
end FourCycles.One.Stable
