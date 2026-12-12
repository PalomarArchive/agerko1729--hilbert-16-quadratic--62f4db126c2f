module

public import FourCycles.SourceLine
public import FourCycles.LowerRadial

@[expose] public section

/-! # The low-index source exclusion up to the critical ratio (§§10.4 and 11.4) -/

noncomputable section
open Set
namespace FourCycles.Params
variable {p : Params}

theorem low_negative (hp : p.saddleRange) (hl : -(1/2) < p.q) (hq : p.q < 0) (ht : 0 < p.θ) :
    Saddle.LowIndex p := by
  have hg : p.γ < 0 := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hq (by linarith))
    (sq_pos_of_ne_zero (inv_ne_zero hp.2.2.2))
  refine ⟨hp,hl,by linarith,?_,ht⟩
  rw [Saddle.theta_eq] at ht
  linarith only [ht,div_neg_of_neg_of_pos hg (show 0 < p.k by unfold k;linarith)]

theorem low_positive (hp : p.indefinite) (hq : p.q < 1/3) : Saddle.LowIndex p :=
  ⟨p.saddleRange_of_cases (.inl hp),by linarith [hp.2.2.1],hq,hp.2.1,Saddle.theta_pos p hp⟩

theorem source_height (hp : p.saddleRange) (ha : p.α < 0) {m : Plane} (hm : 0 < m.2)
    (h : m ∈ p.field.marks) : p.A < m.2 := by
  have he := ((disk_marks p.field).subset_good h).1
  have ht : 0 < p.field.trace m := by
    rcases sign_of_upper_mark hp hm h with h' | h' | h'
    · exact (ha.not_ge h'.2.le).elim
    · exact (ha.ne h'.2).elim
    exact h'.1
  rw [mark_trace hp hm he] at ht
  exact sub_pos.mp (pos_of_mul_pos_left ((div_pos_iff_of_pos_right hm).mp ht)
    (show 0 ≤ 1+m.2 by linarith))

theorem negative_source_bounded_two (hp : p.saddleRange) (hl : -(1/2) < p.q) (hq : p.q < 0)
    (ht : 0 < p.θ) (hlim : p.p ≤ p.pStar) {m : Plane} (hm : p.field.eval m = 0) (hy : p.A < m.2) :
    (p.field.nest m).encard ≤ 2 :=
  (low_negative hp hl hq ht).radial_count hlim hm hy
    (fun _ he _ hi hs ha => hi.negative_bounded ha (he.symm ▸ hq) hs)

theorem negative_source_bounded (hp : p.saddleRange) (hl : -(1/2) < p.q) (hq : p.q < 0)
    (ht : 0 < p.θ) (ha : p.α < 0) (hlim : p.p ≤ p.pStar) : ¬p.field.upperFour := by
  rintro ⟨m,hy,_,hn⟩
  have h := Perko.Chart.strong_mark hn
  have hm := ((disk_marks p.field).subset_good h).1
  have hv := (hn.trans (p.field.hyperbolic_count m)).trans
    (negative_source_bounded_two hp hl hq ht hlim hm (source_height hp ha hy h))
  norm_num at hv

end FourCycles.Params
