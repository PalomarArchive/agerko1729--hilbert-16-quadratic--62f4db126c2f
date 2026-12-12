module

public import FourCycles.StableNode

@[expose] public section

/-! # Opposite damping roots and the new damping ratio -/

open Set
noncomputable section
namespace FourCycles.One.Stable.Node
open Definite
variable {p : Params} {b : Positive.Profile}

def E (p : Params) := ((1+p.A)*p.α/p.A)/(-p.θ)
def L (p : Params) := (p.β+p.α)/(-p.θ)

private theorem positive (w : Mix p) : 0 < E p := by
  have := w.A
  have := w.alpha
  have := w.theta
  unfold E
  positivity

private theorem occupied (w : Mix p) (h : Positive.Represents p b)
    (hd : b.d < 0) (s : Saddle.Flights p) :
    index p*p.A+index p*(index p+2)+E p < L p := by
  have he : L p-E p = Pi b-1 := by
    have hu := scaleRatio_eq h
    rw [←h.A] at hu
    change scaleRatio p = b.u*(Pi b-1) at hu
    rw [h.u_eq] at hu
    have ha := w.A.ne'
    have ht := w.theta
    unfold E L
    rw [←sub_div,div_eq_iff (ht.ne'),mul_comm (Pi b-1),←hu]
    unfold scaleRatio
    field_simp
    ring
  have ht := ((sink_occupation h hd s).2.2.2 (.inr w.high)).2
  rw [level_eq w.toConditions.range w.q w.k,one_div_div] at ht
  have hi : index p*p.A+index p*(index p+2) < index p*(1+p.A)^2/(p.A-index p) :=
    (lt_div_iff₀ (sub_pos.mpr w.station)).mpr (by
      have hh := w.idx
      linarith only [mul_pos hh (sq_pos_of_pos (by linarith : 0 < index p+1))])
  linarith only [he,ht,hi]

private theorem transfer (w : Mix p) (d : Direction p) (hq : 1 < d.v.q) (x : ℝ) :
    d.poly (d.H*x) = d.P*d.N * poly (index p) (d.v.q-1) p.A (L p) (E p)
      (x-offset (index p) (d.v.q-1) p.A (L p)) := by
  let m := index p
  let h := d.v.q-1
  have hm : 0 < m := w.idx
  have hh : 0 < h := sub_pos.mpr hq
  have hu : d.v.q = 1+h := by unfold h;ring
  have hk : p.k = m/(m+1) := w.frac_index.2
  have hq' : p.q = 1/(m+1) := w.frac_index.1
  have hP : d.P = 3+2*h := by change 1+2*d.v.q=_;rw [hu];ring
  have hW : wt m h = d.weight := by
    unfold wt Direction.weight
    rw [hP,hu,hq',hk]
    field_simp
    ring
  have hT : scale m h = p.t*(d.v.q-p.q) := by
    unfold scale Params.t
    rw [hu,hq']
    field_simp
    ring
  have hV : scale m h*v m h = -p.t*d.v.B*d.weight := by
    rw [←hW,d.B_eq,hu]
    unfold Params.t scale v wt
    rw [hq']
    field_simp
    ring
  have hθ := (neg_pos.mp w.theta).ne
  have ha := w.A
  have hV₁ : d.weight * L p = -(p.α+p.β)/d.N := by
    rw [eq_div_iff d.Nnz,mul_right_comm,d.weight_eq]
    unfold L
    field_simp
    ring
  let y := x-offset m h p.A (L p)
  have hy : d.Y y = d.H*x := by
    rw [d.shift_all]
    congr 1
    unfold y offset
    rw [mul_add,←mul_assoc (scale m h),hV,hT,mul_assoc (-p.t*d.v.B),hV₁]
    ring
  change d.poly (d.H*x) = d.P*d.N*poly m h p.A (L p) (E p) y
  rw [←hy,d.along,mul_assoc]
  congr 1
  have h₁ : d.N*wt m h = p.θ := by rw [hW,mul_comm,d.weight_eq]
  have h₂ : p.θ*L p = -(p.α+p.β) := by unfold L;field_simp;ring
  have h₃ : p.θ*p.A*E p = -(1+p.A)*p.α := by unfold E;field_simp
  unfold Direction.divpoly poly
  linear_combination -((y-p.A)*L p+p.A*E p)*h₁-(y-p.A)*h₂-h₃

private theorem two_roots (d : Direction p) {R D : ℝ} (hr : 0 < R) (hs : 0 < D)
    (hr' : d.poly R = 0) (hs' : d.poly (-D) = 0) :
    ∃ z : d.v.Roots, z.params.A = R/D := by
  unfold Direction.poly at hr' hs'
  have hsum : d.v.d = d.v.B*(D-R) := by
    apply mul_right_cancel₀ (add_pos hr hs).ne'
    linarith only [hr',hs']
  have hprod : d.P*d.v.g = d.v.B*D*R := by rw [hsum] at hr';linarith only [hr']
  exact ⟨⟨R,D,hr,hs,d.tilt,hsum,hprod⟩,rfl⟩

theorem node (h : Positive.Represents p b) (hd : b.d < 0)
    (s : Saddle.Flights p) (hn : ¬tilt p) :
    ∃ d : Direction p, ∃ z : d.v.Roots, 1 < d.v.q ∧ d.v.B < 0 ∧
      1-(d.v.q-1) < (d.v.q-1)*z.params.A := by
  have hm : 2 < index p := lt_of_not_ge (fun e => hn (fun h => (h.not_ge e).elim))
  have hq : 0 < p.q := h.q ▸ b.q_pos
  have hQ : p.q ≤ 1/3 := by
    have he := (lt_div_iff₀ hq).mp hm
    unfold Params.k at he
    linarith only [he]
  have H := p.saddleRange_of_positive (h.A ▸ b.A_pos) hq (h.q ▸ b.q_lt)
  have hi := ((sink_occupation h hd s).2.2.2 (.inl hQ)).1
  have w := Mix.of_match h hd s (le_trans (by unfold threshold Params.k;linarith)
    ((station_index H hq).mpr hi.le))
  obtain ⟨d,hq',hv⟩ := node_direction h ((sq_nonneg _).trans_lt (separation w hn).2)
  obtain ⟨R,D,hr,hs,hratio,hr',hs'⟩ := (high_node w hn d hq' hv).roots hi (positive w) (occupied w h hd s)
  obtain ⟨z,hz⟩ := two_roots d (mul_pos d.Hpos hr) (mul_pos d.Hpos hs)
    (by rw [transfer w d hq',hr',mul_zero]) (by rw [←mul_neg,transfer w d hq',hs',mul_zero])
  refine ⟨d,z,hq',hv,?_⟩
  rwa [hz,mul_div_mul_left _ _ d.Hpos.ne']

end FourCycles.One.Stable.Node
end
