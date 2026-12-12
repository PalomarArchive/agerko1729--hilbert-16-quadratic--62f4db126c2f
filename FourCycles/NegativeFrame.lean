module

public import FourCycles.NegativeBounds
public import FourCycles.ObliqueNormalized

@[expose] public section

/-! # The second saddle frame for a negative index (§10) -/

namespace FourCycles.Oblique
open Real Set
noncomputable section

structure NegativeFrame (p : Params) where
  r : ℝ
  root : p.k*r^2-r = p.C
  positive : 0 < r
  det : c p r < 0
  Qlow : Q p r < -(1/2)
  Bpos : 0 < mixed p r
  Cpos : 0 < (raw p r).C
  score : 0 < (raw p r).score

variable {p : Params}

theorem negative_frame (hq : -(1/2) < p.q) (hn : p.q < 0) (hθ : 0 < p.θ) :
    Nonempty (NegativeFrame p) := by
  have hk : 1 < p.k := by unfold Params.k; linarith
  have hk' : 0 < p.k := by linarith
  have hden : 0 < 1+2*p.q := by linarith
  have ht : 1 < p.t := (one_lt_inv₀ hden).mpr (by linarith)
  have he := p.t_mul hden.ne'
  have hd : disc p = p.t^2+4*p.k*p.θ := by
    have hu : p.θ = p.C+p.q*(1+p.q)*p.t^2/p.k := by
      simp only [Params.θ,Params.t,inv_pow,div_eq_mul_inv,mul_inv_rev]
      ring
    rw [hu,disc]
    field_simp
    linear_combination -(p.t*(1+2*p.q)+1)*he
  have hd' : p.t^2 < disc p := by rw [hd]; exact lt_add_of_pos_right _ (by positivity)
  have hsq := sq_sqrt ((sq_nonneg p.t).trans hd'.le)
  have hroot : p.t < sqrt (disc p) := by nlinarith [sqrt_nonneg (disc p)]
  let r := plus p
  have hi : 2*p.k*r = 1+sqrt (disc p) := by dsimp [r,plus]; field_simp
  have hkr : 1 < p.k*r := by linarith
  have hp : 0 < r := pos_of_mul_pos_right (by linarith : 0 < p.k*r) hk'.le
  have hr : p.k*r^2-r = p.C := by
    change sqrt (disc p)^2=1+4*p.k*p.C at hsq
    dsimp [r,plus]; field_simp; linarith only [hsq]
  have hc : c p r < 0 := by
    unfold c; unfold Params.k at hkr
    linarith [mul_neg_of_neg_of_pos hn hp]
  have hQ : Q p r*c p r = r := div_mul_cancel₀ _ hc.ne
  have hq' : Q p r < -(1/2) := by
    have hg : 0 < (1+2*Q p r)*c p r := by
      rw [add_mul,mul_assoc,hQ]
      unfold c; linarith [mul_pos hden hp]
    linarith [neg_of_mul_pos_left hg hc.le]
  have hs : σ p r = -1 := by simp [σ,hc]
  have hB : mixed p r = 1+p.q-2*p.q*Q p r := by rw [mixed,hs]; ring
  have hB' : 0 < mixed p r := by
    have hu : c p r*mixed p r = 1+p.q-p.k*(1+2*p.q)*r := by
      rw [hB]; unfold c Params.k at *
      linear_combination -2*p.q*hQ
    have ha := mul_lt_mul_of_pos_right (show 1+p.t < 2*p.k*r by linarith) hden
    exact pos_of_mul_neg_right (by rw [hu]; linarith only [he,ha]) hc.le
  have hC : 0 < (raw p r).C := by
    change 0 < p.q*(p.q*Q p r-1)
    apply mul_pos_of_neg_of_neg hn
    have hh : 0 < (p.q*Q p r-1)*c p r := by
      rw [sub_mul,mul_assoc,hQ]
      unfold c; unfold Params.k at hkr
      linarith only [hkr]
    exact neg_of_mul_pos_left hh hc.le
  have hgap : (raw p r).gap = p.k^2 := by
    change (mixed p r)^2+4*(1-Q p r)*(p.q*(p.q*Q p r-1)) = p.k^2
    rw [hB]; unfold Params.k; ring
  have hw : mixed p r < p.k*(-1-2*Q p r) := by
    apply sub_pos.mp
    have heq : (p.k*(-1-2*Q p r)-mixed p r)*c p r = -2 := by
      rw [hB]; unfold c Params.k at *
      linear_combination (4*p.q-2)*hQ
    exact pos_of_mul_neg_left (by rw [heq]; norm_num) hc.le
  refine ⟨⟨r,hr,hp,hc,hq',hB',hC,?_⟩⟩
  have ha := (raw p r).score_gap
  rw [hgap] at ha
  change 4*(raw p r).score = (1+2*Q p r)^2*p.k^2-(mixed p r)^2 at ha
  linarith only [ha,pow_lt_pow_left₀ hw hB'.le (by decide : 2 ≠ 0)]

end
end FourCycles.Oblique
