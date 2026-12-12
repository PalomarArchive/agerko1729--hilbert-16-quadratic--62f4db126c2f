module

public import FourCycles.NodeContact

@[expose] public section

/-! # Exterior reference slopes on the physical positive chart (§12.2) -/

noncomputable section
open Set
namespace FourCycles.DoubleParams.Node
variable (p : DoubleParams)

theorem low_slope (hp : p.regular) (hq : 1 < p.q)
    (hU : 0 < p.U) (hV : 0 < p.V) (hd : 0 ≤ delta p)
    (hj : j p < 2*(p.q-2)/5) {x : ℝ} (hx : x ∈ Ioo 0 1)
    (hxy : 2*p.q-1 < (2*p.q+1)*x) : p.slope x < 1/4 := by
  have hjp := j_pos p hp.1
  refine lt_trans ?_ (p.gamma_lt hp)
  have hA := p.A_low hp.1 hx.2
  have hx' := hx.1
  have hbr := add_pos_of_nonneg_of_pos hd (mul_pos hU (bracket_pos p hq hxy hx.2.ne))
  have hz := z_pos p ⟨hx',hx.2.trans hp.1⟩
  have hz' : z p x < Node.j p := z_mono p (zero_lt_one.trans hp.1) (hx.2.trans hp.1) hp.1 hx.2
  have hcu : cubic p (z p x) < 0 := mul_neg_of_pos_of_neg (sq_pos_of_pos hz) (by linarith)
  rw [slope_cubic p hp hA.ne']
  linarith only [mul_pos (div_pos (sq_pos_of_pos hx') hA) hbr,
    mul_neg_of_pos_of_neg (mul_pos hV hjp) hcu]

theorem high_slope (hp : p.regular) (hq : 1 < p.q)
    (hL : 0 < p.L) (hU : 0 < p.U) (hV : 0 < p.V)
    {x : ℝ} (hx : p.K < x) : p.slope x < 1/4 := by
  have hk : p.k < 0 := sub_neg.mpr hq
  let f := fun y => p.L/p.k-p.U/(y-1)-p.V/(y-p.K)
  have hbr (y : ℝ) (hy : p.K < y) : f y < 0 := by
    unfold f
    linarith only [div_neg_of_pos_of_neg hL hk,div_pos hU (sub_pos.mpr (hp.1.trans hy)),
      div_pos hV (sub_pos.mpr hy)]
  have hb (y : ℝ) (hy : 0 < y) (hA : p.A y ≠ 0) (hbr : f y < 0) : 0 < p.B y := by
    rw [p.B_bracket hp hA]
    exact add_pos_of_pos_of_nonneg (mul_pos_of_neg_of_neg hk hbr) (by positivity)
  have hA := p.A_high hp.1 hx
  have hxp := zero_lt_one.trans (hp.1.trans hx)
  exact (p.slope_lt hxp (mul_pos hA (hb x hxp hA.ne' (hbr x hx)))).trans (p.gamma_lt hp)

end FourCycles.DoubleParams.Node

namespace FourCycles.Oblique.Lower

theorem neutral_slope (u : Lower) (hb : 0 < u.b)
    {m : Plane} {Γ : Orbit} {P : ℝ → ℝ} {r : ℝ} (hm : u.p.field.attractingFocus m)
    (hy : 0 < m.2) (hs : Surrounds Γ m) (h : ReturnAt u.p.field Γ P r) (hn : deriv P r = 1)
    {x : ℝ} (hx : x ∈ (fun z => ((u.change hb).map z).2) '' Γ)
    (hout : x < 1 ∨ (u.params hb).K < x) : (u.params hb).slope x < 1/4 := by
  let p := u.params hb
  have hp := u.regular hb
  obtain ⟨hL,hU,hV,_⟩ := u.residues hb
  have hq : 1 < p.q := by rw [u.q_eq hb]; linarith [u.a_gt]
  rcases hout with hlow | hhigh
  · obtain ⟨g,hg,he,hi⟩ :=
      (u.change hb).neutral_graph_confined hp (u.change_trace hb) h hn hs hm.1.1
        (fun z hz => u.scaled_pos hb h.periodic hm.1 hy hs (.inl hz))
    have hj := (g.low_contact_of_nonneg hp hq (u.mark_location hb hm hy).1 hg
      hL hU hV (u.delta_pos hb).le he.ge).1
    rw [hi] at hx
    have hl := hg.2 (show 1/2 < p.q by linarith)
    exact DoubleParams.Node.low_slope p hp hq hU hV (u.delta_pos hb).le hj
      ⟨g.lp.trans_le hx.1,hlow⟩
      (hl.trans_le (mul_le_mul_of_nonneg_left hx.1 (show 0 ≤ 2*p.q+1 by linarith)))
  exact DoubleParams.Node.high_slope p hp hq hL hU hV hhigh

end FourCycles.Oblique.Lower
