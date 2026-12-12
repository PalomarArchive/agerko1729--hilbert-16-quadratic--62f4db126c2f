module

public import FourCycles.SinkExclusion

@[expose] public section

/-!
# Visited equal-height contacts in the positive oblique chart (§12.2)

Below the index threshold the cubic is negative up to the first
damping root. The slope test there forces two visited equal-height
points with identical force and reversed slope order.
-/

noncomputable section
open Set
namespace FourCycles.DoubleParams

structure LowerContact (p : DoubleParams) where
  l : ℝ
  n : ℝ
  pos : 0 < l
  low : l < 1
  inner : 1 < n
  top : n < p.K
  height : p.F l = p.F n
  force : p.D l = p.D n
  slope : p.slope n ≤ p.slope l

open Node
theorem Graph.low_contact_of_nonneg {p : DoubleParams} {m : ℝ} (g : p.Graph m) (hp : p.regular)
    (hq : 1 < p.q) (hm : 1 < m) (hg : g.confined)
    (hL : 0 < p.L) (hU : 0 < p.U) (hV : 0 < p.V) (hd : 0 ≤ delta p)
    (he : 0 ≤ g.exponent) :
    Node.j p < 2*(p.q-2)/5 ∧ ∃ w : p.LowerContact, g.l < w.l ∧ w.n < g.h := by
  have hh (c : ℝ) (h : g.High c) := high_attracts p hp hq hL hU hV h
  have hj : Node.j p < 2*(p.q-2)/5 := by
    by_contra! hn
    exact he.not_gt (g.exponent_neg hp.1 (fun c h => low_attracts p hp hq hU hV hd hn hg hm h) hh)
  have hjp := j_pos p hp.1
  have hb (x : ℝ) (hx : x ∈ Ioo g.l 1) : p.slope x < 1/4 := by
    refine lt_trans ?_ (p.gamma_lt hp)
    have hA := p.A_low hp.1 hx.2
    have hx' := g.lp.trans hx.1
    have hc := hg.2 (show 1/2 < p.q by linarith)
    have hxy := hc.trans (mul_lt_mul_of_pos_left hx.1 (show 0 < 2*p.q+1 by linarith))
    have hbr := add_pos_of_nonneg_of_pos hd (mul_pos hU (bracket_pos p hq hxy hx.2.ne))
    have hz := z_pos p ⟨hx',hx.2.trans hp.1⟩
    have hz' : z p x < Node.j p := z_mono p (zero_lt_one.trans hp.1) (hx.2.trans hp.1) hp.1 hx.2
    have hcu : cubic p (z p x) < 0 := mul_neg_of_pos_of_neg (sq_pos_of_pos hz) (by linarith)
    rw [slope_cubic p hp hA.ne']
    linarith only [mul_pos (div_pos (sq_pos_of_pos hx') hA) hbr,
      mul_neg_of_pos_of_neg (mul_pos hV hjp) hcu]
  refine ⟨hj,?_⟩
  by_contra! hn
  apply he.not_gt
  refine g.exponent_neg hp.1 ?_ hh
  intro c h
  refine h.attracts_of_contacts hp hb ?_
  intro x hx y hy hf hforce
  by_contra! hs
  let w : p.LowerContact :=
    ⟨x,y,g.lp.trans hx.1,hx.2,hy.1,hy.2.trans_le h.cap,hf,hforce,hs⟩
  exact (hy.2.trans_le h.top).not_ge (hn w hx.1)

end FourCycles.DoubleParams

namespace FourCycles.Oblique.Lower

theorem neutral_contact (u : Lower) (hb : 0 < u.b)
    {m : Plane} {Γ : Orbit} {P : ℝ → ℝ} {r : ℝ} (hm : u.p.field.attractingFocus m)
    (hy : 0 < m.2) (hs : Surrounds Γ m) (h : ReturnAt u.p.field Γ P r) (hn : deriv P r = 1) :
    u.b < 2*(u.a-2)/5 ∧ ∃ w : (u.params hb).LowerContact,
      w.l ∈ (fun z => ((u.change hb).map z).2) '' Γ ∧
      w.n ∈ (fun z => ((u.change hb).map z).2) '' Γ := by
  obtain ⟨g,hg,he,hi⟩ :=
    (u.change hb).neutral_graph_confined (u.regular hb) (u.change_trace hb) h hn hs hm.1.1
      (fun z hz => u.scaled_pos hb h.periodic hm.1 hy hs (.inl hz))
  obtain ⟨hL,hU,hV,_⟩ := u.residues hb
  have hq : 1 < (u.params hb).q := by rw [u.q_eq hb]; linarith [u.a_gt]
  obtain ⟨hj,w,hl,hv⟩ := g.low_contact_of_nonneg (u.regular hb) hq
    (u.mark_location hb hm hy).1 hg hL hU hV (u.delta_pos hb).le he.ge
  rw [u.q_eq hb,u.j_eq hb] at hj
  have hln := w.low.trans w.inner
  rw [hi]
  exact ⟨hj,w,⟨hl.le,(hln.trans hv).le⟩,⟨(hl.trans hln).le,hv.le⟩⟩

end FourCycles.Oblique.Lower
