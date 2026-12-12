module

public import FourCycles.UpperPair
public import FourCycles.NeutralChart
public import FourCycles.RegularNests

@[expose] public section

/-!
# The upper damping section of a neutral physical orbit (Lemma 12.5)

The neutral orbit supplies both gap tests in the upper rows of §12.7.
Its physical return, transformed mark, visited positions, and all
signed coefficients are retained throughout the argument.
-/

noncomputable section
open Set
namespace FourCycles

theorem DoubleParams.trace_at_zero (p : DoubleParams) (hp : p.regular)
    (z : Plane) (hz : p.field.eval z = 0) :
    p.field.trace z*z.2 = -p.A z.2 := by
  have h := congrArg Prod.snd hz
  dsimp [field,chart,Perko.Chart.field,Field.eval,Poly.eval] at h
  have hn := hp.2.2.2.2
  field_simp at h
  dsimp [field,chart,Perko.Chart.field,Field.trace,Poly.dx,Poly.dy,A]
  linear_combination h

namespace Oblique.Upper

variable (u : Upper) (hb : 0 < u.b)

theorem plus_sign (hC : crit u.p < u.p.C) (h : u.r = plus u.p) : 0 < u.w := by
  have hc := (cPlus_sign u.p u.ha.2.1).2.1.mpr hC
  rw [w,a,w_eq _ u.hc,h]
  exact div_pos_of_neg_of_neg (by norm_num) hc

theorem minus_sign (h : u.r = minus u.p) : u.w < 0 := by
  rw [w,a,w_eq _ u.hc,h]
  exact div_neg_of_neg_of_pos (by norm_num) (cMinus_pos u.p u.ha.2.1)

def orient : ℝ := -σ u.p u.r

theorem orient_pos : 0 < u.orient*u.w := by
  have he : u.orient*u.w*|c u.p u.r| = 1 := by
    unfold orient
    rw [←σ_c]
    calc
      _ = -(σ u.p u.r)^2*(u.w*c u.p u.r) := by ring
      _ = 1 := by rw [σ_sq,u.w_c]; ring
  exact pos_of_mul_pos_left (he.symm ▸ zero_lt_one) (abs_nonneg _)

theorem orient_plus (h : 0 < u.w) : u.orient = 1 := by
  have hc := neg_of_mul_neg_right (show u.w*c u.p u.r < 0 by rw [u.w_c]; norm_num) h.le
  simp [orient,σ,hc]

theorem orient_minus (h : u.w < 0) : u.orient = -1 := by
  have hc := pos_of_mul_neg_right (show u.w*c u.p u.r < 0 by rw [u.w_c]; norm_num) h.le
  simp [orient,σ,hc.not_gt]

theorem scaled_pos {Γ : Orbit} (hΓ : u.p.field.PeriodicOrbit Γ)
    {m : Plane} (hm : m ∈ u.p.field.good) (hy : 0 < m.2) (hs : Surrounds Γ m)
    {z : Plane} (hz : z ∈ Γ ∨ Surrounds Γ z) : 0 < ((u.change hb).map z).2 := by
  rw [u.change_ordinate hb]
  exact div_pos (ordinate_pos _ _ u.hr u.hc hΓ hm hy hs hz) (u.small_pos hb)

theorem scaled_cap {Γ : Orbit} (hΓ : u.p.field.PeriodicOrbit Γ)
    {m : Plane} (hm : m ∈ u.p.field.good) (hy : 0 < m.2) (hs : Surrounds Γ m)
    {z : Plane} (hz : z ∈ Γ ∨ Surrounds Γ z) :
    u.a*((u.change hb).map z).2 < (1+u.a)*(u.params hb).K := by
  let e := u.change hb
  obtain ⟨x,hx,hn,⟨T,hT,hper⟩,he⟩ := e.periodic hΓ
  let L : Loop (u.params hb).field := ⟨x,hx,hn,T,hT,hper⟩
  have hp (t : ℝ) : 0 < (L.z t).2 := by
    obtain ⟨v,hv,hv'⟩ := he ▸ mem_range_self t
    rw [show L.z t = e.map v from hv'.symm]
    exact u.scaled_pos hb hΓ hm hy hs (.inl hv)
  have ha : (u.params hb).q < 0 := by rw [u.q_eq hb]; linarith [u.a_gt]
  have ht : ∃ t, (L.z t).2 = (e.map z).2 := by
    have hf : ∃ w ∈ Γ, (chart u.p u.r w).2 = (chart u.p u.r z).2 :=
      hz.elim (fun h => ⟨z,h,rfl⟩) (ordinate_attained u.p u.r)
    obtain ⟨w,hw,hw'⟩ := hf
    obtain ⟨t,ht⟩ := he.symm ▸ mem_image_of_mem e.map hw
    refine ⟨t,?_⟩
    change (x t).2 = _
    rw [ht]
    unfold e
    rw [u.change_ordinate hb,u.change_ordinate hb,hw']
  obtain ⟨t,ht⟩ := ht
  have hb' := DoubleParams.projection_cap (u.regular hb) ha L hp t
  rw [u.q_eq hb,neg_neg,sub_neg_eq_add,ht] at hb'
  exact hb'

theorem mark_location {m : Plane} (hm : u.p.field.attractingFocus m) (hy : 0 < m.2) :
    (0 < u.w → ((u.change hb).map m).2 ∈ Ioo 1 (u.params hb).K) ∧
      (u.w < 0 → (u.params hb).K < ((u.change hb).map m).2) := by
  let e := u.change hb
  let p := u.params hb
  let a := e.map m
  have hK := (u.regular hb).1
  have hsm := u.small_pos hb
  have hB := u.B_pos
  have ha : 0 < a.2 := by
    rw [show a.2 = (chart u.p u.r m).2/u.small from u.change_ordinate hb m]
    exact div_pos (ordinate_mark_pos _ _ u.hr u.hc hm.1 hy) hsm
  have htrace : (a.2-1)*(a.2-p.K) = -(e.scale*u.p.field.trace m*a.2) := by
    have hh := p.trace_at_zero (u.regular hb) a (e.equilibrium hm.1.1)
    change (u.params hb).field.trace ((u.change hb).map m)*a.2 = -((a.2-1)*(a.2-p.K)) at hh
    rw [u.change_trace hb] at hh
    exact neg_eq_iff_eq_neg.mp hh.symm
  constructor
  · intro hw
    have ho := u.orient_plus hw
    have hσ : σ u.p u.r = -1 := by unfold orient at ho; linarith
    have ht : e.scale < 0 := by
      unfold e
      rw [change_scale,u.mixed_eq,hσ]
      exact inv_lt_zero.mpr (by linarith only [mul_pos hB hsm])
    have hh : (a.2-1)*(a.2-p.K) < 0 := by
      rw [htrace]
      exact neg_neg_of_pos (mul_pos (mul_pos_of_neg_of_neg ht hm.2) ha)
    rcases mul_neg_iff.mp hh with h | h
    · exact ⟨sub_pos.mp h.1,sub_neg.mp h.2⟩
    · exact ((sub_pos.mp h.2).trans (sub_neg.mp h.1)).not_ge hK.le |>.elim
  intro hw
  have ho := u.orient_minus hw
  have hσ : σ u.p u.r = 1 := by unfold orient at ho; linarith
  have ht : 0 < e.scale := by
    unfold e
    rw [change_scale,u.mixed_eq,hσ]
    exact inv_pos.mpr (by linarith only [mul_pos hB hsm])
  have hh : 0 < (a.2-1)*(a.2-p.K) := by
    rw [htrace]
    exact neg_pos.mpr (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ht hm.2) ha)
  have hp : 1 < a.2 := by
    rw [show a.2 = (chart u.p u.r m).2/u.small from u.change_ordinate hb m]
    apply (one_lt_div hsm).mpr
    have hl := (u.p.focus_ordinate u.ha hm hy).trans u.hl
    have hlt : u.small < ordinate u.p u.r m.2 := by
      apply sub_pos.mp
      rw [small,u.diff]
      exact mul_pos (mul_pos (mul_pos u.t_pos (abs_pos.mpr u.hc)) u.P_pos) (sub_pos.mpr hl)
    refine hlt.trans ?_
    have he := hm.2
    have hj := zeroTrace u.p u.q_den.ne' m.2
    have hx : m.1 < (zeroTraceLine u.p m.2).1 := by
      apply lt_of_mul_lt_mul_left _ u.q_den.le
      dsimp [Field.trace,Poly.dx,Poly.dy,Params.field,zeroTraceLine] at he hj ⊢
      linarith only [he,hj]
    dsimp only [ordinate,chart,zeroTraceLine] at hx ⊢
    rw [hσ]
    linarith only [hx]
  exact sub_pos.mp (pos_of_mul_pos_right hh (sub_pos.mpr hp).le)


/-- Each of the two positions is attained by the given neutral orbit. -/
theorem neutral_contact (hu : used u.p u.r) (hC : crit u.p < u.p.C) (hg : Paired.gap u.p)
    {m : Plane} {Γ : Orbit} {P : ℝ → ℝ} {r : ℝ} (hm : u.p.field.attractingFocus m)
    (hy : 0 < m.2) (hs : Surrounds Γ m) (h : ReturnAt u.p.field Γ P r) (hn : deriv P r = 1) :
    ∃ w : (u.params hb).UpperContact u.orient,
      w.l ∈ (fun z => ((u.change hb).map z).2) '' Γ ∧
      w.n ∈ (fun z => ((u.change hb).map z).2) '' Γ := by
  obtain ⟨g,he,hi⟩ := (u.change hb).neutral_graph (u.regular hb) (u.change_trace hb) h hn hs hm.1.1
    (fun z hz => u.scaled_pos hb h.periodic hm.1 hy hs (.inl hz))
  have hf : ∃ w : (u.params hb).UpperContact u.orient, g.l < w.l ∧ w.n < g.h := by
    have hrs := u.residues hb u.orient_pos
    rcases hu with hu | ⟨hu,hC,ht⟩
    · have hw := u.plus_sign hC hu
      rw [u.orient_plus hw] at hrs ⊢
      simp only [one_mul] at hrs
      have hq : (u.params hb).q < 1 := by rw [u.q_eq hb]; linarith [u.a_gt]
      refine g.contact_of_nonneg (u.regular hb) hq hrs.1 hrs.2.1 hrs.2.2.1 he.ge ?_
      obtain ⟨z,hz,hz'⟩ := hi.symm ▸ (right_mem_Icc.mpr g.lh.le)
      have hcap := u.scaled_cap hb h.periodic hm.1 hy hs (.inl hz)
      change ((u.change hb).map z).2 = g.h at hz'
      rw [hz'] at hcap
      intro y hy
      have hyp := zero_lt_one.trans ((u.regular hb).1.trans hy.1)
      have hc := (mul_lt_mul_of_pos_left hy.2 (zero_lt_one.trans u.a_gt)).trans hcap
      exact (u.exterior_slope hb hw hyp (.inr hy.1) hc).trans ((u.params hb).gamma_lt (u.regular hb))
    have hw := u.minus_sign hu
    have hm' := (u.regular hb).1.trans ((u.mark_location hb hm hy).2 hw)
    have ha : u.a < 3 := by
      simpa only [a,hu,aMinus] using (reflected_range _ u.ha.2.1 hC ht).2.2
    obtain ⟨hlo,hhi⟩ := u.reflected_bounds hg hu hC ht
    rw [u.orient_minus hw] at hrs ⊢
    simp only [neg_one_mul,neg_pos] at hrs
    exact g.contact_of_nonpos (u.regular hb) hm' hrs.2.1.le he.le
      (fun y hy => u.reflected_slope hb hw ha hlo hhi hy.1 hy.2)
  obtain ⟨w,hw,hw'⟩ := hf
  rw [hi]
  have hh := w.inner.trans w.outer
  exact ⟨w,⟨hw.le,(hh.trans hw').le⟩,⟨(hw.trans hh).le,hw'.le⟩⟩

def delta : ℝ := u.orient*((u.params hb).L/(u.params hb).k) -
  u.orient*(u.params hb).U*(u.b*(u.a-u.b)/(u.a+1))

theorem contact_bounds (w : (u.params hb).UpperContact u.orient)
    (hcap : u.a*w.n < (1+u.a)*(u.params hb).K) :
    upperGap u.a u.b ∧ u.b < u.P/5 ∧ 0 < u.delta hb ∧
      2*(1+u.b) < w.l/(w.l-1)+w.n/(w.n-1) ∧
      u.orient*(u.params hb).V < (w.n-(u.params hb).K)*u.delta hb ∧
      (w.n-(u.params hb).K)*u.delta hb < (u.params hb).K*u.delta hb/u.a := by
  obtain ⟨h,hx,hy,he,hd⟩ := UpperMean.contact_pair (u.params hb) (u.regular hb) u.a_gt
    (u.q_eq hb) hb (u.K_eq hb) w
  obtain ⟨_,hU,hV,_⟩ := u.residues hb u.orient_pos
  have h₀ : upperGap u.a u.b := ⟨h,_,_,_,hU,hV,he,hd⟩
  obtain ⟨h₁,_,h₂⟩ := h.at_gap u.a_gt hU hV he hd
  have ht := (h.orders u.a_gt ⟨h.hx,le_rfl⟩).1
  have hn := sub_pos.mpr ((u.regular hb).1.trans w.outer)
  have hl := sub_pos.mpr w.low
  have hK := sub_pos.mpr w.outer
  have hs : 2*(1+u.b) < w.l/(w.l-1)+w.n/(w.n-1) := by
    have hz (s : ℝ) (he : s-1 ≠ 0) : s/(s-1)=1+1/(s-1) := by field_simp; ring
    rw [hz w.l hl.ne',hz w.n hn.ne',←hx,←hy]
    unfold UpperMean.Pair.i
    linarith only [ht]
  have ha := zero_lt_one.trans u.a_gt
  have h₃ : u.b*(u.b-h.x)/h.x = 1/(w.n-(u.params hb).K) := by
    have ht' : h.x = u.b-1/(w.n-1) := by linarith only [hx]
    apply (div_eq_div_iff h.hx.ne' hK.ne').mpr
    rw [hx,ht',u.K_eq hb]
    field_simp
    ring
  rw [h₃,mul_one_div] at h₂
  change _ < u.delta hb at h₂
  have hp := (div_pos hV hK).trans h₂
  refine ⟨h₀,h₁,hp,hs,?_,?_⟩
  · simpa only [mul_comm (u.delta hb)] using (div_lt_iff₀ hK).mp h₂
  apply (lt_div_iff₀ ha).mpr
  linarith only [mul_lt_mul_of_pos_right hcap hp]

theorem upperGap_of_contact (hu : used u.p u.r) (hC : crit u.p < u.p.C) (hg : Paired.gap u.p)
    {P : ℝ → ℝ} {r : ℝ} (hr : u.p.contactAt P r) : upperGap u.a u.b := by
  have hb := u.b_pos_of_used hg hu hC
  obtain ⟨m,Γ,hy,hm,_,hs,h,hP⟩ := hr
  obtain ⟨w,_,z,hz,he⟩ := u.neutral_contact hb hu hC hg hm hy hs h hP.tangent
  have hc := u.scaled_cap hb h.periodic hm.1 hy hs (.inl hz)
  change ((u.change hb).map z).2 = w.n at he
  rw [he] at hc
  exact (u.contact_bounds hb w hc).1

end Oblique.Upper

/-- The paired height data in §12.7 are consequences of the physical return. -/
theorem Oblique.paired_heights_of_contact {p : Params} (ha : p.admissible)
    (hu : crit p < p.C) {P : ℝ → ℝ} {r : ℝ} (hc : p.contactAt P r) :
    ∃ u : Upper, u.p = p ∧ u.r = plus p ∧ Saddle.neutral p ∧ upperGap u.a u.b := by
  have hs := p.saddleRange_of_positive ha.1 ha.2.1.1 (by linarith [ha.2.1.2.1])
  have hn := Saddle.neutral_of_contact hs hc
  have hg := Saddle.gap_of_neutral p ha hu hn
  obtain ⟨u,rfl,hr⟩ := upper_exists p ha hu (.inl rfl)
  exact ⟨u,rfl,hr,hn,u.upperGap_of_contact (.inl hr) hu hg hc⟩

end FourCycles
