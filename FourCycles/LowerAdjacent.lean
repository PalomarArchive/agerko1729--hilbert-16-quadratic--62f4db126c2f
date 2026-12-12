module

public import FourCycles.UpperNegative
public import FourCycles.BelowNeutral
public import FourCycles.BelowExpansion
public import FourCycles.LowRestricted

@[expose] public section

/-! # Lower primary pair with nonnegative upper residue (§7.3) -/

open Set Filter
open scoped Topology
noncomputable section
namespace FourCycles.DoubleParams

variable (p : DoubleParams)
section
variable (hp : p.regular)
include hp

theorem PL_valid (hq : 1 < p.q) (hv : 0 ≤ p.V) (hl : p.L < 0) : p.PL.Valid 0 := by
  have h := hp.1
  have hk := sub_pos.mpr h
  have ha : 0 < p.PL.α := one_div_pos.mpr hk
  have he : p.PL.A 0 = -p.K*p.L-p.k*p.V := by
    dsimp [PL,b,Inactive.Profile.A]
    field_simp [(sub_neg.mpr h).ne]
    unfold k
    ring
  have hc : p.k < 0 := sub_neg.mpr hq
  have hpos : 0 < p.PL.A 0 := by
    rw [he]
    linarith only [mul_neg_of_pos_of_neg (zero_lt_one.trans h) hl,mul_nonpos_of_nonpos_of_nonneg hc.le hv]
  exact ⟨div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hv) hk.le,le_rfl,ha,hpos⟩

theorem PL_inner {x : ℝ} (hx : x ∈ Ioo 1 p.K) : p.PL.α < p.ZL x := by
  have hk := hp.1
  have h₁ := hx.1
  have h₂ := hx.2
  rw [←sub_pos,p.ZL_eq hk h₂]
  positivity

theorem PL_outer {x : ℝ} (hx : x ∈ Ioo 0 1) : p.ZL x ∈ Ioo 0 p.PL.α := by
  have hk := hp.1
  have hx' := hx.2.trans hk
  refine ⟨div_pos hx.1 (sub_pos.mpr hx'),?_⟩
  rw [←sub_neg,p.ZL_eq hk hx']
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (zero_lt_one.trans hk) (sub_neg.mpr hx.2))
    (by positivity)

theorem low_slope_order {x y m ε : ℝ} (hx : x ∈ Ioo 1 p.K) (hy : y ∈ Ioo 0 1)
    (he : ∀ z ∈ Ioo (p.ZL y) p.PL.α, 0 < ε*(m-p.PL.Q z))
    (hi : ∀ z ∈ Ioo p.PL.α (p.ZL x), ε*(m-p.PL.Q z) < 0) :
    ε*(p.T p.K p.V y + m*p.F y) < ε*(p.T p.K p.V x+m*p.F x) := by
  apply p.meeting_order hp hy.1 hy.2 hx.1 (fun h => hx.2.not_ge h.2)
  intro z hz hn
  have hz' := hz.2.trans hx.2
  rw [p.Td_low hp.1 hz' hn,mul_comm ε (p.A z),mul_assoc]
  rcases lt_or_gt_of_ne hn with h | h
  · exact mul_pos (p.A_low hp.1 h)
      (he _ ⟨p.ZL_incr hp.1 (hy.2.trans hp.1) hz' hz.1,(p.PL_outer hp ⟨hy.1.trans hz.1,h⟩).2⟩)
  exact mul_pos_of_neg_of_neg (p.A_middle ⟨h,hz'⟩)
    (hi _ ⟨p.PL_inner hp ⟨h,hz'⟩,p.ZL_incr hp.1 hz' hx.2 hz.2⟩)

theorem low_force_repr {x : ℝ} (hx : 0 < x) (hn : x ≠ 1) (hk : x < p.K) :
    p.D x = -p.γ*p.F x+p.T p.K p.V x-p.S x*p.U/(x-1) := by
  rw [p.D_eq hp hx.ne' hn hk.ne,T]
  ring

theorem PL_necessary (hq : 1 < p.q) (hv : 0 ≤ p.V) (hl : p.L < 0) (hu : p.U ≤ 0)
    {x y : ℝ} (hx : x ∈ Ioo 1 p.K) (hy : y ∈ Ioo 0 1) (hf : p.F x = p.F y) (hg : p.D x ≤ p.D y) :
    p.PL.d < 0 := by
  have hy' := hy.2.trans hp.1
  have h₁ := div_nonneg_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (p.S_pos hy.1).le hu)
    (sub_nonpos.mpr hy.2.le)
  have h₂ := div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (p.S_pos (zero_lt_one.trans hx.1)).le hu) (sub_nonneg.mpr hx.1.le)
  rw [p.low_force_repr hp (zero_lt_one.trans hx.1) hx.1.ne' hx.2,
    p.low_force_repr hp hy.1 hy.2.ne hy',hf] at hg
  by_contra! hn
  obtain ⟨m,_,he,hi⟩ := p.PL.separated (p.PL_valid hp hq hv hl) hn
  have hh := p.low_slope_order hp (ε := 1) (m := m) hx hy
    (fun z hz => by rw [one_mul]; exact sub_pos.mpr (he z ⟨(p.PL_outer hp hy).1.trans hz.1,hz.2⟩))
    (fun z hz => by rw [one_mul]; exact sub_neg.mpr (hi z hz.1))
  rw [hf] at hh
  linarith only [hg,h₁,h₂,hh]

theorem PL_contact (hq : 1 < p.q) (hv : 0 ≤ p.V) (hl : p.L < 0) (hu : 0 ≤ p.U)
    {x y : ℝ} (hx : x ∈ Ioo 1 p.K) (hy : y ∈ Ioo 0 1) (hf : p.F y ≤ p.F x) (hg : p.D y ≤ p.D x) :
    p.PL.Q (p.ZL y) < p.PL.Q (p.ZL x) ∧ ∀ z ∈ Ico x p.K, 0 < p.PL.Q (p.ZL z) := by
  have hy' := hy.2.trans hp.1
  have ho := p.PL_outer hp hy
  have hi := p.PL_inner hp hx
  have h := p.PL_valid hp hq hv hl
  rcases le_or_gt 0 p.PL.d with hd | hd
  · obtain ⟨m,hm,he,hi'⟩ := p.PL.separated h hd
    exact ⟨(he _ ho).trans (hi' _ hi),fun z hz =>
      hm.trans (hi' _ (p.PL_inner hp ⟨hx.1.trans_le hz.1,hz.2⟩))⟩
  have hm := p.PL.outer_Q h hd ho
  have hh : p.PL.Q (p.ZL y) < p.PL.Q (p.ZL x) := by
    by_contra! hn
    obtain ⟨h₁,h₂⟩ := p.PL.before h hd ho hi hn
    have he := p.low_slope_order hp (ε := -1) (m := p.PL.Q (p.ZL y)) hx hy
      (fun z hz => by rw [neg_one_mul,neg_pos]; exact sub_neg.mpr (h₁ z hz))
      (fun z hz => by rw [neg_one_mul,neg_neg_iff_pos]; exact sub_pos.mpr (h₂ z hz))
    have h₃ := div_nonpos_of_nonneg_of_nonpos (mul_nonneg (p.S_pos hy.1).le hu) (sub_nonpos.mpr hy.2.le)
    have h₄ := div_nonneg (mul_nonneg (p.S_pos (zero_lt_one.trans hx.1)).le hu)
      (sub_nonneg.mpr hx.1.le)
    rw [p.low_force_repr hp (zero_lt_one.trans hx.1) hx.1.ne' hx.2,
      p.low_force_repr hp hy.1 hy.2.ne hy'] at hg
    linarith only [hg,h₃,h₄,he,mul_le_mul_of_nonneg_left hf hm.le,
      mul_le_mul_of_nonneg_left hf (p.γ_pos (zero_lt_one.trans hq)).le]
  exact ⟨hh,fun z hz => p.PL.persists h hd hi ((p.ZL_incr hp.1).monotoneOn hx.2 hz.2 hz.1) (hm.trans hh)⟩

end

variable {p} {m x : ℝ}

theorem Graph.Low.large_attracts {g : Graph p m} (h : g.Low x) (hc : g.confined)
    (hp : p.regular) (hq : 1 < p.q) (hl : p.L < 0) (hv : 0 ≤ p.V) (hm : 1 ≤ m) :
    g.τ x < g.τ g.l := by
  have hγ := p.γ_pos (zero_lt_one.trans hq)
  have hu : 0 ≤ p.U := by
    rcases hm.lt_or_eq with hh | hh
    · exact (g.U_pos hp.1 h.start.le hh).le
    rw [U,hh,g.R_mark,zero_div]
  have hf : Below.floor p < g.l := by
    apply (div_lt_iff₀ (by linarith : 0 < 2*p.q+1)).mpr
    linarith only [hc.2 (by linarith)]
  have hb (t : ℝ) (ht : g.l < t) : 0 ≤ p.b 1 t := by
    have h' := Below.bpos p hq (hf.trans ht)
    unfold b k
    exact div_nonneg (by linarith only [h']) (sq_nonneg _)
  have hs (t : ℝ) (ht : t < p.K) (hn : t ≠ 1) :
      p.slope t = p.γ+p.PL.Q (p.ZL t)-t^2/p.A t*(p.U*p.b 1 t) := by
    rw [←p.Td_low hp.1 ht hn]
    unfold slope Td B
    ring
  have hi (t : ℝ) (ht : t ∈ Ioo 1 p.K) : p.γ+p.PL.Q (p.ZL t) ≤ p.slope t := by
    rw [hs t ht.2 ht.1.ne']
    have hw := mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonneg_of_nonpos (sq_nonneg t) (p.A_middle ht).le) (mul_nonneg hu (hb t (h.start.trans ht.1)))
    linarith only [hw]
  have he (t : ℝ) (ht : t ∈ Ioo g.l 1) : p.slope t ≤ p.γ+p.PL.Q (p.ZL t) := by
    rw [hs t (ht.2.trans hp.1) ht.2.ne]
    have hb' := hb t ht.1
    have ha := p.A_low hp.1 ht.2
    exact sub_le_self _ (by positivity)
  have htest (y : ℝ) (hy : y ∈ Ioo g.l 1) (z : ℝ) (hz : z ∈ Ioo 1 x)
      (hf : p.F y ≤ p.F z) (hg : p.D y ≤ p.D z) :
      p.slope y < p.slope z ∧ ∀ t ∈ Ico z x, 0 < p.slope t := by
    have hz' : z ∈ Ioo 1 p.K := ⟨hz.1,hz.2.trans_le h.cap⟩
    obtain ⟨h₁,h₂⟩ := p.PL_contact hp hq hv hl hu hz' ⟨g.lp.trans hy.1,hy.2⟩ hf hg
    refine ⟨((he y hy).trans_lt (add_lt_add_right h₁ p.γ)).trans_le (hi z hz'),?_⟩
    intro t ht
    have ht' := ht.2.trans_le h.cap
    exact (add_pos hγ (h₂ t ⟨ht.1,ht'⟩)).trans_le (hi t ⟨hz.1.trans_le ht.1,ht'⟩)
  rcases hm.lt_or_eq with hh | hh
  · exact h.restricted hp hh htest
  subst m
  have hu' : p.U = 0 := by rw [U,g.R_mark,zero_div]
  obtain ⟨z,hz,y,hy,hf,hg⟩ := h.force hp
  have h₀ := p.PL_necessary hp hq hv hl hu'.le ⟨hz.1,hz.2.trans_le h.cap⟩ ⟨g.lp.trans hy.1,hy.2⟩ hf hg
  exact h.restricted_of_weak hp h₀ htest

theorem Graph.lower_inside (g : Graph p m) (hc : g.confined) (hp : p.regular)
    (hq : 1 < p.q) (hl : p.L < 0) (hm : 1 ≤ m) (hK : m < p.K) (hv : 0 ≤ p.V) :
    g.exponent < 0 :=
  g.exponent_neg hp.1 (fun _ h => h.large_attracts hc hp hq hl hv hm)
    (fun _ h => h.secondary hp hq hl.le hK)

theorem lower_shape (hp : p.regular) (hq : 1 < p.q) (hv : 0 ≤ p.V)
    (hu : p.U < 0) (hl : p.L < 0) (hd : p.PL.d < 0) :
    (∀ y ∈ Ioo (Below.floor p) 1, p.γ < p.slope y) ∧
    (∀ x y, Below.floor p < x → x < y → y < p.K →
      (y < 1 ∨ 1 < x) → p.γ ≤ p.slope x → p.slope x < p.slope y) := by
  have hi := p.PL_valid hp hq hv hl
  have h₀ := Below.floor_pos p hq
  have h₁ (x : ℝ) (hx : Below.floor p < x) : 0 < 1+p.q*(x-1) := by
    linarith only [Below.bpos p hq hx]
  constructor
  · intro y hy
    have hz := p.PL_outer hp ⟨h₀.trans hy.1,hy.2⟩
    have ha := p.PL.outer_pos hi hd hz
    have hw : corrPole (p.K-1) 1 p.q (y-1) < 0 :=
      div_neg_of_pos_of_neg (mul_pos (by linarith only [hy.2.trans hp.1]) (h₁ _ hy.1))
        (Odd.pow_neg (by decide) (sub_neg.mpr hy.2))
    have hh : 0 < p.lowCorr y := add_pos ha (mul_pos_of_neg_of_neg hu hw)
    rw [p.slope_low hp (hy.2.trans hp.1) hy.2.ne,lt_add_iff_pos_right]
    exact mul_pos (sq_pos_of_pos hz.1) hh
  intro x y hx hxy hy hr hs
  have hx' := hxy.trans hy
  have hn := hr.elim (fun h => (hxy.trans h).ne) (fun h => h.ne')
  have hn' := hr.elim (fun h => h.ne) (fun h => (h.trans hxy).ne')
  have hZ := p.ZL_incr hp.1 hx' hy hxy
  have hz : 0 < p.ZL x := div_pos (h₀.trans hx) (sub_pos.mpr hx')
  have hm := p.PL.A_incr hi.1 hd hZ (by
    rcases hr with h | h
    · exact .inl (p.PL_outer hp ⟨h₀.trans (hx.trans hxy),h⟩).2
    exact .inr (p.PL_inner hp ⟨h,hx'⟩))
  have hpol := corrPole_decreases (sub_pos.mpr hp.1) zero_lt_one (sub_lt_sub_right hxy 1)
    (sub_lt_sub_right hy 1) (hr.imp sub_neg.mpr sub_pos.mpr) (h₁ _ hx) (h₁ _ (hx.trans hxy))
  have hg : p.lowCorr x < p.lowCorr y := add_lt_add hm (mul_lt_mul_of_neg_left hpol hu)
  rw [p.slope_low hp hx' hn,le_add_iff_nonneg_right] at hs
  have hp' := nonneg_of_mul_nonneg_right hs (sq_pos_of_pos hz)
  rw [p.slope_low hp hx' hn,p.slope_low hp hy hn',add_lt_add_iff_left]
  exact (mul_le_mul_of_nonneg_right ((sq_le_sq₀ hz.le (hz.trans hZ).le).mpr hZ.le) hp').trans_lt
    (mul_lt_mul_of_pos_left hg (sq_pos_of_pos (hz.trans hZ)))

theorem BelowData.gap_neutral {a : Plane} {hp : p.regular} (d : p.BelowData hp a x)
    (hq : 1 < p.q) (hl : p.L < 0) (hv : 0 ≤ p.V) (hd : p.PL.d < 0)
    (hn : deriv (rayReturn p.field a) x = 1) : iteratedDeriv 2 (rayReturn p.field a) x < 0 := by
  have hs : ∀ y ∈ Ioc p.K d.v.rows.h, p.slope y < 1/4 := by
    intro y hy
    have hv' : 0 < p.V := div_pos (neg_pos.mpr (d.restoring ⟨hp.1.le,hy.1.le.trans hy.2⟩))
      (sub_pos.mpr hp.1)
    have hy' := hp.1.trans hy.1
    have hD : p.D y < 0 := mul_neg_of_pos_of_neg (p.S_pos (zero_lt_one.trans hy'))
      (div_neg_of_neg_of_pos (d.restoring ⟨hy'.le,hy.2⟩) (p.A_high hp.1 hy.1))
    exact (p.high_secondary_slope hp hq hl.le hv' hy.1 hD).trans (p.gamma_lt hp)
  apply d.of_inputs hq hs hn
  intro u v e i he hi he' hi'
  obtain ⟨hpos,hmono⟩ := lower_shape hp hq hv d.residue hl hd
  have hm : StrictMonoOn e (Ioo 0 d.time) := by
    intro s hs t ht hst
    rw [(he' s hs).2,(he' t ht).2]
    have hy := (he' t ht).1.2
    exact hmono _ _ (he' s hs).1.1 (he hs ht hst) (hy.trans hp.1) (.inl hy) (hpos _ (he' s hs).1).le
  refine ⟨hm,?_⟩
  intro s t hs hst ht hle
  have hs' : s ∈ Ioo 0 d.time := ⟨hs,hst.trans ht⟩
  have ht' : t ∈ Ioo 0 d.time := ⟨hs.trans hst,ht⟩
  have hh : p.γ < e t := by rw [(he' t ht').2]; exact hpos _ (he' t ht').1
  rcases lt_or_ge (i t) p.γ with hlt | hgt
  · exact hlt.trans hh
  apply lt_trans _ (hle.trans_lt (hm hs' ht' hst))
  rw [(hi' t ht').2] at hgt ⊢
  rw [(hi' s hs').2]
  have hy := (hi' t ht').1.1
  exact hmono _ _ ((Below.floor_lt p hq).trans hy) (hi hs' ht' hst) (hi' s hs').1.2 (.inr hy) hgt

/-- Two tests in the remaining negative-upper-residue configurations. -/
structure UpperResidueTest (p : DoubleParams) : Prop where
  outside : ∀ m, ∀ g : Graph p m, g.confined → p.V < 0 → m < 1 → 0 < g.exponent
  inside : ∀ m, ∀ g : Graph p m, g.confined → p.V < 0 → 1 ≤ m → m < p.K → False

theorem lower_test (hp : p.regular) (hq : 1 < p.q) (hl : p.L < 0) (h : p.UpperResidueTest) :
    Below.HitTest p := by
  intro a he ha hm x hx hh hn
  obtain ⟨L,_,hs,hno,hd⟩ := Perko.Chart.hit_loop he ha hx hh
  obtain ⟨s,g,hg,heq⟩ := p.graph_of_upper_confined hp L ha hs he
  have hder : deriv (rayReturn p.field a) x = Real.exp g.exponent := by
    rw [heq,span_integral_eq s hno]
    exact hd
  have hm' : a.2 < 1 := by
    by_contra! hm'
    rcases lt_or_ge p.V 0 with hv | hv
    · exact h.inside _ g hg hv hm' (hm.trans_lt hp.1)
    rw [hder,←Real.exp_zero] at hn
    exact (Real.exp_lt_exp.mpr (g.lower_inside hg hp hq hl hm' (hm.trans_lt hp.1) hv)).not_ge hn
  refine ⟨hm',?_⟩
  intro hf
  rcases lt_or_ge p.V 0 with hv | hv
  · have he := Real.exp_lt_exp.mpr (h.outside _ g hg hv hm')
    rw [Real.exp_zero,←hder,hf] at he
    exact (lt_irrefl _ he).elim
  obtain ⟨d⟩ := p.below_data hp he ha hm' hx hh
  obtain ⟨_,hi⟩ := g.low_active hp.1 hm'
  obtain ⟨u,hu,z,hz,hF,hD⟩ := hi.force hp
  have hs := p.PL_necessary hp hq hv hl d.residue.le ⟨hu.1,hu.2.trans_le hi.cap⟩
    ⟨g.lp.trans hz.1,hz.2⟩ hF hD
  exact d.gap_neutral hq hl hv hs hf

theorem lower_count_of_residue (hp : p.regular) (hq : 1 < p.q) (hl : p.L < 0)
    (h : ∀ v : DoubleParams, v.regular → v.q = p.q → v.L = p.L → v.UpperResidueTest)
    {a : Plane} (ha : 0 < a.2) (ht : p.field.trace a ≠ 0) : (p.field.nest a).encard ≤ 2 := by
  rcases lt_or_ge a.2 1 with hm | hm
  · exact below_two hp hq ha hm (fun v hv hq' hL =>
      lower_test hv (hq'.symm ▸ hq) (hL.symm ▸ hl) (h v hv hq' hL))
  by_cases he : p.field.eval a = 0
  swap
  · have hn : (p.field.nest a).Subsingleton := fun _ hx _ _ => (he hx.2.1).elim
    exact (encard_le_one_iff_subsingleton.mpr hn).trans (by norm_num)
  have hne := (mark_away hp he ha ht).2
  have hn : (p.field.nest a).Subsingleton := by
    apply p.unique_of_sign_confined hp ha (-1)
    intro g hc
    rcases lt_or_gt_of_ne hne with hK | hK
    swap
    · exact ((g.high_secondary_obstruction hp hq hK).2.not_ge hl.le).elim
    rw [neg_one_mul,neg_pos]
    rcases lt_or_ge p.V 0 with hv | hv
    · exact ((h p hp rfl rfl).inside _ g hc hv hm hK).elim
    exact g.lower_inside hc hp hq hl hm hK hv
  exact (encard_le_one_iff_subsingleton.mpr hn).trans (by norm_num)

end FourCycles.DoubleParams
