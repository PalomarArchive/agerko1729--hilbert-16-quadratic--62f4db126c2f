module

public import FourCycles.DoubleNegative
public import FourCycles.LargeRatio

@[expose] public section

/-!
# Positive inactive residues (§7.3)

On the physically confined projection the active pole has the required
derivative sign. Removing it leaves a displaced reciprocal plus a
linear term in a fractional linear coordinate. The sign of the
displaced residue distinguishes a global separation from a crossing.
-/

open Set
noncomputable section
namespace FourCycles.DoubleParams

namespace Inactive.Profile

variable (P : Inactive.Profile) {l x y : ℝ}

def Valid (l : ℝ) : Prop := P.b ≤ 0 ∧ 0 ≤ l ∧ l < P.α ∧ 0 < P.A l

theorem A_incr (hb : P.b ≤ 0) (hd : P.d < 0) (h : x < y)
    (ha : y < P.α ∨ P.α < x) : P.A x < P.A y := by
  have hh : 0 < (x-P.α)*(y-P.α) := by
    rcases ha with ha | ha
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr (h.trans ha)) (sub_neg.mpr ha)
    · exact mul_pos (sub_pos.mpr ha) (sub_pos.mpr (ha.trans h))
  have h₁ := left_ne_zero_of_mul hh.ne'
  have h₂ := right_ne_zero_of_mul hh.ne'
  rw [← sub_neg,show P.A x-P.A y = (y-x)*(P.d/((x-P.α)*(y-P.α))+P.b) by
    unfold A
    field_simp
    ring]
  exact mul_neg_of_pos_of_neg (sub_pos.mpr h) (add_neg_of_neg_of_nonpos (div_neg_of_neg_of_pos hd hh) hb)

theorem Q_incr (hx : 0 < x) (hxy : x < y) (hA : P.A x < P.A y) (hy : 0 < P.A y) :
    P.Q x < P.Q y :=
  (mul_lt_mul_of_pos_left hA (sq_pos_of_pos hx)).trans_le
    (mul_le_mul_of_nonneg_right (by nlinarith : x^2 ≤ y^2) hy.le)

theorem outer_pos (h : P.Valid l) (hd : P.d < 0) (hx : x ∈ Ioo l P.α) : 0 < P.A x :=
  h.2.2.2.trans (P.A_incr h.1 hd hx.1 (.inl hx.2))

theorem outer_Q (h : P.Valid l) (hd : P.d < 0) (hx : x ∈ Ioo l P.α) : 0 < P.Q x :=
  mul_pos (sq_pos_of_pos (h.2.1.trans_lt hx.1)) (P.outer_pos h hd hx)

theorem separated (h : P.Valid l) (hd : 0 ≤ P.d) :
    ∃ m, 0 < m ∧ (∀ z ∈ Ioo l P.α, P.Q z < m) ∧ (∀ z ∈ Ioi P.α, m < P.Q z) := by
  let R := fun z => -P.b*(z+P.β)
  have hm : Monotone R := fun _ _ hxy =>
    mul_le_mul_of_nonneg_left (add_le_add_left hxy _) (neg_nonneg.mpr h.1)
  have h₁ (z : ℝ) (hz : z < P.α) : P.A z ≤ R z := by
    have hh := div_nonpos_of_nonneg_of_nonpos hd (sub_nonpos.mpr hz.le)
    unfold A R
    linarith only [hh]
  have h₂ (z : ℝ) (hz : P.α < z) : R z ≤ P.A z := by
    have hh := div_nonneg hd (sub_nonneg.mpr hz.le)
    unfold A R
    linarith only [hh]
  have ha := h.2.1.trans_lt h.2.2.1
  have hR : 0 < R P.α := (h.2.2.2.trans_le (h₁ l h.2.2.1)).trans_le (hm h.2.2.1.le)
  refine ⟨P.α^2*R P.α,by positivity,?_,?_⟩
  · intro z hz
    have hz' := h.2.1.trans_lt hz.1
    exact (mul_le_mul_of_nonneg_left ((h₁ z hz.2).trans (hm hz.2.le)) (sq_nonneg z)).trans_lt
      (mul_lt_mul_of_pos_right ((sq_lt_sq₀ hz'.le ha.le).mpr hz.2) hR)
  intro z hz
  change P.α < z at hz
  exact (mul_lt_mul_of_pos_right ((sq_lt_sq₀ ha.le (ha.trans hz).le).mpr hz) hR).trans_le
    (mul_le_mul_of_nonneg_left ((hm hz.le).trans (h₂ z hz)) (sq_nonneg z))

theorem before (h : P.Valid l) (hd : P.d < 0) (hx : x ∈ Ioo l P.α) (_hy : P.α < y)
    (hle : P.Q y ≤ P.Q x) :
    (∀ z ∈ Ioo x P.α, P.Q x < P.Q z) ∧ (∀ z ∈ Ioo P.α y, P.Q z < P.Q x) := by
  constructor
  · intro z hz
    exact P.Q_incr (h.2.1.trans_lt hx.1) hz.1 (P.A_incr h.1 hd hz.1 (.inl hz.2))
      (P.outer_pos h hd ⟨hx.1.trans hz.1,hz.2⟩)
  intro z hz
  have h₀ := h.2.1.trans_lt (h.2.2.1.trans hz.1)
  have hm := P.A_incr h.1 hd hz.2 (.inr hz.1)
  rcases lt_or_ge 0 (P.A y) with hv | hv
  · exact (P.Q_incr h₀ hz.2 hm hv).trans_le hle
  exact (P.Q_neg h₀ (hm.trans_le hv)).trans (P.outer_Q h hd hx)

theorem persists (h : P.Valid l) (hd : P.d < 0) (hx : P.α < x) (hy : x ≤ y)
    (hp : 0 < P.Q x) : 0 < P.Q y := by
  rcases hy.lt_or_eq with hxy | rfl
  · have ha := pos_of_mul_pos_right hp (sq_nonneg x)
    exact mul_pos (sq_pos_of_pos (h.2.1.trans_lt (h.2.2.1.trans (hx.trans hxy))))
      (ha.trans (P.A_incr h.1 hd hxy (.inr hx)))
  exact hp

end Inactive.Profile

variable (p : DoubleParams)

theorem meeting_order (hp : p.regular) {r t a b c m ε : ℝ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hn : r ∉ Icc a c)
    (ht : ∀ z ∈ Ioo a c, z ≠ b → 0 < ε*p.A z*(m-p.Td r t z)) :
    ε*(p.T r t a+m*p.F a) < ε*(p.T r t c+m*p.F c) := by
  let f := fun z => ε*(p.T r t z + m*p.F z)
  have hc : ContinuousOn f (Icc a c) := by
    intro s hs
    have h := ha.trans_le hs.1
    have h' : s ≠ r := fun he => hn (he ▸ hs)
    exact (((p.T_cont h h').add ((p.F_deriv hp h).continuousAt.const_mul m)).const_mul ε).continuousWithinAt
  have hd (s : ℝ) (hs : s ∈ Ioo a c) (hneq : s ≠ b) : 0 < deriv f s := by
    have h := ha.trans hs.1
    have h' : s ≠ r := fun he => hn (he ▸ Ioo_subset_Icc_self hs)
    have hpos := ht s hs hneq
    have hA : p.A s ≠ 0 := by intro he; simp [he] at hpos
    have he : HasDerivAt f (ε*p.A s*(m-p.Td r t s)*p.S s/s^3) s := by
      refine (((p.T_deriv hp h h' hA).add ((p.F_deriv hp h).const_mul m)).const_mul ε).congr_deriv ?_
      unfold Fd
      ring
    rw [he.deriv]
    exact div_pos (mul_pos hpos (p.S_pos h)) (pow_pos h _)
  exact (Excursion.rises hab (hc.mono (Icc_subset_Icc_right hbc.le))
    (fun t ht => hd t ⟨ht.1,ht.2.trans hbc⟩ ht.2.ne)).trans
    (Excursion.rises hbc (hc.mono (Icc_subset_Icc_left hab.le))
      (fun t ht => hd t ⟨hab.trans ht.1,ht.2⟩ ht.1.ne'))

section
variable (hp : p.regular)
include hp

theorem PH_valid (hu : 0 ≤ p.U) (hl : p.L < 0) : p.PH.Valid 1 := by
  have hk := sub_pos.mpr hp.1
  have ha : 1 < p.PH.α := (lt_div_iff₀ hk).mpr (by linarith)
  have he : p.PH.A 1 = -p.L := by
    unfold Inactive.Profile.A
    rw [show 1-p.PH.α = -1/(p.K-1) by unfold PH; dsimp; field_simp; ring]
    dsimp [PH,b]
    field_simp
    unfold k
    ring
  exact ⟨div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) hk.le,zero_le_one,ha,he.symm ▸ neg_pos.mpr hl⟩

theorem PH_inner {x : ℝ} (hx : x ∈ Ioo 1 p.K) : p.PH.α < ZH x := by
  have hk := hp.1
  have h₁ := hx.1
  have h₂ := hx.2
  rw [←sub_pos,p.ZH_eq hk h₁]
  positivity

theorem PH_outer {x : ℝ} (hx : p.K < x) : ZH x ∈ Ioo 1 p.PH.α := by
  have hk := hp.1
  have hx' := hk.trans hx
  refine ⟨above_one hx',?_⟩
  rw [←sub_neg,p.ZH_eq hk hx']
  exact div_neg_of_neg_of_pos (sub_neg.mpr hx) (by positivity)

theorem high_slope_order {x y m ε : ℝ} (hx : x ∈ Ioo 1 p.K) (hy : p.K < y)
    (he : ∀ z ∈ Ioo (ZH y) p.PH.α, 0 < ε*(m-p.PH.Q z))
    (hi : ∀ z ∈ Ioo p.PH.α (ZH x), ε*(m-p.PH.Q z) < 0) :
    ε*(p.T 1 p.U x + m*p.F x) < ε*(p.T 1 p.U y+m*p.F y) := by
  apply p.meeting_order hp (zero_lt_one.trans hx.1) hx.2 hy (fun h => hx.1.not_ge h.1)
  intro z hz hn
  have hz' := hx.1.trans hz.1
  rw [p.Td_high hp.1 hz' hn,mul_comm ε (p.A z),mul_assoc]
  rcases lt_or_gt_of_ne hn with h | h
  · exact mul_pos_of_neg_of_neg (p.A_middle ⟨hz',h⟩)
      (hi _ ⟨p.PH_inner hp ⟨hz',h⟩,ZH_decr hx.1 hz' hz.1⟩)
  exact mul_pos (p.A_high hp.1 h)
    (he _ ⟨ZH_decr hz' (hp.1.trans hy) hz.2,(p.PH_outer hp h).2⟩)

theorem high_force_repr {x : ℝ} (hx : 1 < x) (hn : x ≠ p.K) :
    p.D x = -p.γ*p.F x+p.T 1 p.U x-p.S x*p.V/(x-p.K) := by
  rw [p.D_eq hp (zero_lt_one.trans hx).ne' hx.ne' hn,T]
  ring

theorem PH_necessary (hu : 0 ≤ p.U) (hl : p.L < 0) (hv : p.V ≤ 0) {x y : ℝ}
    (hx : x ∈ Ioo 1 p.K) (hy : p.K < y) (hf : p.F x = p.F y) (hg : p.D y ≤ p.D x) :
    p.PH.d < 0 := by
  have hy' := hp.1.trans hy
  have h₁ := div_nonneg_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (p.S_pos (zero_lt_one.trans hx.1)).le hv)
    (sub_nonpos.mpr hx.2.le)
  have h₂ := div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (p.S_pos (zero_lt_one.trans hy')).le hv) (sub_nonneg.mpr hy.le)
  rw [p.high_force_repr hp hx.1 hx.2.ne,p.high_force_repr hp hy' hy.ne',hf] at hg
  by_contra! hn
  obtain ⟨m,_,he,hi⟩ := p.PH.separated (p.PH_valid hp hu hl) hn
  have hh := p.high_slope_order hp (ε := 1) (m := m) hx hy
    (fun z hz => by rw [one_mul]; exact sub_pos.mpr (he z ⟨(above_one hy').trans hz.1,hz.2⟩))
    (fun z hz => by rw [one_mul]; exact sub_neg.mpr (hi z hz.1))
  rw [hf] at hh
  linarith only [hg,h₁,h₂,hh]

theorem PH_contact (hu : 0 ≤ p.U) (hl : p.L < 0) (hv : 0 ≤ p.V) (hγ : 0 ≤ p.γ)
    {x y : ℝ} (hx : x ∈ Ioo 1 p.K) (hy : p.K < y)
    (hf : p.F x ≤ p.F y) (hg : p.D x ≤ p.D y) :
    p.PH.Q (ZH y) < p.PH.Q (ZH x) ∧ ∀ z ∈ Ioc 1 x, 0 < p.PH.Q (ZH z) := by
  have hy' := hp.1.trans hy
  have ho := p.PH_outer hp hy
  have hi := p.PH_inner hp hx
  have h := p.PH_valid hp hu hl
  rcases le_or_gt 0 p.PH.d with hd | hd
  · obtain ⟨m,hm,he,hi'⟩ := p.PH.separated h hd
    exact ⟨(he _ ho).trans (hi' _ hi),fun z hz =>
      hm.trans (hi' _ (p.PH_inner hp ⟨hz.1,hz.2.trans_lt hx.2⟩))⟩
  have hm := p.PH.outer_Q h hd ho
  have hh : p.PH.Q (ZH y) < p.PH.Q (ZH x) := by
    by_contra! hn
    obtain ⟨h₁,h₂⟩ := p.PH.before h hd ho hi hn
    have he := p.high_slope_order hp (ε := -1) (m := p.PH.Q (ZH y)) hx hy
      (fun z hz => by rw [neg_one_mul,neg_pos]; exact sub_neg.mpr (h₁ z hz))
      (fun z hz => by rw [neg_one_mul,neg_neg_iff_pos]; exact sub_pos.mpr (h₂ z hz))
    have h₃ := div_nonpos_of_nonneg_of_nonpos (mul_nonneg (p.S_pos (zero_lt_one.trans hx.1)).le hv)
      (sub_nonpos.mpr hx.2.le)
    have h₄ := div_nonneg (mul_nonneg (p.S_pos (zero_lt_one.trans hy')).le hv) (sub_nonneg.mpr hy.le)
    rw [p.high_force_repr hp hx.1 hx.2.ne,p.high_force_repr hp hy' hy.ne'] at hg
    linarith only [hg,h₃,h₄,he,mul_le_mul_of_nonneg_left hf hm.le,mul_le_mul_of_nonneg_left hf hγ]
  exact ⟨hh,fun z hz => p.PH.persists h hd hi (ZH_decr.antitoneOn hz.1 hx.1 hz.2) (hm.trans hh)⟩

end

variable {p} {m x : ℝ}

theorem γ_large (hq : p.q < -1) : 0 < p.γ := by
  have h₁ : p.q < 0 := by linarith
  have h₂ : 1+p.q < 0 := by linarith
  have h₃ : 1+2*p.q < 0 := by linarith
  exact div_pos (mul_pos_of_neg_of_neg h₁ h₂) (sq_pos_of_neg h₃)

theorem Graph.High.large_attracts {g : Graph p m} (h : g.High x) (hc : g.capped)
    (hp : p.regular) (hq : p.q < -1) (hl : p.L < 0) (hu : 0 ≤ p.U) (hm : m ≤ p.K) :
    g.τ g.h < g.τ x := by
  have hQ : p.q < 0 := by linarith
  have hγ := γ_large hq
  have hv : 0 ≤ p.V := by
    rcases hm.lt_or_eq with hh | hh
    · exact (g.V_pos hp.1 hh h.stop.le).le
    rw [V,←hh,g.R_mark,neg_zero,zero_div]
  have hs (t : ℝ) (ht : 1 < t) (hn : t ≠ p.K) :
      p.slope t = p.γ+p.PH.Q (ZH t)-t^2/p.A t*(p.V*p.b p.K t) := by
    rw [←p.Td_high hp.1 ht hn]
    unfold slope Td B
    ring
  have hi (t : ℝ) (ht : t ∈ Ioo 1 p.K) : p.γ+p.PH.Q (ZH t) ≤ p.slope t := by
    rw [hs t ht.1 ht.2.ne]
    have hb := g.b_large_pos hc hQ (ht.2.trans h.stop).le ht.2.ne
    have hw := mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonneg_of_nonpos (sq_nonneg t) (p.A_middle ht).le) (mul_nonneg hv hb.le)
    linarith only [hw]
  have he (t : ℝ) (ht : t ∈ Ioo p.K g.h) : p.slope t ≤ p.γ+p.PH.Q (ZH t) := by
    rw [hs t (hp.1.trans ht.1) ht.1.ne']
    have hb := g.b_large_pos hc hQ ht.2.le ht.1.ne'
    have ha := p.A_high hp.1 ht.1
    exact sub_le_self _ (by positivity)
  have htest (y : ℝ) (hy : y ∈ Ioo p.K g.h) (z : ℝ) (hz : z ∈ Ioo x p.K)
      (hf : p.F z ≤ p.F y) (hg : p.D z ≤ p.D y) :
      p.slope y < p.slope z ∧ ∀ t ∈ Ioc x z, 0 < p.slope t := by
    have hz' : z ∈ Ioo 1 p.K := ⟨h.floor.trans_lt hz.1,hz.2⟩
    obtain ⟨h₁,h₂⟩ := p.PH_contact hp hu hl hv hγ.le hz' hy.1 hf hg
    refine ⟨((he y hy).trans_lt (add_lt_add_right h₁ p.γ)).trans_le (hi z hz'),?_⟩
    intro t ht
    have ht' := h.floor.trans_lt ht.1
    exact (add_pos hγ (h₂ t ⟨ht',ht.2⟩)).trans_le (hi t ⟨ht',ht.2.trans_lt hz.2⟩)
  rcases hm.lt_or_eq with hh | hh
  · exact h.restricted hp hh htest
  subst m
  have hv' : p.V = 0 := by rw [V,g.R_mark,neg_zero,zero_div]
  obtain ⟨z,hz,y,hy,hf,hg⟩ := h.force hp
  have h₀ := p.PH_necessary hp hu hl hv'.le ⟨h.floor.trans_lt hz.1,hz.2⟩ hy.1 hf hg
  have hk := hp.1
  have hh : p.ψ₁ p.K = p.K*(p.K-1)*p.PH.d := by
    dsimp [PH,b,ψ₁]
    field_simp [(sub_pos.mpr hk).ne']
    unfold k
    ring
  have hψ := hh.symm ▸ mul_neg_of_pos_of_neg (by positivity : 0 < p.K*(p.K-1)) h₀
  exact h.restricted_of_initial hp le_rfl (h.weak_start hp hv' hψ) htest

theorem Graph.all_inside (g : Graph p m) (hc : g.capped) (hp : p.regular)
    (hq : p.q < 0) (hl : p.L < -1/(4*(1+2*p.q)^2)) (hm : m ≤ p.K) : g.exponent < 0 := by
  rcases lt_or_gt_of_ne hp.2.2.2.1 with h | h
  swap
  · exact g.negative_inside hc hp h hq hl hm
  have hL := p.L_neg hp hl
  have h₁ := g.small_lower hp hq hL.le
  rcases le_or_gt 0 p.U with hu | hu
  · exact g.exponent_neg hp.1 (fun _ h => h.secondary hp hq hL.le h₁)
      (fun _ hh => hh.large_attracts hc hp h hL hu hm)
  obtain ⟨hh,_⟩ := g.high_only hp h₁ hu.le
  have hv : 0 ≤ p.V := by
    rcases hm.lt_or_eq with h₂ | h₂
    · exact (g.V_pos hp.1 h₂ hh.stop.le).le
    rw [V,←h₂,g.R_mark,neg_zero,zero_div]
  exact (g.all_reflected hp hq hl h₁ hm hu.le hv).elim

theorem upper_shape (hp : p.regular) (hq : p.q < 0) (hu : 0 ≤ p.U)
    (hv : p.V < 0) (hl : p.L < 0) (hd : p.PH.d < 0) :
    (∀ y, p.K < y → -p.q*y < p.k*p.K → p.γ < p.slope y) ∧
    (∀ x y, 1 < x → x < y → -p.q*y < p.k*p.K →
      (y < p.K ∨ p.K < x) → p.γ ≤ p.slope y → p.slope y < p.slope x) := by
  have hi := p.PH_valid hp hu hl
  have hk := zero_lt_one.trans hp.1
  have h₁ (x : ℝ) (hx : -p.q*x < p.k*p.K) : 0 < p.K+(-p.q)*(p.K-x) := by
    unfold k at hx
    linarith only [hx]
  constructor
  · intro y hy he
    have hz := p.PH_outer hp hy
    have ha := p.PH.outer_pos hi hd hz
    have hw : corrPole (p.K-1) p.K (-p.q) (p.K-y) < 0 :=
      div_neg_of_pos_of_neg (mul_pos (by linarith only [hp.1.trans hy]) (h₁ _ he))
        (Odd.pow_neg (by decide) (sub_neg.mpr hy))
    have hh : 0 < p.highCorr y := add_pos ha (mul_pos_of_neg_of_neg hv hw)
    rw [p.slope_high hp (hp.1.trans hy) hy.ne',lt_add_iff_pos_right]
    exact mul_pos (sq_pos_of_pos (zero_lt_one.trans hz.1)) hh
  intro x y hx hxy hy hr hs
  have hy' := hx.trans hxy
  have hn := hr.elim (fun h => (hxy.trans h).ne) (fun h => h.ne')
  have hn' := hr.elim (fun h => h.ne) (fun h => (h.trans hxy).ne')
  have hZ := ZH_decr hx hy' hxy
  have hz := zero_lt_one.trans (above_one hy')
  have hm := p.PH.A_incr hi.1 hd hZ (by
    rcases hr with h | h
    · exact .inr (p.PH_inner hp ⟨hy',h⟩)
    exact .inl (p.PH_outer hp h).2)
  have hs' := (mul_lt_mul_of_pos_left hxy (neg_pos.mpr hq)).trans hy
  have hpol := corrPole_decreases (sub_pos.mpr hp.1) hk (sub_lt_sub_left hxy p.K)
    (sub_lt_sub_left hx p.K) (hr.symm.imp sub_neg.mpr sub_pos.mpr) (h₁ _ hy) (h₁ _ hs')
  have hg : p.highCorr y < p.highCorr x := add_lt_add hm (mul_lt_mul_of_neg_left hpol hv)
  rw [p.slope_high hp hy' hn',le_add_iff_nonneg_right] at hs
  have hp' := nonneg_of_mul_nonneg_right hs (sq_pos_of_pos hz)
  rw [p.slope_high hp hy' hn',p.slope_high hp hx hn,add_lt_add_iff_left]
  exact (mul_le_mul_of_nonneg_right ((sq_le_sq₀ hz.le (hz.trans hZ).le).mpr hZ.le) hp').trans_lt
    (mul_lt_mul_of_pos_left hg (sq_pos_of_pos (hz.trans hZ)))

end FourCycles.DoubleParams
