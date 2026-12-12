module

public import FourCycles.DoubleExterior

@[expose] public section

/-!
# A negative inactive residue at positive index (§6.2)

In the two fractional linear coordinates the same smooth force
slope has the form z²(d/(z−α)−b(z+β)). At negative active
residue only heights following a force contact need the quarter
bound. This avoids solving for the critical point of the smooth term.
-/

noncomputable section

open Set

namespace FourCycles.DoubleParams

namespace Inactive

structure Profile where
  α : ℝ
  β : ℝ
  b : ℝ
  d : ℝ

namespace Profile

variable (p : Profile)

def A (z : ℝ) := p.d / (z - p.α) - p.b * (z + p.β)
def Q (z : ℝ) := z^2 * p.A z

theorem A_decr (hb : 0 < p.b) (hd : 0 < p.d) {x y : ℝ} (h : x < y)
    (ha : y < p.α ∨ p.α < x) : p.A y < p.A x := by
  have hh : 0 < (x-p.α)*(y-p.α) := by
    rcases ha with ha | ha
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr (h.trans ha)) (sub_neg.mpr ha)
    · exact mul_pos (sub_pos.mpr ha) (sub_pos.mpr (ha.trans h))
  have h₁ := left_ne_zero_of_mul hh.ne'
  have h₂ := right_ne_zero_of_mul hh.ne'
  rw [← sub_pos,show p.A x - p.A y = (y-x)*(p.d/((x-p.α)*(y-p.α))+p.b) by
    unfold A
    field_simp
    ring]
  exact mul_pos (sub_pos.mpr h) (add_pos (div_pos hd hh) hb)

theorem Q_decr {x y : ℝ} (hx : 0 < x) (h : x < y) (ha : p.A y < p.A x) (hy : p.A y ≤ 0) :
    p.Q y < p.Q x :=
  (mul_le_mul_of_nonpos_right (by nlinarith : x^2 ≤ y^2) hy).trans_lt
    (mul_lt_mul_of_pos_left ha (sq_pos_of_pos hx))

theorem Q_neg {x : ℝ} (hx : 0 < x) (hh : p.A x < 0) : p.Q x < 0 :=
  mul_neg_of_pos_of_neg (sq_pos_of_pos hx) hh

theorem A_neg {x : ℝ} (hh : p.Q x < 0) : p.A x < 0 :=
  neg_of_mul_neg_right hh (sq_nonneg x)

theorem below (hb : 0 < p.b) (hd : p.d ≤ 0) {x y : ℝ} (hx : 0 < x) (hx' : 0 < x + p.β)
    (ha : x < p.α) (hb' : p.α < y) : p.Q y < p.Q x ∧ p.Q y < 0 := by
  have hh := ha.trans hb'
  have h₁ := div_nonneg_of_nonpos hd (sub_neg.mpr ha).le
  have h₂ := div_nonpos_of_nonpos_of_nonneg hd (sub_pos.mpr hb').le
  have h₃ := mul_pos hb hx'
  have h₄ := mul_lt_mul_of_pos_left (show x+p.β<y+p.β by linarith) hb
  have hneg : p.A y < 0 := by unfold A; linarith
  have hlt : p.A y < p.A x := by unfold A; linarith
  exact ⟨p.Q_decr hx hh hlt hneg.le,p.Q_neg (hx.trans hh) hneg⟩

theorem exterior (hb : 0 < p.b) (hd : 0 < p.d) {x : ℝ} (hx : 0 < x) (hx' : 0 < x + p.β)
    (ha : x < p.α) : p.Q x < 0 :=
  p.Q_neg hx (sub_neg.mpr ((div_neg_of_pos_of_neg hd (sub_neg.mpr ha)).trans (mul_pos hb hx')))

/-- In the positive-d case, a contact must follow a strict
opposite ordering of the smooth slopes. It persists at every
greater pair of heights, independently. -/
theorem after (hb : 0 < p.b) {e i E I : ℝ → ℝ} {c a : ℝ}
    (hc : 0 < c) (hca : c < a)
    (he : ∀ t ∈ Ioc 0 c, 0 < e t ∧ 0 < e t + p.β ∧ e t < p.α)
    (hi : ∀ t ∈ Ioo 0 a, p.α < i t)
    (hE : StrictAntiOn e (Ioc 0 c)) (hI : StrictMonoOn i (Ioo 0 a))
    (hec : ContinuousOn E (Icc 0 c)) (hic : ContinuousOn I (Icc 0 c))
    (hed : ∀ t ∈ Ioo 0 c, HasDerivAt E (p.Q (e t)) t)
    (hid : ∀ t ∈ Ioo 0 c, HasDerivAt I (p.Q (i t)) t)
    (h₀ : I 0 = E 0) (h₁ : I c ≤ E c) :
    ∀ t ∈ Ico c a, p.Q (i t) < p.Q (e c) ∧ p.Q (i t) < 0 := by
  have he' := he c ⟨hc,le_rfl⟩
  intro t ht
  have ht' : t ∈ Ioo 0 a := ⟨hc.trans_le ht.1,ht.2⟩
  rcases le_or_gt p.d 0 with hd | hd
  · exact p.below hb hd he'.1 he'.2.1 he'.2.2 (hi t ht')
  obtain ⟨s,hs,hs'⟩ : ∃ s ∈ Ioo 0 c, p.Q (i s) ≤ p.Q (e s) := by
    by_contra! hn
    have hm : StrictMonoOn (I-E) (Icc 0 c) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hic.sub hec)
      rw [interior_Icc]
      intro t ht
      change 0 < deriv (I-E) t
      rw [((hid t ht).sub (hed t ht)).deriv,sub_pos]
      exact hn t ht
    have h := hm ⟨le_rfl,hc.le⟩ ⟨hc.le,le_rfl⟩ hc
    change I 0 - E 0 < I c - E c at h
    linarith only [h₀,h₁,h]
  have hsc : s ∈ Ioc 0 c := ⟨hs.1,hs.2.le⟩
  have hsa : s ∈ Ioo 0 a := ⟨hs.1,hs.2.trans hca⟩
  have hx := he s hsc
  have hn := p.exterior hb hd hx.1 hx.2.1 hx.2.2
  have hes := hE hsc ⟨hc,le_rfl⟩ hs.2
  have his := hI hsa ht' (hs.2.trans_le ht.1)
  have h₁ := p.A_decr hb hd hes (Or.inl hx.2.2)
  have h₂ := p.A_decr hb hd his (Or.inr (hi s hsa))
  have h₃ := p.Q_decr he'.1 hes h₁ (p.A_neg hn).le
  have h₄ := p.Q_decr (hx.1.trans (hx.2.2.trans (hi s hsa))) his h₂
    (h₂.trans (p.A_neg (hs'.trans_lt hn))).le
  exact ⟨h₄.trans (hs'.trans_lt h₃),h₄.trans (hs'.trans_lt hn)⟩

end Profile
end Inactive

variable (p : DoubleParams)

def T (r t y : ℝ) := p.S y * (p.L / p.k - t/(y-r))
def Td (r t y : ℝ) := -y^2 / p.A y * (p.L + t*p.b r y)
def ZL (y : ℝ) := y/(p.K-y)
def ZH (y : ℝ) := y/(y-1)

def PL : Inactive.Profile :=
  ⟨1/(p.K-1),1/(p.K-1)+(1+p.k),-p.V/(p.K-1),p.K*(p.L+p.V*p.b p.K 1)/(p.K-1)⟩

def PH : Inactive.Profile :=
  ⟨p.K/(p.K-1),p.K/(p.K-1)-(1+p.k),-p.U/(p.K-1),(p.L+p.U*p.b 1 p.K)/(p.K-1)⟩

theorem T_deriv (hp : p.regular) {r t y : ℝ} (hy : 0 < y) (hn : y ≠ r) (ha : p.A y ≠ 0) :
    HasDerivAt (p.T r t) (-p.Fd y * p.Td r t y) y := by
  have hk : p.k ≠ 0 := sub_ne_zero.mpr hp.2.2.1.symm
  have h := (hasDerivAt_const y t).div ((hasDerivAt_id' y).sub_const r) (sub_ne_zero.mpr hn)
  refine ((p.S_deriv hy).mul (h.const_sub (p.L / p.k))).congr_deriv ?_
  dsimp [Fd,Td,b]
  field_simp
  unfold k
  ring

theorem T_cont {r t y : ℝ} (hy : 0 < y) (hn : y ≠ r) : ContinuousAt (p.T r t) y :=
  (p.S_deriv hy).continuousAt.mul (continuousAt_const.sub
    (continuousAt_const.div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hn)))

theorem ZL_eq (hk : 1 < p.K) {y : ℝ} (h : y < p.K) :
    p.ZL y - p.PL.α = p.K*(y-1)/((p.K-y)*(p.K-1)) := by
  unfold ZL PL
  dsimp
  field_simp [(sub_pos.mpr h).ne',(sub_pos.mpr hk).ne']
  ring

theorem ZH_eq (hk : 1 < p.K) {y : ℝ} (h : 1 < y) :
    ZH y - p.PH.α = (p.K-y)/((y-1)*(p.K-1)) := by
  unfold ZH PH
  dsimp
  field_simp [(sub_pos.mpr h).ne',(sub_pos.mpr hk).ne']
  ring

theorem Td_low (hk : 1 < p.K) {y : ℝ} (h : y < p.K) (h' : y ≠ 1) :
    p.Td p.K p.V y = p.PL.Q (p.ZL y) := by
  rw [Inactive.Profile.Q,Inactive.Profile.A,p.ZL_eq hk h]
  dsimp [Td,PL,b,A,ZL]
  field_simp [(sub_pos.mpr h).ne',(sub_neg.mpr h).ne,
    (sub_pos.mpr hk).ne',(sub_neg.mpr hk).ne]
  unfold k
  ring

theorem Td_high (hk : 1 < p.K) {y : ℝ} (h : 1 < y) (h' : y ≠ p.K) :
    p.Td 1 p.U y = p.PH.Q (ZH y) := by
  rw [Inactive.Profile.Q,Inactive.Profile.A,p.ZH_eq hk h]
  dsimp [Td,PH,b,A,ZH]
  field_simp [(sub_pos.mpr h).ne',(sub_pos.mpr hk).ne',h'.symm]
  unfold k
  ring

theorem ZL_incr (hk : 1 < p.K) : StrictMonoOn p.ZL (Iio p.K) := by
  intro x hx y hy hxy
  apply (div_lt_div_iff₀ (sub_pos.mpr hx) (sub_pos.mpr hy)).mpr
  nlinarith only [mul_pos (zero_lt_one.trans hk) (sub_pos.mpr hxy)]

theorem ZH_decr : StrictAntiOn ZH (Ioi 1) := by
  intro x hx y hy hxy
  apply (div_lt_div_iff₀ (sub_pos.mpr hy) (sub_pos.mpr hx)).mpr
  nlinarith only [hxy]

theorem Zpos (hk : 1 < p.K) (hq : 0 < p.q) (hQ : p.q < 1) :
    (∀ y ∈ Ioo 0 1, 0 < p.ZL y ∧ 0 < p.ZL y + p.PL.β ∧ p.ZL y < p.PL.α) ∧
    (∀ y ∈ Ioi p.K, 0 < ZH y ∧ 0 < ZH y + p.PH.β ∧ ZH y < p.PH.α) := by
  have hr : 0 < p.k := sub_pos.mpr hQ
  constructor
  · intro y hy
    have hp : 0 < p.ZL y := div_pos hy.1 (sub_pos.mpr (hy.2.trans hk))
    have hh : 0 < p.PL.β := by dsimp [PL]; positivity
    exact ⟨hp,add_pos hp hh,p.ZL_incr hk (hy.2.trans hk) hk hy.2⟩
  · intro y hy
    have h (z : ℝ) (hz : 1 < z) : 1 < ZH z := by
      exact (lt_div_iff₀ (sub_pos.mpr hz)).mpr (by linarith)
    have h₁ := h y (hk.trans hy)
    have h₂ := h p.K hk
    have hh : 0 < ZH y + p.PH.β := by
      change 0 < ZH y + (ZH p.K - (1 + (1 - p.q)))
      linarith
    exact ⟨zero_lt_one.trans h₁,hh,ZH_decr hk (hk.trans hy) hy⟩

namespace Graph.Track

variable {p} {m ε r x y : ℝ} {g : Graph p m} (v : g.Track ε r x y)

theorem incr (hf : ∀ y' ∈ Ioo x y, ε * p.A y' < 0) : StrictMonoOn v.u (Icc 0 v.h) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) v.uc
  rw [interior_Icc]
  intro t ht
  rw [(v.ud t ht).deriv]
  have hy := g.lp.trans (v.interior ht).1
  rcases mul_neg_iff.mp (hf _ (v.in_pair ht)) with h | h
  · exact div_pos_of_neg_of_neg (neg_neg_of_pos h.1) (p.Fd_neg hy h.2)
  · exact div_pos (neg_pos.mpr h.1) (p.Fd_pos hy h.2)

theorem decr (hf : ∀ y' ∈ Ioo x y, 0 < ε * p.A y') : StrictAntiOn v.u (Icc 0 v.h) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) v.uc
  rw [interior_Icc]
  intro t ht
  rw [(v.ud t ht).deriv]
  have hy := g.lp.trans (v.interior ht).1
  rcases mul_pos_iff.mp (hf _ (v.in_pair ht)) with h | h
  · exact div_neg_of_neg_of_pos (neg_neg_of_pos h.1) (p.Fd_pos hy h.2)
  · exact div_neg_of_pos_of_neg (neg_pos.mpr h.1) (p.Fd_neg hy h.2)

def rem (s b t : ℝ) := ε * p.T s b (v.u t)

theorem rem_cont {s b c : ℝ} (hr : r ≠ s) (hn : ∀ t ∈ Ioo x y, t ≠ s) (hh : c < v.h) :
    ContinuousOn (v.rem s b) (Icc 0 c) := by
  intro t ht
  have h : t ∈ Icc 0 v.h := ⟨ht.1,ht.2.trans hh.le⟩
  have ht' : v.u t ≠ s := by
    rcases ht.1.eq_or_lt with h | h
    · rw [← h,v.initial]; exact hr
    · exact hn _ (v.in_pair ⟨h,ht.2.trans_lt hh⟩)
  have hc := (p.T_cont (t := b) (g.lp.trans_le (v.in_graph h).1) ht').comp_continuousWithinAt
    (v.uc.mono (Icc_subset_Icc_right hh.le) t ht)
  exact continuousWithinAt_const.mul hc

theorem rem_deriv (hp : p.regular) (hs : ε^2 = 1) {s b t : ℝ} (ht : t ∈ Ioo 0 v.h)
    (hn : v.u t ≠ s) : HasDerivAt (v.rem s b) (p.Td s b (v.u t)) t := by
  have h := p.T_deriv hp (t := b) (g.lp.trans (v.interior ht).1) hn (v.away t ht)
  refine ((h.comp t (v.ud t ht)).const_mul ε).congr_deriv ?_
  field_simp [v.Fd_ne ht]
  rw [hs,one_mul]

end Graph.Track

/-- Common algebraic form of the smooth and polar terms. -/
structure Inactive.Case where
  P : Inactive.Profile
  Z : ℝ → ℝ
  r : ℝ
  s : ℝ
  a : ℝ
  b : ℝ
  ε : ℝ
  hs : ε ^ 2 = 1
  hr : r ≠ s
  pp : 0 < P.b
  rp : 0 < r
  force_eq : ∀ u, 0 < u → p.A u ≠ 0 →
    p.D u = -p.γ * p.F u + p.T s b u - p.S u * a / (u-r)
  slope_eq : ∀ u, p.slope u = p.γ + p.Td s b u - u^2 / p.A u * (a * p.b r u)

namespace Inactive.Case

variable {p} (P : Inactive.Case p)

def low (hp : p.regular) (hv : p.V < 0) : Inactive.Case p where
  P := p.PL
  Z := p.ZL
  r := 1
  s := p.K
  a := p.U
  b := p.V
  ε := 1
  hs := by norm_num
  hr := hp.1.ne
  pp := div_pos (neg_pos.mpr hv) (sub_pos.mpr hp.1)
  rp := zero_lt_one
  force_eq u hu hn := by
    rw [p.D_eq hp hu.ne' (p.away hn).1 (p.away hn).2, T]
    ring
  slope_eq u := by unfold slope Td B; ring

def high (hp : p.regular) (hu : p.U < 0) : Inactive.Case p where
  P := p.PH
  Z := ZH
  r := p.K
  s := 1
  a := p.V
  b := p.U
  ε := -1
  hs := by norm_num
  hr := hp.1.ne'
  pp := div_pos (neg_pos.mpr hu) (sub_pos.mpr hp.1)
  rp := zero_lt_one.trans hp.1
  force_eq u hu hn := by
    rw [p.D_eq hp hu.ne' (p.away hn).1 (p.away hn).2, T]
    ring
  slope_eq u := by unfold slope Td B; ring

structure Outer (u : ℝ) : Prop where
  away : u ≠ P.s
  pole : P.ε * (u-P.r) < 0
  sign : 0 < p.A u
  eq : p.Td P.s P.b u = P.P.Q (P.Z u)
  order : 0 < P.Z u ∧ 0 < P.Z u + P.P.β ∧ P.Z u < P.P.α

structure Inner (u : ℝ) : Prop where
  away : u ≠ P.s
  pole : 0 < P.ε * (u-P.r)
  sign : p.A u < 0
  eq : p.Td P.s P.b u = P.P.Q (P.Z u)
  order : P.P.α < P.Z u

end Inactive.Case

namespace Inactive.Case

variable {p} (P : Inactive.Case p)

theorem low_outer (hp : p.regular) (hv : p.V < 0) (hq : 0 < p.q) (hQ : p.q < 1)
    {u : ℝ} (h : u ∈ Ioo 0 1) : (low hp hv).Outer u :=
  ⟨(h.2.trans hp.1).ne,by simpa [low] using h.2,p.A_low hp.1 h.2,
    p.Td_low hp.1 (h.2.trans hp.1) h.2.ne,(p.Zpos hp.1 hq hQ).1 _ h⟩

theorem low_inner (hp : p.regular) (hv : p.V < 0) {u : ℝ} (h : u ∈ Ioo 1 p.K) :
    (low hp hv).Inner u :=
  ⟨h.2.ne,by simpa [low] using h.1,p.A_middle h,p.Td_low hp.1 h.2 h.1.ne',
    p.ZL_incr hp.1 hp.1 h.2 h.1⟩

theorem high_outer (hp : p.regular) (hu : p.U < 0) (hq : 0 < p.q) (hQ : p.q < 1)
    {u : ℝ} (h : p.K < u) : (high hp hu).Outer u :=
  ⟨(hp.1.trans h).ne',by simpa [high] using h,p.A_high hp.1 h,
    p.Td_high hp.1 (hp.1.trans h) h.ne',(p.Zpos hp.1 hq hQ).2 _ h⟩

theorem high_inner (hp : p.regular) (hu : p.U < 0) {u : ℝ} (h : u ∈ Ioo 1 p.K) :
    (high hp hu).Inner u :=
  ⟨h.1.ne',by simpa [high] using h.2,p.A_middle h,p.Td_high hp.1 h.1 h.2.ne,
    ZH_decr h.1 hp.1 h.2⟩

/-- At equal primitive and force, cancellation leaves only the
two polar terms. The coefficient of the active residue is positive. -/
theorem rem_gap {z u : ℝ} (hz : 0 < z) (hu : 0 < u)
    (he : P.Outer z) (hi : P.Inner u) (hf : p.F u = p.F z) (hd : p.D u = p.D z) :
    ∃ c : ℝ, 0 < c ∧ P.ε * p.T P.s P.b u - P.ε * p.T P.s P.b z = c * P.a := by
  rw [P.force_eq u hu hi.sign.ne,P.force_eq z hz he.sign.ne',hf] at hd
  let c := P.ε / (u-P.r) * p.S u - P.ε / (z-P.r) * p.S z
  have h₁ := div_pos_iff.mpr (mul_pos_iff.mp hi.pole)
  have h₂ := div_neg_iff.mpr (mul_neg_iff.mp he.pole)
  refine ⟨c,sub_pos.mpr ((mul_neg_of_neg_of_pos h₂ (p.S_pos hz)).trans (mul_pos h₁ (p.S_pos hu))),?_⟩
  unfold c
  linear_combination P.ε * hd

theorem inner_slope {u : ℝ} (hq : 0 < p.q) (hQ : p.q < 1) (ha : P.a < 0)
    (hu : 0 < u) (h : P.Inner u) : p.slope u < p.γ + P.P.Q (P.Z u) := by
  rw [P.slope_eq,h.eq,sub_lt_self_iff]
  exact mul_pos_of_neg_of_neg (div_neg_of_pos_of_neg (sq_pos_of_pos hu) h.sign)
    (mul_neg_of_neg_of_pos ha (p.b_pos hq hQ hu P.rp (sub_ne_zero.mp (right_ne_zero_of_mul h.pole.ne'))))

theorem outer_slope {u : ℝ} (hq : 0 < p.q) (hQ : p.q < 1) (ha : P.a < 0)
    (hu : 0 < u) (h : P.Outer u) : p.γ + P.P.Q (P.Z u) < p.slope u := by
  rw [P.slope_eq,h.eq]
  have hh := mul_neg_of_pos_of_neg (div_pos (sq_pos_of_pos hu) h.sign)
    (mul_neg_of_neg_of_pos ha (p.b_pos hq hQ hu P.rp (sub_ne_zero.mp (right_ne_zero_of_mul h.pole.ne))))
  linarith only [hh]

end Inactive.Case

end FourCycles.DoubleParams
