module

public import FourCycles.LowIndex

@[expose] public section

/-!
# Low indices with opposite corrected roots

Both radius ranges of Lemma 7.8 now apply. Under the negative
angular discriminant a low-index source has at most one cycle.
The final theorem lists remaining cases for a nonsingleton nest.
-/

namespace FourCycles.One
open Set Saddle Excursion
noncomputable section
variable {p : Params} {b : Positive.Profile}

def dividedGap (p : Params) (l n : ℝ) := -p.θ+p.β*D p l n+p.α*T p l n

theorem Pair.gap {l n : ℝ} (h : Pair p l n) (hp : p.saddleRange)
    (hq : 0 < p.q) (hk : 0 < p.k) :
    W p n-W p l = (S p n-S p l)*dividedGap p l n := by
  have hs : S p l < S p n := Real.rpow_lt_rpow h.pos.le (h.lower.trans h.upper) hk
  have hS := sub_pos.mpr hs
  have hq' : 1+p.q ≠ 0 := by linarith
  rw [force_regular p hp.1 hp.2.1 hp.2.2.1 hq' hp.2.2.2 h.high h.upper.ne',
    force_regular p hp.1 hp.2.1 hp.2.2.1 hq' hp.2.2.2 h.pos h.lower.ne,
    h.values (by linarith)]
  unfold dividedGap D T
  field_simp
  ring

theorem beta_pos (h : Positive.Represents p b) (hb : 1 < b.S) : 0 < p.β := by
  have he := h.correction_eq (-1)
  have ha := h.A ▸ b.A_pos
  have hv := mul_pos (mul_pos b.u_pos (show 0 < 1+b.ρ by linarith [b.ρ_pos])) (sub_pos.mpr hb)
  apply pos_of_mul_pos_right _ (show 0 ≤ 1+p.A by linarith)
  unfold Positive.correction at he
  linarith only [he,hv]

def gapIncreasing (p : Params) : Prop :=
  ∀ {l n L N : ℝ}, Pair p l n → Pair p L N → L < l → n < N →
    0 ≤ dividedGap p l n → 0 < dividedGap p L N

theorem low_increasing (hp : p.saddleRange) (h : Positive.Represents p b)
    (hd : 0 < b.d) (hS : 1 < b.S) (hq : p.q ≤ 1/3) (hA : 2 ≤ p.A) : gapIncreasing p := by
  have hq' := h.q ▸ b.q_pos
  have hk : 0 < p.k := sub_pos.mpr (h.q ▸ b.q_lt)
  have hm : 2 ≤ SinhPair.m p := by rw [SinhPair.m,le_div_iff₀ hq',Params.k]; linarith
  have hθ : 0 < -p.θ := h.u_eq ▸ b.u_pos
  have hβ := beta_pos h hS
  have hα := shift_residue h hd
  intro l n L N v u hl hn he
  obtain ⟨hT,hT'⟩ := SinhPair.T_order hp hq' hk hm hA u v hl hn
  rcases SinhPair.D_order hp hq' hk hm hA u v hl hn with hD | hD
  · unfold dividedGap at he ⊢
    linarith only [mul_le_mul_of_nonneg_left hD hβ.le,mul_lt_mul_of_neg_left hT' hα,he]
  rw [div_le_div_iff₀ (hT.trans hT') hT] at hD
  apply pos_of_mul_pos_left _ (hT.trans hT').le
  unfold dividedGap at he ⊢
  linarith only [mul_le_mul_of_nonneg_left hD hβ.le,mul_nonneg he hT.le,
    mul_lt_mul_of_pos_left hT' hθ]

theorem force_increasing (hp : p.saddleRange) (h : Positive.Represents p b) (hi : gapIncreasing p)
    (z : Flights p) {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y ≤ min z.i.h z.e.h)
    (he : W p (z.l x) ≤ W p (z.n x)) : W p (z.l y) < W p (z.n y) := by
  have hq := h.q ▸ b.q_pos
  have hk : 0 < p.k := sub_pos.mpr (h.q ▸ b.q_lt)
  have hi' := hy.trans (min_le_left _ _)
  have he' := hy.trans (min_le_right _ _)
  have ht {t : ℝ} (ht : t ∈ Ioc 0 y) : Pair p (z.l t) (z.n t) := by
    obtain ⟨hl,hlA,hlh⟩ := z.left t ⟨ht.1,ht.2.trans hi'⟩
    obtain ⟨hAn,hnh⟩ := z.right t ⟨ht.1,ht.2.trans he'⟩
    exact ⟨hl,hlA,hAn,hlh.trans hnh.symm⟩
  have hs {l n : ℝ} (hr : Pair p l n) : 0 < S p n-S p l :=
    sub_pos.mpr (Real.rpow_lt_rpow hr.pos.le (hr.lower.trans hr.upper) hk)
  have v := ht ⟨hx,hxy.le⟩
  have u := ht ⟨hx.trans hxy,le_rfl⟩
  let a := (Positive.Flights.of_saddle z).wings h
  have hh := sub_nonneg.mpr he
  rw [v.gap hp hq hk] at hh
  apply sub_pos.mp
  rw [u.gap hp hq hk]
  exact mul_pos (hs u) (hi v u (a.l_dec hx hxy hi') (a.r_inc hx hxy he')
    (nonneg_of_mul_nonneg_right hh (hs v)))

theorem gap_duration (hp : p.saddleRange) (h : Positive.Represents p b)
    (hd : 0 < b.d) (hi : gapIncreasing p) (hF : F p p.A ≤ 0) (z : Flights p) :
    z.e.duration < z.i.duration := by
  obtain ⟨c,hc,he⟩ := z.common.symm.equal_force
  change W p (z.l c) = W p (z.n c) at he
  let sw : z.i.Switch z.e := ⟨c,hc.1,hc.2.trans_le (min_le_left _ _),hc.2.trans_le (min_le_right _ _),
    fun x hx => lt_of_not_ge (fun ho => he.not_lt (force_increasing hp h hi z hx.1 hx.2 hc.2.le ho)),
    fun x hx => force_increasing hp h hi z hc.1 hx.1 hx.2 he.le⟩
  apply sw.dilation z.common.symm
  intro x y h₁ h₂ h₃
  have hx : x ∈ Ioc 0 z.i.h := ⟨hc.1.trans h₁,h₂.le.trans h₃⟩
  have hy : y ∈ Ioc 0 z.i.h := ⟨hx.1.trans h₂,h₃⟩
  have hh := flight_ratio h hp hF hd z hx hy h₂
  have hpos := z.restoring_left (shift_residue h hd).le x hx
  change W p (z.l y)/(y-c) < W p (z.l x)/(x-c)
  rw [div_lt_div_iff₀ (sub_pos.mpr (h₁.trans h₂)) (sub_pos.mpr h₁)]
  change W p (z.l y)/y < W p (z.l x)/x at hh
  rw [div_lt_div_iff₀ hy.1 hx.1] at hh
  apply lt_of_mul_lt_mul_right _ hx.1.le
  linarith only [mul_lt_mul_of_pos_right hh (sub_pos.mpr h₁),
    mul_pos hpos (mul_pos hc.1 (sub_pos.mpr h₂))]

theorem low_unique (hp : p.saddleRange) (h : Positive.Represents p b) (hd : 0 < b.d)
    (hq : p.q ≤ 1/3) (hh : p.k/(1+p.q) ≤ p.A ∨ p.γ ≤ 6*b.u*p.q)
    {m : Plane} (hr : RegularNest p m) : (p.field.nest m).Subsingleton := by
  rcases le_or_gt p.A (index p) with hA | hA
  · exact low_shift_unique h hp hd hq hA hh hr
  rcases le_or_gt b.S 1 with hS | hS
  · exact (Positive.Side.of_regular hr).unique_of_criterion h hd
      (b.criterion_of_le ((sub_nonpos.mpr hS).trans hd.le))
  have hq' := h.q ▸ b.q_pos
  have hk : 0 < p.k := sub_pos.mpr (h.q ▸ b.q_lt)
  have hm : 2 ≤ index p := by rw [index,le_div_iff₀ hq',Params.k]; linarith
  have hA' : p.k/(1+p.q) ≤ p.A := (div_le_div_of_nonneg_left hk.le hq' (by linarith)).trans hA.le
  exact hr.of_duration (.inr (gap_duration hp h hd (low_increasing hp h hd hS hq (hm.trans hA.le))
    (initial_nonpos hp hq' hk hA')))

theorem remaining (hp : p.saddleRange) (hc : 1+4*p.k*p.C < 0)
    {m : Plane} (hr : RegularNest p m) (hn : ¬ (p.field.nest m).Subsingleton) :
    ∃ b : Positive.Profile, Positive.Represents p b ∧ b.cutoff^2 < b.S ∧
      (0 < b.d → 1/3 < p.q ∧ ¬ b.criterion) := by
  obtain ⟨b,h,hcut,hc'⟩ := Positive.remaining hp hc hr hn
  refine ⟨b,h,hcut,fun hd => ⟨?_,hc' hd⟩⟩
  by_contra! hq
  exact hn (low_unique hp h hd hq (.inr (gamma_bound h hp hc)) hr)

end
end FourCycles.One
