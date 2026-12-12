module

public import FourCycles.SmallDeformation
public import FourCycles.UpperNegative

@[expose] public section

/-! # The mixed-residue upper pair for a small negative index (§6) -/

open Set
noncomputable section
namespace FourCycles.DoubleParams

variable {p : DoubleParams} {m x y : ℝ}

theorem Graph.small_sink_required (g : Graph p m) (hc : g.capped) (z : p.SmallRegion)
    (hm : p.K < m) (hu : 0 < p.U) : p.V < 0 ∧ p.PH.d < 0 ∧ -p.V < p.U := by
  have hp := z.hp
  have hq := z.hQ.trans zero_lt_one
  have hk : 1 < p.k := by unfold k; linarith only [z.hQ]
  have hk' := zero_lt_one.trans hk
  have hK := hp.1
  have hK' := zero_lt_one.trans hK
  obtain ⟨c,h⟩ := g.high_active hK hm
  have hv := g.V_neg hK (h.bot.trans_lt h.start).le hm
  obtain ⟨x,hx,y,hy,hF,hD⟩ := h.force hp
  have hx' : x ∈ Ioo 1 p.K := ⟨h.floor.trans_lt hx.1,hx.2⟩
  have hx₀ := zero_lt_one.trans hx'.1
  have hs : p.S x < p.S y := Real.rpow_lt_rpow hx₀.le (hx.2.trans hy.1) hk'
  have he := p.mean_gap hp hq hx₀ (hx.2.trans hy.1)
    (p.A_middle hx').ne (p.A_high hK hy.1).ne' hF
  have hi := nonpos_of_mul_nonpos_right
    (he ▸ mul_nonpos_of_nonneg_of_nonpos hk'.le (sub_nonpos.mpr hD)) (sub_pos.mpr hs)
  have hm := (p.poleHigh hp z.hq hx' hy.1).lower hp hq hF
  have ha := p.pole_active hq hx₀ ⟨hx.2,hy.1⟩
  have hh := (mul_lt_mul_of_pos_left hy.2 (neg_pos.mpr z.hQ)).trans (hc z.hQ)
  have h₁ : -p.k/(y-p.K) < p.q/p.K := by
    apply (div_lt_div_iff₀ (sub_pos.mpr hy.1) hK').mpr
    linarith only [hh,mul_lt_mul_of_pos_right hk hK']
  have h₂ : p.q/p.K < p.b 1 p.K := by
    apply (div_lt_div_iff₀ hK' (sq_pos_of_pos (sub_pos.mpr hK))).mpr
    unfold k
    linarith only [mul_pos (show 0 < 1+p.q by linarith only [z.hq]) hK',z.hQ]
  have hn := div_neg_of_neg_of_pos z.hQ hK'
  have hd := mul_lt_mul_of_neg_left (ha.trans h₁) hv
  have h₃ := mul_lt_mul_of_pos_left hm hu
  have h₄ := mul_lt_mul_of_pos_left h₂ hu
  refine ⟨hv,div_neg_of_neg_of_pos ?_ (sub_pos.mpr hK),?_⟩
  · linarith only [hd,h₃,hi,mul_pos_of_neg_of_neg hv hn]
  by_contra! hle
  linarith only [hd,h₃,h₄,hi,z.hL,mul_le_mul_of_nonpos_right hle hn.le]

namespace SmallRegion
variable (z : p.SmallRegion)
include z

theorem low_secondary (hu : -p.V < p.U) (hv : p.V < 0) (hx : x ∈ Ioo 0 1) :
    p.slope x < 1/4 := by
  have hy := hx.2.trans z.hp.1
  have hk : 0 < p.k := sub_pos.mpr (z.hQ.trans zero_lt_one)
  have he (r : ℝ) (h : x < r) : p.b r x=x/(r-x)^2+p.k/(r-x) := by
    unfold b k
    field_simp [(sub_pos.mpr h).ne',(sub_neg.mpr h).ne]
    ring
  have h : p.b p.K x ≤ p.b 1 x := by
    rw [he _ hy,he _ hx.2]
    have hf := hx.1
    have hd := hx.2
    have hr := z.hp.1
    gcongr
  have hb : 0 < p.B x := by
    unfold B
    linarith only [mul_lt_mul_of_pos_right hu (p.b_below_pos (z.hQ.trans zero_lt_one) hx.1 hx.2),
      mul_le_mul_of_nonpos_left h hv.le,z.hL]
  exact (p.slope_lt hx.1 (mul_pos (p.A_low z.hp.1 hx.2) hb)).trans (p.gamma_lt z.hp)

theorem high_edge (hu : -p.V < p.U) (hv : p.V < 0) (hx : x ∈ Ioo 1 p.K)
    (hw : 2*p.PH.α ≤ ZH x) : p.γ < p.slope x := by
  have hk := z.hp.1
  have h₁ := sub_pos.mpr hx.1
  have h₂ := sub_pos.mpr hx.2
  have h₃ := zero_lt_one.trans hx.1
  have h₄ := sub_pos.mpr hk
  have he : (1+p.K)*x ≤ 2*p.K := by
    change 2*(p.K/(p.K-1)) ≤ x/(x-1) at hw
    rw [←mul_div_assoc,div_le_div_iff₀ h₄ h₁] at hw
    linarith only [hw]
  have h : p.b p.K x ≤ p.b 1 x := by
    have hp : 0 < 2-p.k := by unfold k; linarith only [z.hq]
    apply (div_le_div_iff₀ (sq_pos_of_ne_zero (sub_neg.mpr hx.2).ne) (sq_pos_of_pos h₁)).mpr
    have hh : 0 ≤ x*(p.K+1-2*x)-p.k*(x-1)*(p.K-x) := by
      linarith only [he,mul_pos (mul_pos hp h₁) h₂]
    unfold k at hh ⊢
    linarith only [mul_nonneg h₄.le hh]
  have hb : 0 < p.B x := by
    unfold B
    linarith only [mul_lt_mul_of_pos_right hu (p.b_below_pos (z.hQ.trans zero_lt_one) h₃ hx.2),
      mul_le_mul_of_nonneg_left h ((neg_pos.mpr hv).trans hu).le,z.hL]
  exact p.slope_gt h₃ (mul_neg_of_neg_of_pos (p.A_middle hx) hb)

theorem high_formula (hx : 1 < x) (hx' : x ≠ p.K) :
    (p.K-1)*(p.slope x-p.γ) =
      (ZH x)^2/(ZH x-p.PH.α)*(p.L+p.U*p.b 1 p.K+p.V*p.b p.K x) +
      p.U*((ZH x)^2*(ZH x+p.PH.β)) := by
  rw [p.ZH_eq z.hp.1 hx]
  have hk := z.hp.1
  unfold slope B b A ZH PH
  dsimp
  field_simp [(sub_pos.mpr hx).ne',(sub_pos.mpr hk).ne',sub_ne_zero.mpr hx',sub_ne_zero.mpr hx'.symm]
  unfold k
  ring

theorem high_cubic {a b : ℝ} (ha : 1 < a) (hb : a < b) :
    a^2*(a+p.PH.β) < b^2*(b+p.PH.β) := by
  have h : -(3/2) < p.PH.β := by
    have hα : 1 < p.K/(p.K-1) := (one_lt_div (sub_pos.mpr z.hp.1)).mpr (by linarith)
    change -(3/2) < p.K/(p.K-1)-(1+p.k)
    unfold k
    linarith only [hα,z.hq]
  have ha' : 0 < a := zero_lt_one.trans ha
  have hb' : 0 < b := ha'.trans hb
  have hh : 0 < a^2+b^2+a*b+p.PH.β*(a+b) := by
    linarith only [mul_pos (sub_pos.mpr ha) ha', mul_pos (sub_pos.mpr (ha.trans hb)) hb',
      mul_pos (sub_pos.mpr ha) hb',mul_pos (sub_pos.mpr (ha.trans hb)) ha',
      mul_lt_mul_of_pos_right h (add_pos ha' hb')]
  linarith only [mul_pos (sub_pos.mpr hb) hh]

omit z in
theorem divided_decr {a b r : ℝ} (ha : 0<a) (hb : a<b) (hc : b ≤ 2*r)
    (hq : b<r ∨ r<a) : b^2/(b-r) < a^2/(a-r) := by
  have hp : 0 < (a-r)*(b-r) := hq.elim
    (fun h => mul_pos_of_neg_of_neg (sub_neg.mpr (hb.trans h)) (sub_neg.mpr h))
    (fun h => mul_pos (sub_pos.mpr h) (sub_pos.mpr (h.trans hb)))
  have he : a^2/(a-r)-b^2/(b-r) = (b-a)*(r*(a+b)-a*b)/((a-r)*(b-r)) := by
    field_simp [left_ne_zero_of_mul hp.ne',right_ne_zero_of_mul hp.ne']
    ring
  have hd : 0 < r*(a+b)-a*b := by
    linarith only [mul_nonneg ha.le (sub_nonneg.mpr hc),
      mul_pos (ha.trans hb) (sub_pos.mpr (hb.trans_le hc))]
  rw [←sub_pos,he]
  exact div_pos (mul_pos (sub_pos.mpr hb) hd) hp

theorem high_early (hu : 0 < p.U) (hv : p.V < 0) (hd : p.PH.d < 0)
    (hx : 1 < x) (hxy : x < y) (hc : -p.q*y < p.k*p.K)
    (h : p.K < x ∨ (y < p.K ∧ ZH x ≤ 2*p.PH.α)) : p.slope y < p.slope x := by
  have hz := ZH_decr hx (hx.trans hxy) hxy
  have ha : 1 < ZH y := above_one (hx.trans hxy)
  have ha' := zero_lt_one.trans ha
  have hb := z.high_cubic ha hz
  have hk := sub_pos.mpr z.hp.1
  have hM : p.L+p.U*p.b 1 p.K < 0 := (div_neg_iff.mp hd).resolve_left (fun h => hk.not_gt h.2) |>.1
  let S := fun t => p.L+p.U*p.b 1 p.K+p.V*p.b p.K t
  let B := fun t => (ZH t)^2/(ZH t-p.PH.α)
  have hh : B y*S y ≤ B x*S x := by
    rcases h with h | ⟨h,h'⟩
    · have hy : 0 ≤ p.b p.K y := div_nonneg (by linarith only [hc]) (sq_nonneg _)
      have hs : S x ≤ S y := by
        unfold S
        linarith only [mul_le_mul_of_nonpos_left (p.b_above_decr z.hQ h hxy.le hy) hv.le]
      have hn : S y ≤ 0 := add_nonpos hM.le (mul_nonpos_of_nonpos_of_nonneg hv.le hy)
      have hα := (p.PH_outer z.hp h).2
      have he : B x ≤ B y := (divided_decr ha' hz (by linarith) (.inl hα)).le
      have he' : B x ≤ 0 := div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr hα.le)
      exact (mul_le_mul_of_nonpos_right he hn).trans (mul_le_mul_of_nonpos_left hs he')
    have hy := p.b_below_pos (z.hQ.trans zero_lt_one) (zero_lt_one.trans hx) (hxy.trans h)
    have hs : S y ≤ S x := by
      unfold S
      linarith only [mul_le_mul_of_nonpos_left
        (p.b_below_incr (z.hQ.trans zero_lt_one) (zero_lt_one.trans hx) hxy.le h) hv.le]
    have hn : S x ≤ 0 := add_nonpos hM.le (mul_nonpos_of_nonpos_of_nonneg hv.le hy.le)
    have hα := p.PH_inner z.hp ⟨hx.trans hxy,h⟩
    have he : B x ≤ B y := (divided_decr ha' hz h' (.inr hα)).le
    have he' : 0 ≤ B y := div_nonneg (sq_nonneg _) (sub_nonneg.mpr hα.le)
    exact (mul_le_mul_of_nonneg_left hs he').trans (mul_le_mul_of_nonpos_right he hn)
  have hx' := h.elim (fun h => h.ne') (fun h => (hxy.trans h.1).ne)
  have hy' := h.elim (fun h => (h.trans hxy).ne') (fun h => h.1.ne)
  have h₁ := z.high_formula hx hx'
  have h₂ := z.high_formula (hx.trans hxy) hy'
  unfold B S at hh
  apply (mul_lt_mul_iff_right₀ hk).mp
  linarith only [hh,h₁,h₂,mul_lt_mul_of_pos_left hb hu]

theorem high_corr_order {s : ℝ} (hd : s*p.PH.d < 0) (hu : 0 < s*p.U) (hv : s*p.V < 0)
    (hx : 1 < x) (hxy : x < y) (hc : -p.q*y < p.k*p.K) (hr : y < p.K ∨ p.K < x)
    (h : 0 ≤ s*(p.slope x-p.γ) ∨ 0 ≤ s*(p.slope y-p.γ)) :
    s*p.slope y < s*p.slope x := by
  have hk := z.hp.1
  have he (t : ℝ) (ht : t ≤ y) : 0 < p.K+(-p.q)*(p.K-t) := by
    unfold k at hc
    linarith only [hc,mul_le_mul_of_nonneg_left ht (neg_pos.mpr z.hQ).le]
  have hy := hx.trans hxy
  have hn := hr.elim (fun h => (hxy.trans h).ne) (fun h => h.ne')
  have hn' := hr.elim (fun h => h.ne) (fun h => (h.trans hxy).ne')
  have hZ := ZH_decr hx hy hxy
  have hz := zero_lt_one.trans (above_one hy)
  let P := {p.PH with b := s*p.PH.b, d := s*p.PH.d}
  have ha (t : ℝ) : P.A t = s*p.PH.A t := by unfold P Inactive.Profile.A; dsimp; ring
  have hb : P.b ≤ 0 := by
    change s*(-p.U/(p.K-1)) ≤ 0
    rw [←mul_div_assoc,mul_neg]
    exact (div_neg_of_neg_of_pos (neg_neg_of_pos hu) (sub_pos.mpr hk)).le
  have hm := P.A_incr hb hd hZ (by
    rcases hr with h | h
    · exact .inr (p.PH_inner z.hp ⟨hy,h⟩)
    exact .inl (p.PH_outer z.hp h).2)
  rw [ha,ha] at hm
  have hpol := corrPole_decreases (sub_pos.mpr hk) (zero_lt_one.trans hk) (sub_lt_sub_left hxy p.K)
    (sub_lt_sub_left hx p.K) (hr.symm.imp sub_neg.mpr sub_pos.mpr) (he y le_rfl) (he x hxy.le)
  have hg : s*p.highCorr y < s*p.highCorr x := by
    unfold highCorr
    linarith only [hm,mul_lt_mul_of_neg_left hpol hv]
  have he₁ := p.slope_high z.hp hx hn
  have he₂ := p.slope_high z.hp hy hn'
  have hh : 0 ≤ s*p.highCorr x := by
    rcases h with h | h
    · rw [he₁,add_sub_cancel_left,mul_left_comm] at h
      exact nonneg_of_mul_nonneg_right h (sq_pos_of_pos (hz.trans hZ))
    rw [he₂,add_sub_cancel_left,mul_left_comm] at h
    exact (nonneg_of_mul_nonneg_right h (sq_pos_of_pos hz)).trans hg.le
  rw [he₁,he₂]
  linarith only [mul_lt_mul_of_pos_left hg (sq_pos_of_pos hz),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz.le hZ.le 2) hh]

theorem sink_shape (hu : -p.V < p.U) (hv : p.V < 0) (hd : p.PH.d < 0)
    (hx : 1 < x) (hxy : x < y) (hc : -p.q*y < p.k*p.K) (hr : y < p.K ∨ p.K < x) :
    p.slope y < p.slope x := by
  have hu' := (neg_pos.mpr hv).trans hu
  rcases hr with h | h
  swap
  · exact z.high_early hu' hv hd hx hxy hc (.inl h)
  rcases le_total (ZH x) (2*p.PH.α) with ht | ht
  · exact z.high_early hu' hv hd hx hxy hc (.inr ⟨h,ht⟩)
  have he := z.high_edge hu hv ⟨hx,hxy.trans h⟩ ht
  simpa only [one_mul] using z.high_corr_order (s := 1) (by simpa) (by simpa) (by simpa)
    hx hxy hc (.inl h) (.inl (by simpa using he.le))

theorem source_cap (hu : p.U < 0) (hv : 0 < p.V) (hd : 0 < p.PH.d)
    (hx : p.K < x) (hc : -p.q*x < p.k*p.K) : p.slope x < p.γ := by
  have hk := z.hp.1
  have hi := p.PH_outer z.hp hx
  have ha : p.PH.A 1 = -p.L := by
    unfold PH b Inactive.Profile.A
    dsimp
    field_simp [(sub_pos.mpr hk).ne']
    unfold k
    ring
  have hh := p.PH.A_decr (div_pos (neg_pos.mpr hu) (sub_pos.mpr hk)) hd hi.1 (.inl hi.2)
  rw [ha] at hh
  have h₁ : 0 < p.K+(-p.q)*(p.K-x) := by unfold k at hc; linarith only [hc]
  have hp : corrPole (p.K-1) p.K (-p.q) (p.K-x) < 0 :=
    div_neg_of_pos_of_neg (mul_pos (by linarith only [hk.trans hx]) h₁)
      (Odd.pow_neg (by decide) (sub_neg.mpr hx))
  have hn : p.highCorr x < 0 := add_neg (hh.trans (neg_neg_of_pos z.hL)) (mul_neg_of_pos_of_neg hv hp)
  rw [p.slope_high z.hp (hk.trans hx) hx.ne',add_lt_iff_neg_left]
  exact mul_neg_of_pos_of_neg (sq_pos_of_pos (zero_lt_one.trans hi.1)) hn

theorem cap_inner (hx : x < p.K) : -p.q*x < p.k*p.K := by
  unfold k
  linarith only [mul_lt_mul_of_pos_left hx (neg_pos.mpr z.hQ),z.hp.1]

theorem upper_source {hp : p.regular} {a : Plane} (d : p.RayData hp a x) (ha : 0<a.2)
    (hu : p.U < 0) (hv : 0 < p.V) (hd : 0 < p.PH.d) (hn : deriv (rayReturn p.field a) x=1) :
    0 < iteratedDeriv 2 (rayReturn p.field a) x := by
  have hr (t : ℝ) (ht : t < d.v.rows.h) : -p.q*t < p.k*p.K :=
    (mul_lt_mul_of_pos_left ht (neg_pos.mpr z.hQ)).trans (d.high_cap z.hQ ha)
  refine d.source_of_shape hu (fun t ht => z.source_cap hu hv hd ht.1 (hr t ht.2)) ?_ hn
  intro y x hx hxy hh he
  have hc : -p.q*y < p.k*p.K := hh.elim (fun h => hr _ h.2) z.cap_inner
  have hg := z.high_corr_order (s := -1) (by simpa using hd) (by simpa using hu)
    (by simpa using hv) hx hxy hc (hh.symm.imp_right And.left) (by simpa using he)
  simpa only [neg_one_mul,neg_lt_neg_iff] using hg

theorem upper_sink {hp : p.regular} {a : Plane} (d : p.RayData hp a x)
    (he : p.field.eval a=0) (hm : p.K<a.2) (hu : -p.V < p.U) (hv : p.V < 0) (hd : p.PH.d < 0)
    (hn : deriv (rayReturn p.field a) x=1) : iteratedDeriv 2 (rayReturn p.field a) x < 0 := by
  have ha := zero_lt_one.trans (hp.1.trans hm)
  have hr (t : ℝ) (ht : t ∈ Ioo 0 d.time) : -p.q*d.i.y t < p.k*p.K := by
    have h := (d.i.v.X_interior ht).2
    rw [d.i.height] at h
    have hy : d.i.y t < d.v.rows.h := by
      change p.K+1*d.i.v.X t < _
      linarith only [h]
    exact (mul_lt_mul_of_pos_left hy (neg_pos.mpr z.hQ)).trans (d.high_cap z.hQ ha)
  refine d.high_neutral_of_inputs he hm
    (fun y hy => z.low_secondary hu hv ⟨d.v.rows.low.trans_le hy.1,hy.2⟩) ?_ hn
  intro v i hmono hi
  have hinc : StrictMonoOn d.i.curve.input (Ioo 0 d.time) := by
    intro s hs t ht hst
    rw [(d.marked_input s hs).2,(d.marked_input t ht).2]
    have hy := (d.marked_input t ht).1
    exact z.sink_shape hu hv hd (hp.1.trans hy) (d.marked_decreasing hs ht hst) (hr s hs) (.inr hy)
  refine ⟨hinc,?_⟩
  intro s t hs hst ht hle
  have hs' : s ∈ Ioo 0 d.time := ⟨hs,hst.trans ht⟩
  have ht' : t ∈ Ioo 0 d.time := ⟨hs.trans hst,ht⟩
  refine lt_trans ?_ (hle.trans_lt (hinc hs' ht' hst))
  rw [(hi t ht').2,(hi s hs').2]
  exact z.sink_shape hu hv hd (hi s hs').1.1 (hmono hs' ht' hst) (z.cap_inner (hi t ht').1.2)
    (.inl (hi t ht').1.2)

end SmallRegion

end FourCycles.DoubleParams
