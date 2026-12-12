module

public import FourCycles.StableEndpoint

@[expose] public section

/-! # Occupation bounds for attracting profiles with opposite corrected roots -/

namespace FourCycles.One
open Set Filter Saddle
open scoped Topology
noncomputable section
variable {p : Params} {l n : ℝ}

private theorem secant_early (hp : p.saddleRange) (hk : 0 < p.k) (u : Pair p l n)
    {d : ℝ} (hd : level p < d) :
    ∃ t ∈ Ioo 0 (height p l), secant p d (left p t) < secant p d (right p t) := by
  have ha := hp.1
  have he : 0 < secantD p d p.A := by
    rw [secant_rate ha]
    rw [level,div_lt_iff₀ hk] at hd
    have hA : frac p.A = p.p := rfl
    rw [hA]
    exact mul_pos (div_pos (S_pos p ha) ha) (by linarith only [hd])
  have hs := eventually_nhdsWithin_sign_eq_of_deriv_pos
    (f := fun t => secant p d t-secant p d p.A)
    (((secant_deriv ha d).sub_const _).deriv.symm ▸ he) (by simp)
  have ht := height_pos p hp u.pos u.lower.ne
  have hle : 𝓝[>] (0:ℝ) ≤ 𝓝[Icc 0 (height p l)] 0 :=
    nhdsWithin_le_of_mem (Filter.mem_of_superset (Ioo_mem_nhdsGT ht) Ioo_subset_Icc_self)
  have hl := ((left_cont p hp u.pos u.lower) _ (left_mem_Icc.mpr ht.le)).tendsto.mono_left hle
  have hv := right_cont p hp u.upper
  rw [←u.equal] at hv
  have hn := (hv _ (left_mem_Icc.mpr ht.le)).tendsto.mono_left hle
  rw [left_zero p hp] at hl
  rw [right_zero p hp] at hn
  obtain ⟨t,ht',hl',hn'⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT ht)
    ((hl.eventually hs).and (hn.eventually hs))).exists
  have h := (u.earlier hp (Ioo_subset_Ioc_self ht')).1
  rw [sign_neg (sub_neg.mpr h.lower),sign_eq_neg_one_iff] at hl'
  rw [sign_pos (sub_pos.mpr h.upper),sign_eq_one_iff] at hn'
  exact ⟨t,ht',(sub_neg.mp hl').trans (sub_pos.mp hn')⟩

theorem Pair.secant_bound (u : Pair p l n) (hp : p.saddleRange) (hk : 0 < p.k)
    (hd : D p l n < 0) (ht : threshold p ≤ p.p) : -D p l n < level p := by
  have weak {a b : ℝ} (w : Pair p a b) (he : D p a b < 0) : -D p a b ≤ level p := by
    by_contra! hv
    let d := -D p a b
    let f := secant p d ∘ right p-secant p d ∘ left p
    obtain ⟨t,hr,hi⟩ := secant_early hp hk w hv
    have hg (x : ℝ) (hx : x ∈ Icc t (height p a)) := w.earlier hp ⟨hr.1.trans_le hx.1,hx.2⟩
    have hf (x : ℝ) (hx : x ∈ Icc t (height p a)) : HasDerivAt f
        (secantD p d (right p x)/heightD p (right p x)-secantD p d (left p x)/heightD p (left p x)) x := by
      obtain ⟨h,hx'⟩ := hg x hx
      have h₁ := Saddle.right_deriv p hp h.upper
      have h₂ := Saddle.left_deriv p hp h.pos h.lower
      rw [←h.equal,hx'] at h₁
      rw [hx'] at h₂
      exact ((secant_deriv h.high d).comp _ h₁).sub ((secant_deriv h.pos d).comp _ h₂)
    have hpos := Excursion.upcross hr.2 (fun x hx => (hf x hx).differentiableAt) (by
      intro x hx hz
      rw [(hf x hx).deriv,sub_pos]
      exact secant_test hp hk (hg x hx).1 (neg_pos.mpr he) (sub_eq_zero.mp hz).symm (.inl ht))
      (sub_nonneg.mpr hi.le)
    obtain ⟨h₁,h₂⟩ := w.final hp
    simp only [f,Pi.sub_apply,Function.comp_apply,h₁,h₂,d,w.secant_eq hk,sub_self,lt_self_iff_false] at hpos
  have h := secant_decreases hp hk u hd (.inl ht)
  have ha := height_pos p hp u.pos u.lower.ne
  have hh := (differentiableAt_of_deriv_ne_zero h.ne).hasDerivAt
  have hs := eventually_nhdsWithin_sign_eq_of_deriv_pos
    (f := fun t => DStar p (height p l)-DStar p t)
    ((hh.const_sub _).deriv.symm ▸ neg_pos.mpr h) (by simp)
  obtain ⟨s,h₁,h₂⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT ha)
    (hs.filter_mono nhdsWithin_le_nhds)).exists
  rw [sign_neg (sub_neg.mpr h₁.2),sign_eq_neg_one_iff,sub_neg,DStar,DStar,
    (u.final hp).1,(u.final hp).2] at h₂
  exact h₂.trans_le (weak (u.earlier hp (Ioo_subset_Ioc_self h₁)).1
    (neg_pos.mp ((neg_pos.mpr hd).trans h₂)))

theorem Pair.peak_bound (u : Pair p l n) (hk : 0 < p.k) (hd : D p l n < 0) :
    -D p l n ≤ p.q^2/(4*p.k) := by
  obtain ⟨a,c,_,_,_,_,_,_,hv⟩ := secant_roots u (u.secant_eq hk) hk (neg_pos.mpr hd)
  have he := hv a
  rw [sub_self,zero_mul] at he
  rw [le_div_iff₀ (by positivity)]
  unfold Params.k at he ⊢
  nlinarith only [he,sq_nonneg (2*a-2+p.q)]

variable {b : Positive.Profile}

theorem sink_residue (h : Positive.Represents p b) (hd : b.d < 0) : 0 < p.α := by
  have hA := h.A ▸ b.A_pos
  apply pos_of_mul_pos_right _ (by linarith : 0 ≤ 1+p.A)
  rw [h.shift_eq]
  exact mul_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos b.u_pos) hd) (add_pos hA b.S_pos)

theorem Pair.negative_secant (u : Pair p l n) (h : Positive.Represents p b)
    (hd : b.d < 0) (hb : 1 < b.S) (he : W p l = W p n) :
    D p l n < 0 ∧ 1 < (b.ρ*b.S/p.A-1)*(-D p l n) := by
  have hq := h.q ▸ b.q_pos
  have hk : 0 < p.k := sub_pos.mpr (h.q ▸ b.q_lt)
  have hA := h.A ▸ b.A_pos
  have hp := p.saddleRange_of_positive hA hq (h.q ▸ b.q_lt)
  have hs : 0 < S p n-S p l := sub_pos.mpr (Real.rpow_lt_rpow u.pos.le (u.lower.trans u.upper) hk)
  have hg := u.gap hp hq hk
  rw [he,sub_self] at hg
  have hh := (mul_eq_zero.mp hg.symm).resolve_left hs.ne'
  unfold dividedGap at hh
  have hα := sink_residue h hd
  have hβ := beta_pos h hb
  have hT : 0 < T p l n := div_pos (sub_pos.mpr ((pole_left p u.pos u.lower).trans
    (div_pos (S_pos p u.high) (sub_pos.mpr u.upper)))) hs
  have hD : D p l n < 0 := neg_of_mul_neg_right
    (show p.β*D p l n < 0 by linarith only [hh,mul_pos hα hT,h.u_eq,b.u_pos]) hβ.le
  have hab := pole_compare hp hk u
  have hc : b.u < scaleRatio p*(-D p l n) := by
    rw [scaleRatio,h.u_eq]
    apply lt_of_mul_lt_mul_left _ hA.le
    field_simp
    linarith only [mul_lt_mul_of_pos_left hab hα,congrArg (p.A*·) hh]
  rw [scaleRatio_eq h,mul_assoc] at hc
  exact ⟨hD,(lt_mul_iff_one_lt_right b.u_pos).mp hc⟩

def Pi (b : Positive.Profile) := b.ρ*b.S/b.A
def Jbase (b : Positive.Profile) := 1+(b.S-1)*(1+b.ρ)/(1+b.A)

theorem residue_order (hd : b.d < 0) (hS : 1 < b.S) : Pi b < Jbase b ∧ Jbase b < b.S := by
  have hA := b.A_pos
  have hh : b.ρ < b.A := sub_neg.mp hd
  unfold Pi Jbase
  constructor
  · field_simp
    linarith only [mul_pos (sub_pos.mpr hh) (add_pos b.A_pos b.S_pos)]
  · field_simp
    linarith only [mul_pos (sub_pos.mpr hh) (sub_pos.mpr hS)]

theorem sink_occupation (h : Positive.Represents p b) (hd : b.d < 0) (s : Flights p) :
    b.cutoff^2 < Pi b ∧ Pi b < Jbase b ∧ Jbase b < b.S ∧
    ((p.q ≤ 1/3 ∨ threshold p ≤ p.p) → index p < p.A ∧ 1+1/level p < Pi b) := by
  have hq := h.q ▸ b.q_pos
  have hk : 0 < p.k := sub_pos.mpr (h.q ▸ b.q_lt)
  have hp := p.saddleRange_of_positive (h.A ▸ b.A_pos) hq (h.q ▸ b.q_lt)
  have hb : b.cutoff^2 < b.S := by
    by_contra! hn
    let v := Positive.Flights.of_saddle s
    exact hd.le.not_gt ((v.wings h).smooth_shift v.common (b.smooth_inc hn))
  have hform : b.cutoff^2 = 1+4*p.k/p.q^2 := by
    unfold Positive.Profile.cutoff Positive.Profile.k
    rw [h.q]
    field_simp; unfold Params.k; ring
  have hS : 1 < b.S := by
    rw [hform] at hb
    exact (lt_add_of_pos_right _ (by positivity)).trans hb
  obtain ⟨hP,hJ⟩ := residue_order hd hS
  obtain ⟨x,hx,he⟩ := s.common.equal_force
  obtain ⟨hl,hlA,hl'⟩ := s.left _ ⟨hx.1,hx.2.le.trans (min_le_right _ _)⟩
  obtain ⟨hAn,hn'⟩ := s.right _ ⟨hx.1,hx.2.le.trans (min_le_left _ _)⟩
  let w : Pair p (s.l x) (s.n x) := ⟨hl,hlA,hAn,hl'.trans hn'.symm⟩
  obtain ⟨hm,hr⟩ := w.negative_secant h hd hS he.symm
  rw [←h.A] at hr
  change 1 < (Pi b-1)*(-D p (s.l x) (s.n x)) at hr
  have hh := pos_of_mul_pos_left (zero_lt_one.trans hr) (neg_pos.mpr hm).le
  refine ⟨?_,hP,hJ,?_⟩
  · have hw := hr.trans_le (mul_le_mul_of_nonneg_left (w.peak_bound hk hm) hh.le)
    rw [←mul_div_assoc,lt_div_iff₀ (by positivity)] at hw
    rw [hform]
    have hv : 4*p.k/p.q^2 < Pi b-1 :=
      (div_lt_iff₀ (sq_pos_of_pos hq)).mpr (by linarith only [hw])
    linarith
  intro ht
  have hstar : threshold p ≤ p.p := by
    rcases ht with ht|ht
    · exact le_trans (by unfold threshold Params.k; linarith) (low_station hp ht w hm)
    · exact ht
  have hw := w.secant_bound hp hk hm hstar
  have hlev := (neg_pos.mpr hm).trans hw
  have hv : 1/level p < Pi b-1 :=
    (div_lt_iff₀ hlev).mpr (hr.trans (mul_lt_mul_of_pos_left hw hh))
  have hpos := div_pos hk hq
  change 0 < index p at hpos
  have hA := hp.1
  rw [level_eq hp hq hk,div_pos_iff_of_pos_right (by positivity),sub_pos] at hlev
  exact ⟨hlev,by linarith⟩

end
end FourCycles.One
