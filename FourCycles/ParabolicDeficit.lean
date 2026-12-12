module

public import FourCycles.ParabolicEstimate

@[expose] public section

/-!
# Reduction of a large impulse to a prescribed section slope

Maximize asymmetry at fixed duration and first response, with
a cap on the turn slope and a floor on the section deficit.
Properness makes this optimization compact.
-/

namespace FourCycles.Quarter.Parabolic.Dirichlet

open Set Filter
open scoped Topology ContDiff

noncomputable section

variable {u w : Data} {t s Q : ℝ}

def deficit (u : Data) := 1/4-input u
def large (u : Data) := T u < 6*A u
def low (t : ℝ) := 23/25*Real.exp (t/3)
def spread (a : ℝ) := a-1/a

theorem spread_pos {a : ℝ} (ha : 1 < a) : 0 < spread a :=
  sub_pos.mpr (((div_le_one (zero_lt_one.trans ha)).mpr ha.le).trans_lt ha)

theorem spread_mono {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) : spread a ≤ spread b :=
  sub_le_sub hab (one_div_le_one_div_of_le (zero_lt_one.trans ha) hab)

theorem large_data (h : u ∈ family.domain) (hl : large u) :
    64*(E u)^2 < 81*(r u)^3 ∧ low u.1 < r u ∧ E u * d u < Quarter.Y (E u) (r u) := by
  have hp := hr h.1
  have he := r_eq h.1
  have hq := hf h
  have ha := (TStar_lower (cuts h.1).time hp (quarter h).1 he).le.trans (quarter h).2
  have hi := (ratio_threshold hp hq ha hl).2
  rw [←he] at hi
  refine ⟨hi,ratio_lower hp hq he ha hl,?_⟩
  rw [large,A,Y_eq hp (zero_lt_one.trans hq),←he,T_eq h.1] at hl
  exact lt_of_mul_lt_mul_right hl (spread_pos hp).le

theorem Y_le (h : u ∈ family.domain) (hl : large u) {a : ℝ} (ha : r u ≤ a) :
    Quarter.Y (E u) (r u) ≤ Quarter.Y (E u) a := by
  rcases ha.eq_or_lt with rfl|ha
  · rfl
  exact (Y_increases (Real.exp_pos _) (hr h.1) ha (large_data h hl).1.le).le

theorem large_increases (h : u ∈ family.domain) (hl : large u) (hw : w ∈ family.domain)
    (ht : w.1=u.1) (hz : z u ≤ z w) (hT : T w=T u) : large w := by
  have he : E w=E u := by simp only [E,ht]
  have hv : r u ≤ r w := by
    rw [rQ h.1,rQ hw.1,div_le_div_iff₀ (sub_pos.mpr (zmem h.1).2) (sub_pos.mpr (zmem hw.1).2)]
    nlinarith only [hz]
  have hy := Y_le h hl hv
  have hp := (mul_pos (Real.exp_pos _) (d_pos h)).trans (large_data h hl).2.2
  have ha := mul_le_mul hy (spread_mono (hr h.1) hv) (spread_pos (hr h.1)).le (hp.trans_le hy).le
  unfold large A at hl ⊢
  rw [Y_eq (hr h.1) (zero_lt_one.trans (hf h)),←r_eq h.1] at hl
  rw [Y_eq (hr hw.1) (zero_lt_one.trans (hf hw)),←r_eq hw.1,he,hT]
  exact hl.trans_le ha

theorem Good.advance (h : Good u) (hq : Q < deficit u) :
    ∃ w ∈ family.domain, w.1=u.1 ∧ z u < z w ∧ T w=T u ∧ w.2.1 < u.2.1 ∧ Q < deficit w := by
  let a := models.read u
  let φ := move a e₁
  let F := models.fit ∘ φ
  have hf := models.fit_regular h
  have hh : Tendsto F (𝓝 0) (𝓝 u) := by
    have hh := hf.1.continuousAt.tendsto.comp (move_lim a e₁)
    rw [models.fit_read h.1] at hh
    exact hh
  have hl : ∀ᶠ s in 𝓝[>] 0, (F s).2.1 < u.2.1 := by
    have hd := push e₁ ((models.Λ_smooth h).differentiableAt (by norm_num))
    have he := (hd.sub_const u.2.1).deriv.trans_lt (models.Λ_neg h)
    have hi := eventually_nhdsWithin_sign_eq_of_deriv_neg he (by simp [models.Λ_read h.1])
    filter_upwards [hi.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hs hp
    rw [sign_neg (sub_neg.mpr (show 0<s from hp)),sign_eq_neg_one_iff] at hs
    exact sub_neg.mp hs
  have hc : ContinuousAt deficit u := continuousAt_const.sub (input_s h.1.1).continuousAt
  have hu := hh.eventually (continuousAt_const.eventually_lt hc hq)
  have he := (move_lim a e₁).eventually hf.2
  obtain ⟨s,hs,hh,hu,ht⟩ := (hl.and ((he.filter_mono nhdsWithin_le_nhds).and
    ((hu.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin))).exists
  have he : models.read (F s) = (u.1,z u+s,T u) := by
    rw [show models.read (F s) = move a e₁ s from hh.2]
    change (u.1,z u,T u)+s • e₁ = _
    simp [e₁]
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg (fun p : Data => p.2.1) he
  have h₃ := congrArg (fun p : Data => p.2.2) he
  exact ⟨F s,hh.1.1,h₁,(lt_add_of_pos_right _ ht).trans_eq h₂.symm,h₃,hs,hu⟩

def band (u : Data) := {u.1} ×ˢ (Icc (z u) 1 ×ˢ {T u})
def window (u : Data) := {w ∈ family.domain | family.read w ∈ band u}
def test (u : Data) (Q : ℝ) := {w ∈ window u | w.2.1 ≤ u.2.1 ∧ Q ≤ deficit w}

theorem compact_window (h : Good u) : IsCompact (window u) := by
  refine proper (band u) (isCompact_singleton.prod (isCompact_Icc.prod isCompact_singleton)) ?_
  intro v hv
  exact ⟨(h.Tpos.trans_eq hv.1.symm),(zmem h.1.1).1.trans_le hv.2.1.1⟩

theorem compact_test (h : Good u) (Q : ℝ) : IsCompact (test u Q) := by
  let a := window u ∩ (fun w : Data => w.2.1) ⁻¹' Iic u.2.1
  have ha : IsCompact a := (compact_window h).inter_right (isClosed_Iic.preimage continuous_snd.fst)
  have hd : ContinuousOn deficit a := fun v hv =>
    (continuousAt_const.sub (input_s hv.1.1.1).continuousAt).continuousWithinAt
  have he : test u Q = a ∩ deficit ⁻¹' Ici Q := by ext; simp [test,a,and_assoc]; tauto
  rw [he]
  exact hd.upperSemicontinuousOn.isCompact_inter_preimage_Ici ha Q

theorem Good.reduce (h : Good u) (hl : large u) (hq : Q ≤ deficit u) :
    ∃ v ∈ family.domain, v.1=u.1 ∧ v.2.1 < 1/4 ∧ large v ∧
      (v.2.2=0 ∧ Q ≤ deficit v ∨ Good v ∧ deficit v=Q) := by
  have hx : u ∈ test u Q := ⟨⟨h.1,rfl,⟨le_rfl,(zmem h.1.1).2.le⟩,rfl⟩,le_rfl,hq⟩
  have hc : ContinuousOn z (test u Q) := fun v hv => (z_s hv.1.1.1).continuousAt.continuousWithinAt
  obtain ⟨v,hv,hm⟩ := (compact_test h Q).exists_isMaxOn ⟨u,hx⟩ hc
  have hs := hv.1.1
  have ht : v.1=u.1 := hv.1.2.1
  have hT : T v=T u := hv.1.2.2.2
  have hb := hv.2.1.trans_lt h.2.1
  refine ⟨v,hs,ht,hb,large_increases h.1 hl hs ht (hm hx) hT,?_⟩
  rcases hs.2.2.eq_or_lt with he|he
  · exact Or.inl ⟨he.symm,hv.2.2⟩
  have hy : Good v := ⟨hs,hb,he⟩
  refine Or.inr ⟨hy,le_antisymm ?_ hv.2.2⟩
  by_contra! hn
  obtain ⟨w,hw,ha,hb,hc,hd,he⟩ := hy.advance hn
  have hz : w ∈ test u Q := ⟨⟨hw,ha.trans ht,⟨(hm hx).trans hb.le,(zmem hw.1).2.le⟩,hc.trans hT⟩,
    hd.le.trans hv.2.1,he.le⟩
  exact hb.not_ge (hm hz)

end
end FourCycles.Quarter.Parabolic.Dirichlet
