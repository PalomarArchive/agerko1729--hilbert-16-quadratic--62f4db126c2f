module

public import FourCycles.SourceBack

@[expose] public section

/-!
# Source rotation through opposite-root charts (§11)

For K < 0 the quadratic family used for the primary rotation has
opposite damping roots. Time reversal gives an attracting physical
mark. As long as the two roots are finite their ratio varies
affinely with the position of the positive root.
-/
noncomputable section
open Set
namespace FourCycles.DoubleParams

def openRadius (p : DoubleParams) (s : ℝ) := (1+p.K)*s-p.K

variable {p : DoubleParams} {s t : ℝ}

theorem opp_reach (hK : p.K < 0) (hs : 1 ≤ s) (hd : 0 < p.openRadius s) :
    p.reach s ∈ Ico 0 1 := by
  have hx := zero_lt_one.trans_le hs
  have hr := sub_pos.mpr (hK.trans hx)
  unfold reach
  refine ⟨by positivity,(div_lt_one (sq_pos_of_pos hx)).mpr ?_⟩
  unfold openRadius at hd
  linarith only [hd]

theorem opp_reach_exists (hm : 1 ≤ s) (ht : t ∈ Icc 0 (p.reach s)) :
    ∃ z ∈ Icc 1 s, p.reach z = t := by
  have hc : ContinuousOn p.reach (Icc 1 s) := by
    intro u hu
    have hn := (sq_pos_of_pos (zero_lt_one.trans_le hu.1)).ne'
    unfold reach
    fun_prop
  apply intermediate_value_Icc hm hc
  simpa [reach] using ht

theorem opposite_roots (hK : p.K < 0) (hQ : 1+2*p.q ≠ 0)
    (hs : 1 ≤ s) (hd : 0 < p.openRadius s) :
    ∃ w : (p.twist (p.reach s)).Roots, w.r = s ∧ w.params.A = p.openRadius s/(-p.K) := by
  have hs' := zero_lt_one.trans_le hs
  let u := -p.K*s/p.openRadius s
  have hu := div_pos (mul_pos (neg_pos.mpr hK) hs') hd
  have hb : (p.twist (p.reach s)).B ≠ 0 := (sub_neg.mpr (opp_reach hK hs hd).2).ne
  have he : (p.twist (p.reach s)).B = -p.openRadius s/s^2 := by
    unfold twist reach openRadius
    dsimp
    field_simp
    ring
  refine ⟨⟨s,u,hs',hu,hb,?_,?_⟩,rfl,?_⟩
  · rw [he]
    change 1+p.K = _
    unfold u
    field_simp
    unfold openRadius
    ring
  · rw [he]
    change (1+2*p.q)*(p.K/(1+2*p.q)) = _
    unfold u
    field_simp
  change s/u = _
  unfold u
  field_simp

theorem opposite_twist (hK : p.K < 0) (hq : 1/3 ≤ p.q) (hQ : p.q < 1) (hC : 0 < p.C)
    {a : Plane} (he : p.field.eval a = 0) (ha : 1 < a.2)
    (hbnd : ∀ u ∈ Icc 1 a.2, 0 < p.openRadius u)
    (test : ∀ u ∈ Ico 1 a.2, ∀ w : (p.twist (p.reach u)).Roots, w.r = u →
      w.params.A = p.openRadius u/(-p.K) → w.params.indefinite → w.params.α < 0 →
      Saddle.WaveTest w.params) : (p.field.nest a).encard ≤ 2 := by
  have hy := zero_lt_one.trans ha
  have hreach := opp_reach hK ha.le (hbnd _ (right_mem_Icc.mpr ha.le))
  apply twist_two hy (Ico_subset_Icc_self hreach)
  intro t ht x hx hh hn
  obtain ⟨u,hu,rfl⟩ := opp_reach_exists ha.le ht
  have hrad := hbnd u hu
  have hB : (p.twist (p.reach u)).B < 0 := sub_neg.mpr (opp_reach hK hu.1 hrad).2
  have hP : 1+2*p.q ≠ 0 := by linarith
  obtain ⟨w,hw,hA⟩ := opposite_roots hK hP hu.1 hrad
  have he' := (p.twist_stationary (p.reach u) a).mpr he
  have hp : w.params.indefinite :=
    ⟨div_pos w.hr w.hs,div_pos hC (sq_pos_of_ne_zero hB.ne),by change 0 < p.q;linarith,hQ⟩
  have hlt : u < a.2 := hu.2.lt_of_ne fun h =>
    hn.not_gt (w.terminal_hit hB hp hq he' (h.symm.trans hw.symm) hx hh)
  have hlt' : p.reach u < p.reach a.2 := by
    unfold reach
    rw [div_lt_div_iff₀ (sq_pos_of_pos (zero_lt_one.trans_le hu.1)) (sq_pos_of_pos hy)]
    have hpos : 0 < (a.2-u)*(u*p.openRadius a.2-p.K*a.2) :=
      mul_pos (sub_pos.mpr hlt) (sub_pos.mpr ((mul_neg_of_neg_of_pos hK hy).trans
        (mul_pos (zero_lt_one.trans_le hu.1) (hbnd _ (right_mem_Icc.mpr ha.le)))))
    unfold openRadius at hpos
    linarith only [hpos]
  exact ⟨hlt',w.neutral_hit hB (w.params.saddleRange_of_cases (.inl hp))
    (by change p.q ≠ -1;linarith) (test _ ⟨hu.1,hlt⟩ w hw hA hp) he' (hw.trans_lt hlt) hx hh⟩

end FourCycles.DoubleParams

namespace FourCycles.Params

def negativeDouble (p : Params) : DoubleParams := ⟨p.q,p.C,-1/p.A,p.e/p.A,p.j/p.A^2⟩

def initialRoots (p : Params) (hA : 0 < p.A) (hQ : 1+2*p.q ≠ 0) :
    p.negativeDouble.chart.Roots where
  r := 1
  s := 1/p.A
  hr := zero_lt_one
  hs := one_div_pos.mpr hA
  B_ne := neg_ne_zero.mpr one_ne_zero
  sum := by change 1+-1/p.A = -1*(1/p.A-1); ring
  prod := by change (1+2*p.q)*((-1/p.A)/(1+2*p.q)) = -1*(1/p.A)*1;field_simp

theorem initial_params (p : Params) (hA : 0 < p.A) (hQ : 1+2*p.q ≠ 0) :
    (p.initialRoots hA hQ).params = p := by
  change Params.mk p.q (p.C/(-1)^2) (1/(1/p.A)) ((p.e/p.A)/((-1)^2*(1/p.A)))
    ((p.j/p.A^2)/(-1*(1/p.A))^2) = Params.mk p.q p.C p.A p.e p.j
  congr 1 <;> field_simp

theorem rotation_radius (p : Params) (hA : 0 < p.A) (u : ℝ) :
    p.negativeDouble.openRadius u/(-p.negativeDouble.K) = 1+(p.A-1)*u := by
  unfold DoubleParams.openRadius negativeDouble
  dsimp
  field_simp
  ring

variable {p : Params} {m : Plane}

theorem source_rotation_two (hp : p.indefinite) (hq : 1/3 ≤ p.q)
    (hm : p.field.eval m = 0) (hy : p.A < m.2)
    (hA : p.k/(1+p.q) ≤ 1+(p.A-1)*(m.2/p.A)) : (p.field.nest m).encard ≤ 2 := by
  let d := p.negativeDouble
  have hP : 1+2*p.q ≠ 0 := by linarith
  let w := p.initialRoots hp.1 hP
  have hwp : w.params = p := p.initial_params _ _
  let a := w.change.map.symm m
  have he : w.change.map a = m := w.change.map.apply_symm_apply _
  have ha : a.2=m.2/p.A := by
    have h := w.ordinate a
    rw [he] at h
    change m.2=a.2/(1/p.A) at h
    have ht := hp.1
    field_simp at h ⊢
    linarith only [h]
  have hm' : d.field.eval a = 0 := by
    apply w.change.symm.equilibrium
    rwa [hwp]
  have hu : 1 < a.2 := by rw [ha,lt_div_iff₀ hp.1,one_mul];exact hy
  have hK : d.K < 0 := div_neg_of_neg_of_pos neg_one_lt_zero hp.1
  have hk : 0 < p.k := Saddle.k_pos p hp
  have hq' : 0 < 1+p.q := by linarith
  have hlow (u : ℝ) (hu' : u ∈ Icc 1 a.2) : p.k/(1+p.q) ≤ d.openRadius u/(-d.K) := by
    rw [p.rotation_radius hp.1]
    by_cases h : 1 ≤ p.A
    · have h₁ : p.k/(1+p.q) ≤ 1 := (div_le_one hq').mpr (by unfold k;linarith)
      exact h₁.trans (le_add_of_nonneg_right
        (mul_nonneg (sub_nonneg.mpr h) (zero_le_one.trans hu'.1)))
    rw [←ha] at hA
    linarith only [hA,mul_le_mul_of_nonpos_left hu'.2 (sub_nonpos.mpr (le_of_not_ge h))]
  have hbound (u : ℝ) (h : u ∈ Icc 1 a.2) := (div_pos_iff_of_pos_right (neg_pos.mpr hK)).mp
    ((div_pos hk hq').trans_le (hlow u h))
  have hr := DoubleParams.opposite_twist hK hq hp.2.2.2 hp.2.1 hm' hu hbound (by
    intro u hu' z _ hz hi hα
    exact Saddle.nonpositive_test hi hα hq (hz.symm ▸ hlow _ (Ico_subset_Icc_self hu')))
  have ht := w.change.nest_count a
  rw [he,hwp] at ht
  exact ht.symm.trans_le hr

theorem source_remaining (hp : p.indefinite) (ha : p.α < 0) (hq : 1/3 ≤ p.q)
    (hm : 0 < m.2) (hfour : 4 ≤ (p.field.hyperbolicNest m).encard) :
    p.A < 1 ∧ p.A < m.2 ∧ 1+(p.A-1)*(m.2/p.A) < p.k/(1+p.q) := by
  have h := Perko.Chart.strong_mark hfour
  have he := ((disk_marks p.field).subset_good h).1
  have hr := p.saddleRange_of_cases (.inl hp)
  have ht : 0 < p.field.trace m := by
    rcases sign_of_upper_mark hr hm h with h' | h' | h'
    · exact (ha.not_ge h'.2.le).elim
    · exact (ha.ne h'.2).elim
    exact h'.1
  rw [mark_trace hr hm he] at ht
  have hy := sub_pos.mp (pos_of_mul_pos_left ((div_pos_iff_of_pos_right hm).mp ht)
    (show 0 ≤ 1+m.2 by linarith))
  have hrad : 1+(p.A-1)*(m.2/p.A) < p.k/(1+p.q) := by
    by_contra! hn
    have hv := (hfour.trans (p.field.hyperbolic_count m)).trans (source_rotation_two hp hq he hy hn)
    norm_num at hv
  refine ⟨?_,hy,hrad⟩
  have hb : p.k/(1+p.q) < 1 := (div_lt_one (by linarith)).mpr (by unfold k;linarith)
  exact sub_neg.mp (neg_of_mul_neg_left (by linarith only [hrad,hb]) (div_pos hm hp.1).le)

theorem source_no_four_one_le (hp : p.indefinite) (ha : p.α < 0) (hq : 1/3 ≤ p.q)
    (hA : 1 ≤ p.A) : ¬p.field.upperFour := by
  rintro ⟨m,hm,_,hf⟩
  exact (source_remaining hp ha hq hm hf).1.not_ge hA

end FourCycles.Params
