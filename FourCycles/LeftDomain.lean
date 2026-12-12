module

public import FourCycles.SourceStrip
public import FourCycles.LeftSegmentMap
public import FourCycles.LeftRectangle

@[expose] public section

/-! # From coefficient restrictions to the left curvature test (§7.2) -/

namespace FourCycles.Source
noncomputable section

def I (m : ℝ) := (7*m-4)/5

theorem rectangle_test {m A ρ η : ℝ} (hm : 0 < m) (hm' : m < 2) (hA : 0 < A)
    (hM : A ≤ m) (hI : 3/2 < m → A ≤ I m)
    (hρ : A ≤ ρ) (hr : ρ ≤ 3/2*Real.sqrt (m*A))
    (hs : 5/3 ≤ m → 1/2 < A → ρ ≤ (1+3*(2-m))*Real.sqrt (m*A))
    (hη : 0 ≤ η) (he : η ≤ 1/(1+2*m)^2)
    (hf : 39/20 < m → 3/2 < A → η ≤ 2*(2-m)) : good m A (ρ/A) η := by
  have wide (b : Rectangle) (hb : b.certificate 255) (hmem : b.band.contains m)
      (hh : (0:ℝ)<b.h) (hk : (0:ℝ)<b.k)
      (ha : A ≤ b.J m) (hm : b.J m ≤ m) (hc : b.factor m=3/2) (hn : b.near = false) :=
    Rectangle.apply hb hmem hh hk hA ha hm hρ (by rw [hc]; exact hr) hη
      (by unfold Rectangle.upper; rw [hn]; exact he)
  rcases le_or_gt m (3/2) with hlo | hlo
  · apply wide _ Rectangle.check1 <;> norm_num [Rectangle.row1,Band.contains,Rectangle.J,Rectangle.factor]
    all_goals first | assumption | constructor <;> linarith
  have hI' := hI hlo
  unfold I at hI'
  rcases le_or_gt m (46/25) with hm₁ | hm₁
  · apply wide _ Rectangle.check2 <;> norm_num [Rectangle.row2,Band.contains,Rectangle.J,Rectangle.factor]
    all_goals first | linarith | constructor <;> linarith
  rcases le_or_gt A (1/2) with ha₁ | ha₁
  · apply wide _ Rectangle.check3 <;> norm_num [Rectangle.row3,Band.contains,Rectangle.J,Rectangle.factor]
    all_goals first | linarith | (refine ⟨?_,?_,?_⟩ <;> linarith)
  have ht := hs (by linarith) ha₁
  have narrow (b : Rectangle) (hb : b.certificate 255) (hmem : b.band.contains m)
      (hh : (0:ℝ)<b.h) (hk : (0:ℝ)<b.k)
      (ha : A ≤ b.J m) (hm : b.J m ≤ m) (hc : b.factor m=1+3*(2-m))
      (hn : b.near=true → η ≤ 2*(2-m)) :=
    Rectangle.apply hb hmem hh hk hA ha hm hρ (by rw [hc]; exact ht) hη
      (by unfold Rectangle.upper; split_ifs with h; exact hn h; exact he)
  rcases le_or_gt m (39/20) with hm₂ | hm₂
  · apply narrow _ Rectangle.check4 <;> norm_num [Rectangle.row4,Band.contains,Rectangle.J,Rectangle.factor]
    all_goals first | linarith | constructor <;> linarith
  rcases le_or_gt A (3/2) with ha₂ | ha₂
  · apply narrow _ Rectangle.check5 <;> norm_num [Rectangle.row5,Band.contains,Rectangle.J,Rectangle.factor]
    all_goals first | linarith | (refine ⟨?_,?_,?_⟩ <;> linarith)
  have hη' := hf hm₂ ha₂
  apply narrow _ Rectangle.check6 <;> norm_num [Rectangle.row6,Band.contains,Rectangle.J,Rectangle.factor]
  all_goals first | linarith | (refine ⟨?_,?_,?_⟩ <;> linarith)

variable {p : Params} {b : Positive.Profile}
open One

theorem small_recip (d : SourceBounds p b) (h : Positive.Represents p b) :
    1/b.S ≤ 1/(1+2*index p)^2 := by
  have hm := (d.toSourceDomain.basic h).1
  apply one_div_le_one_div_of_le (by positivity)
  simpa only [cutoff_eq h] using d.cutoff.le

theorem rectangle_good (hp : p.saddleRange) (d : SourceBounds p b) (h : Positive.Represents p b)
    (hd : 0 < b.d) (hM : p.A ≤ index p) (hI : 3/2 < index p → p.A ≤ I (index p)) :
    good (index p) p.A (b.ρ/p.A) (1/b.S) := by
  obtain ⟨hm,hm',_,_⟩ := d.toSourceDomain.basic h
  have hr : p.A < b.ρ := h.A ▸ sub_pos.mp hd
  have hmax : maxMean p=Real.sqrt (index p*p.A) := by
    apply max_eq_right
    rw [Real.le_sqrt hp.1.le (mul_pos hm hp.1).le,pow_two]
    exact mul_le_mul_of_nonneg_right hM hp.1.le
  refine rectangle_test hm hm' hp.1 hM hI hr.le (d.lower hM).le ?_
    (one_div_pos.mpr b.S_pos).le (small_recip d h) ?_
  · intro ha hb
    simpa only [hmax] using (d.sharp ha hb).1.le
  intro ha hb
  have hu := (d.sharp (by linarith) (by linarith)).2
  refine hu.le.trans ((div_le_iff₀ b.ρ_pos).mpr ?_)
  linarith only [mul_le_mul_of_nonneg_right (hb.trans hr).le (sub_nonneg.mpr hm'.le)]

theorem strip_sharp (hp : p.saddleRange) (d : SourceBounds p b) (h : Positive.Represents p b)
    (hd : 0 < b.d) (s : SinhPair.Strip (index p) p.A) (hm : 37/20 < index p) :
    b.ρ/p.A < 1+4*(2-index p) ∧
      (39/20 < index p → 1/b.S ≤ etaZero p b+2*(2-index p)) := by
  have hρ : p.A < b.ρ := h.A ▸ sub_pos.mp hd
  have ht := d.sharp (by linarith) (by linarith only [s.A_lower])
  let δ := 2-index p
  have hδ : 0 < δ := sub_pos.mpr s.upper
  have ha := hp.1
  have hmax : maxMean p ≤ p.A+δ/5 := by
    apply max_le (by linarith only [hδ])
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    unfold δ
    linarith only [mul_le_mul_of_nonneg_right s.left ha.le,sq_nonneg (2-index p)]
  have hv : (1+3*δ)*maxMean p ≤ (1+4*δ)*p.A := by
    have hg : 1+3*δ ≤ 5*p.A := by unfold δ; linarith only [hm,s.A_lower]
    linarith only [mul_le_mul_of_nonneg_left hmax (show 0 ≤ 1+3*δ by positivity),
      mul_le_mul_of_nonneg_left hg hδ.le]
  refine ⟨(div_lt_iff₀ ha).mpr (ht.1.trans_le hv),?_⟩
  intro hm'
  have hη := (strip_denominator hp h hd s (d.toSourceDomain.ratio hp s)).2.2 hm'
  have hr : 193/100 ≤ b.ρ := by linarith only [hm',s.left,hρ]
  have hs : 3*(2-index p)/b.ρ ≤ 39/20*(2-index p) := by
    rw [div_le_iff₀ b.ρ_pos]
    have hu := sub_pos.mpr s.upper
    linarith only [mul_le_mul_of_nonneg_left hr hu.le,hu]
  linarith only [hη,ht.2,hs]

theorem low_strip (hp : p.saddleRange) (d : SourceBounds p b) (h : Positive.Represents p b)
    (hd : 0 < b.d) (hm : index p ≤ 3/2) (hA : index p < p.A) :
    good (index p) p.A (b.ρ/p.A) (1/b.S) := by
  have hm' := (d.toSourceDomain.basic h).1
  have ha := hp.1
  have hρ : p.A < b.ρ := h.A ▸ sub_pos.mp hd
  have hL : One.level p=Segment.level (index p) p.A :=
    level_eq hp (h.q ▸ b.q_pos) (sub_pos.mpr (h.q ▸ b.q_lt))
  have hv : 0 < One.level p := by rw [hL,Segment.level]; positivity
  let r := b.ρ/p.A
  have hr := div_pos b.ρ_pos ha
  have hS : 0 ≤ r*One.level p/(1+One.level p) := by unfold r; positivity
  have he : r*One.level p/(1+One.level p) ≤ 1/b.S := by
    have hh := d.product hA
    rw [div_lt_iff₀ ha] at hh
    rw [div_le_div_iff₀ (by positivity) b.S_pos]
    unfold r
    field_simp at hh ⊢
    linarith only [hh]
  have hden : Segment.row1.startDen (index p) p.A r=1+One.level p := by
    rw [hL]; rfl
  have hstart : Segment.row1.start (index p) p.A r=r*One.level p/(1+One.level p) := by
    rw [hL]; rfl
  have hb : Segment.row1.band.contains (index p) := by
    norm_num [Segment.row1,Band.contains]
    constructor <;> linarith
  refine Segment.apply Segment.check1 hb hm' ha hA.le d.radius ((one_le_div ha).mpr hρ.le)
    ?_ ?_ ?_ ?_
  · change b.ρ/p.A < 1+1
    rw [div_lt_iff₀ ha]
    linarith only [d.upper hA]
  · rw [hden]; positivity
  · rw [hstart]; exact he
  change 1/b.S ≤ Segment.row1.start (index p) p.A r + 1/(1+2*index p)^2
  rw [hstart]
  linarith only [hS,small_recip d h]

theorem high_strip (hp : p.saddleRange) (d : SourceBounds p b) (h : Positive.Represents p b)
    (hd : 0 < b.d) (s : SinhPair.Strip (index p) p.A) :
    good (index p) p.A (b.ρ/p.A) (1/b.S) := by
  have hm := s.m_pos
  have ha := hp.1
  have hρ : p.A < b.ρ := h.A ▸ sub_pos.mp hd
  let r := b.ρ/p.A
  have hr := d.toSourceDomain.ratio hp s
  obtain ⟨hD,hη,_⟩ := strip_denominator hp h hd s hr
  have he : 1/b.S ≤ etaZero p b+2/(1+2*index p)^2 := by
    have ht : (1+2*index p)^2 ≤ 25 := by nlinarith only [hm,s.upper]
    have hh := one_div_le_one_div_of_le (by positivity) ht
    have hu := small_recip d h
    simp only [div_eq_mul_inv] at hu hh ⊢
    linarith only [hh,hu,hη]
  have hL : One.level p=Segment.level (index p) p.A :=
    level_eq hp (h.q ▸ b.q_pos) (sub_pos.mpr (h.q ▸ b.q_lt))
  have hs (t : Segment) (ht : t.certificate 479) (hf : t.first=false)
      (hb : t.band.contains (index p))
      (hu : t.sharp=true → 37/20 < index p)
      (hv : t.band.last=true → 39/20 < index p) : good (index p) p.A r (1/b.S) := by
    have hs₁ : t.startNum (index p) p.A r=stripU p b := by
      simp only [Segment.startNum,hf,Bool.false_eq_true,if_false,← hL,stripU,r]
      field_simp
    have hs₂ : t.startDen (index p) p.A r=stripV p b := by
      simp only [Segment.startDen,hf,Bool.false_eq_true,if_false,← hL,stripV,r]
      field_simp
    have hs₃ : t.start (index p) p.A r=etaZero p b := by rw [Segment.start,hs₁,hs₂]; rfl
    refine Segment.apply ht hb hm ha ?_ d.radius ((one_le_div ha).mpr hρ.le) ?_ ?_ ?_ ?_
    · rw [Segment.J,hf]; exact s.left
    · unfold Segment.emax
      split_ifs with hi
      · exact (strip_sharp hp d h hd s (hu hi)).1
      exact (div_lt_iff₀ ha).mpr (by linarith only [hr])
    · rw [hs₂]; linarith only [hD,ha]
    · rw [hs₃]; exact (d.strip s).le
    rw [hs₃,Segment.width,hf]
    by_cases hi : t.band.last=true
    · rw [ite_eq_left hi]
      exact (strip_sharp hp d h hd s (by linarith only [hv hi])).2 (hv hi)
    rw [ite_eq_right hi]
    exact he
  rcases le_or_gt (index p) (37/20) with hm₁ | hm₁
  · apply hs _ Segment.check2 rfl <;> norm_num [Segment.row2,Band.contains]
    constructor <;> linarith only [s.lower,hm₁]
  rcases le_or_gt (index p) (39/20) with hm₂ | hm₂
  · apply hs _ Segment.check3 rfl <;> norm_num [Segment.row3,Band.contains]
    all_goals first | assumption | constructor <;> linarith only [hm₁,hm₂]
  apply hs _ Segment.check4 rfl <;> norm_num [Segment.row4,Band.contains]
  all_goals first | assumption | (refine ⟨?_,?_,?_⟩ <;> linarith only [hm₂,s.upper])

/-- The full polynomial sign test for the left wing. -/
theorem left_good (hp : p.saddleRange) (d : SourceBounds p b) (h : Positive.Represents p b)
    (hd : 0 < b.d) : good (index p) p.A (b.ρ/p.A) (1/b.S) := by
  obtain ⟨_,hm',hA',_⟩ := d.toSourceDomain.basic h
  rcases le_or_gt (index p) (3/2) with hm|hm
  · rcases le_or_gt p.A (index p) with ha|ha
    · exact rectangle_good hp d h hd ha (fun hh => (hh.not_ge hm).elim)
    exact low_strip hp d h hd hm ha
  rcases le_total (I (index p)) p.A with hi | hi
  · exact high_strip hp d h hd ⟨hm,hm',hi,hA'⟩
  exact rectangle_good hp d h hd (hi.trans (by unfold I; linarith only [hm'])) (fun _ => hi)

end
end FourCycles.Source
