module

public import FourCycles.StripDerivative

@[expose] public section

/-!
# Lower bound on the reciprocal stable root (§7, Lemma 7.9)

A nonsingleton source nest cannot have strict upward crossings
everywhere. The derivative and level tests at a failed crossing
give a strict lower bound on the reciprocal stable root.
-/

namespace FourCycles.One
open Set Saddle
noncomputable section
variable {p : Params} {b : Positive.Profile}

def stripU (p : Params) (b : Positive.Profile) := level p*(1+b.ρ)+(b.ρ-p.A)/100
def stripV (p : Params) (b : Positive.Profile) := 1+p.A+level p*(1+b.ρ)-p.A*(b.ρ-p.A)/100
def etaZero (p : Params) (b : Positive.Profile) := stripU p b / stripV p b

theorem beta_eq (h : Positive.Represents p b) : (1+p.A)*p.β=b.u*(1+b.ρ)*(b.S-1) := by
  have he := h.correction_eq (-1)
  unfold Positive.correction at he
  linarith only [he]

theorem alpha_eq (h : Positive.Represents p b) : (1+p.A)*p.α= -b.u*(b.ρ-p.A)*(p.A+b.S) := by
  rw [h.shift_eq,Positive.Profile.d,h.A]

theorem SourceDomain.ratio (d : SourceDomain p b) (hp : p.saddleRange)
    (s : SinhPair.Strip (index p) p.A) : b.ρ < 2*p.A := by
  rcases le_or_gt p.A (index p) with ha | ha
  · have hv : 9*index p ≤ 16*p.A := by linarith only [s.left,s.lower]
    have hu : Real.sqrt (index p*p.A) ≤ 4/3*p.A := by
      rw [Real.sqrt_le_iff]
      exact ⟨by linarith only [hp.1],by linarith only [mul_le_mul_of_nonneg_right hv hp.1.le]⟩
    linarith only [d.lower ha,hu]
  exact d.upper ha

theorem strip_level (hp : p.saddleRange) (h : Positive.Represents p b)
    (s : SinhPair.Strip (index p) p.A) :
    -13/500 < level p ∧ (39/20 < index p → -(2-index p)/40 < level p) := by
  have hq := h.q ▸ b.q_pos
  have hk : 0 < p.k := sub_pos.mpr (h.q ▸ b.q_lt)
  have hm := s.m_pos
  have hA := hp.1
  have ht : 0 < index p*(1+p.A)^2 := by positivity
  rw [level_eq hp hq hk,lt_div_iff₀ ht]
  constructor
  · have he := mul_le_mul s.lower.le (show (23/10)^2 ≤ (1+p.A)^2 by nlinarith only [s.A_lower])
      (by norm_num) hm.le
    linarith only [he,s.left,s.lower]
  intro hu
  rw [lt_div_iff₀ ht]
  have ha : 193/100 < p.A := by linarith only [hu,s.left]
  have he : 16 < index p*(1+p.A)^2 := by
    linarith only [mul_le_mul hu.le (show (293/100)^2 ≤ (1+p.A)^2 by nlinarith only [ha])
      (by norm_num) hm.le]
  linarith only [s.left,mul_lt_mul_of_pos_left he (sub_pos.mpr s.upper)]

theorem strip_denominator (hp : p.saddleRange) (h : Positive.Represents p b) (hd : 0 < b.d)
    (s : SinhPair.Strip (index p) p.A) (hr : b.ρ < 2*p.A) :
    47/50*(1+p.A) < stripV p b ∧ -1/25 < etaZero p b ∧
      (39/20 < index p → -(2-index p)/20 < etaZero p b) := by
  have ha : p.A < b.ρ := h.A ▸ sub_pos.mp hd
  have hg : b.ρ-p.A < 2/3*(1+p.A) := by linarith only [hr,s.right]
  have hv := mul_lt_mul_of_pos_right s.right (sub_pos.mpr ha)
  have hu := strip_level hp h s
  have hu' : 0 < 1+b.ρ := by linarith only [b.ρ_pos]
  have ht := mul_lt_mul_of_pos_right hu.1 hu'
  have hV : 47/50*(1+p.A) < stripV p b := by
    unfold stripV; linarith only [ht,hg,hv,hp.1]
  have he : 0 < stripV p b := by linarith only [hV,hp.1]
  refine ⟨hV,?_,?_⟩
  · unfold etaZero stripU
    rw [lt_div_iff₀ he]
    linarith only [hV,ht,hg,hp.1]
  intro hm
  unfold etaZero stripU
  rw [lt_div_iff₀ he]
  have hδ := sub_pos.mpr s.upper
  linarith only [mul_lt_mul_of_pos_right (hu.2 hm) hu',ha,
    mul_lt_mul_of_pos_left hV hδ,mul_lt_mul_of_pos_left hg hδ,
    mul_pos hδ (show 0 < 1+p.A by linarith only [hp.1])]

theorem strip_source (hp : p.saddleRange) (h : Positive.Represents p b)
    (hd : 0 < b.d) (dom : SourceDomain p b) (s : SinhPair.Strip (index p) p.A)
    {a : Plane} (hr : RegularNest p a) (hn : ¬ (p.field.nest a).Subsingleton) :
    etaZero p b < 1/b.S := by
  have hq := h.q ▸ b.q_pos
  have hk : 0 < p.k := sub_pos.mpr (h.q ▸ b.q_lt)
  have ht := (strip_denominator hp h hd s (dom.ratio hp s)).1
  have he : 0 < stripV p b := by linarith only [ht,hp.1]
  have hS : 1 < b.S := by
    have hh := dom.cutoff
    rw [cutoff_eq h] at hh
    nlinarith only [hh,s.lower]
  have hF : F p p.A ≤ 0 := by
    apply initial_nonpos hp hq hk
    apply le_trans _ (show 1 ≤ p.A by linarith only [s.A_lower])
    rw [div_le_one (by positivity),Params.k]
    linarith only [hq]
  rw [etaZero,div_lt_div_iff₀ he b.S_pos,one_mul]
  by_contra! hf
  apply hn
  apply hr.of_duration
  right
  apply duration_of_crossings hp h hd hF
  intro l n w hw
  apply crossing_of_decrease hp h hd hS w hw
  by_contra! hy
  have hD := SinhPair.level_le hp dom.q hk (show 1 ≤ index p by linarith only [s.lower]) w hy
  have hT := SinhPair.pole_cut hp dom.q hk s w hy
  have hα := shift_residue h hd
  have hβ := beta_pos h hS
  have hSd : S p l < S p n := Real.rpow_lt_rpow w.pos.le (w.lower.trans w.upper) hk
  have hg := w.gap hp hq hk
  rw [hw,sub_self] at hg
  have hgap := (mul_eq_zero.mp hg.symm).resolve_left (sub_pos.mpr hSd).ne'
  unfold dividedGap at hgap
  have hv : 0 < b.u-p.β*level p+p.α/100 := by
    rw [h.u_eq]
    linarith only [hgap,mul_lt_mul_of_neg_left hT hα,mul_le_mul_of_nonneg_left hD hβ.le]
  have hid : (1+p.A)*(b.u-p.β*level p+p.α/100)=b.u*(stripV p b-stripU p b*b.S) := by
    unfold stripU stripV
    linear_combination -(level p)*(beta_eq h) + (1/100)*(alpha_eq h)
  have hpos := mul_pos (show 0 < 1+p.A by linarith only [hp.1]) hv
  rw [hid] at hpos
  exact (sub_pos.mp (pos_of_mul_pos_right hpos b.u_pos.le)).not_ge hf

/-- All three restrictions of Lemma 7.9. -/
structure SourceBounds (p : Params) (b : Positive.Profile) : Prop extends SourceDomain p b where
  sharp : 5/3 ≤ index p → 1/2 < p.A → sharpShift p b
  strip : SinhPair.Strip (index p) p.A → etaZero p b < 1/b.S

theorem source_bounds (hp : p.saddleRange) (hc : 1+4*p.k*p.C < 0)
    (h : Positive.Represents p b) (hd : 0 < b.d) {m : Plane} (hr : RegularNest p m)
    (hn : ¬ (p.field.nest m).Subsingleton) : SourceBounds p b := by
  let dom := source_domain hp hc h hd hr hn
  exact ⟨dom,fun hm ha => sharp_source hp h hd dom hm ha hr hn,
    fun s => strip_source hp h hd dom s hr hn⟩

end
end FourCycles.One
