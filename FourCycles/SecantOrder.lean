module

public import FourCycles.SecantWeight

@[expose] public section

/-! # Decrease of the paired secant at a positive value, Lemma 7.5 -/

namespace FourCycles.One
open Set Filter Saddle
open scoped Topology
noncomputable section
variable {p : Params} {l n : ℝ}

def secant (p : Params) (d y : ℝ) := J p y+d*S p y
def secantD (p : Params) (d y : ℝ) := Jd p y+d*Sd p y

theorem secant_deriv {x : ℝ} (hx : 0 < x) (d : ℝ) :
    HasDerivAt (secant p d) (secantD p d x) x :=
  (J_deriv p hx).add ((S_deriv p hx).const_mul d)

theorem secant_strict {x : ℝ} (hx : 0 < x) (d : ℝ) :
    HasStrictDerivAt (secant p d) (secantD p d x) x := by
  refine hasStrictDerivAt_of_hasDerivAt_of_continuousAt ?_ ?_
  · filter_upwards [eventually_gt_nhds hx] with y hy
    exact secant_deriv hy d
  unfold secantD Jd Sd
  have h := (S_deriv p hx).continuousAt
  fun_prop (disch := positivity)

theorem secant_rate {x : ℝ} (hx : 0 < x) (d : ℝ) :
    secantD p d x = S p x/x*(p.k*d+(1-frac x)*(p.k-frac x)) := by
  unfold secantD Jd Sd frac
  field_simp
  unfold Params.k
  ring

theorem Pair.secant_eq (h : Pair p l n) (hk : 0 < p.k) :
    secant p (-D p l n) l = secant p (-D p l n) n := by
  have hs : S p l < S p n := Real.rpow_lt_rpow h.pos.le (h.lower.trans h.upper) hk
  have := sub_pos.mpr hs
  unfold secant D
  field_simp
  ring

theorem secant_roots {d : ℝ} (h : Pair p l n) (he : secant p d l = secant p d n)
    (hk : 0 < p.k) (hd : 0 < d) :
    ∃ a c : ℝ, frac l < a ∧ a < frac n ∧ p.k < a ∧ p.k < c ∧ c < 1 ∧
      a+c=1+p.k ∧ ∀ z, p.k*d+(1-z)*(p.k-z) = (a-z)*(c-z) := by
  have hc : ContinuousOn (secant p d) (Icc l n) :=
    fun x hx => (secant_deriv (h.pos.trans_le hx.1) d).continuousAt.continuousWithinAt
  obtain ⟨x,hx,hzero⟩ := exists_deriv_eq_zero (h.lower.trans h.upper) hc he
  have hx' := h.pos.trans hx.1
  rw [(secant_deriv hx' d).deriv,secant_rate hx' d] at hzero
  have he' := (mul_eq_zero.mp hzero).resolve_left (div_pos (S_pos p hx') hx').ne'
  let a := frac x
  let c := 1+p.k-a
  have h₁ : a < 1 := frac_lt hx'
  have h₂ : p.k < a := sub_neg.mp (neg_of_mul_neg_right
    (show (1-a)*(p.k-a)<0 by linarith only [he',mul_pos hk hd]) (sub_nonneg.mpr h₁.le))
  refine ⟨a,c,frac_mono h.pos hx.1,frac_mono hx' hx.2,h₂,by unfold c; linarith,
    by unfold c; linarith,by unfold c; ring,?_⟩
  intro z
  unfold c a
  linear_combination he'

def level (p : Params) := (1-p.p)*(p.p-p.k)/p.k
def threshold (p : Params) := 2*(1+p.k)/5

theorem secant_test (hp : p.saddleRange) (hk : 0 < p.k) (h : Pair p l n)
    {d : ℝ} (hd : 0 < d) (he : secant p d l = secant p d n)
    (ht : threshold p ≤ p.p ∨ d ≤ level p) :
    secantD p d l/heightD p l < secantD p d n/heightD p n := by
  obtain ⟨a,c,hl,hn,hka,hkc,hc,hs,hfac⟩ := secant_roots h he hk hd
  have hm {x : ℝ} (hx : 0 < x) : secantD p d x = lobeD p a (fun z => c-z) x := by
    rw [secant_rate hx d, hfac]
    unfold lobeD
    ring
  have hv {x : ℝ} (hx : 0 < x) : -secantD p d x = lobeD p a (fun z => z-c) x := by
    rw [hm hx]
    unfold lobeD
    ring
  rcases lt_or_ge (frac n) c with hu | hu
  · let s : Lobe p l n :=
      { a := a
        U := secant p d
        G := fun z => c-z
        hl := h.pos
        hn := h.lower.trans h.upper
        lower := hl
        upper := hn
        eq := he
        smooth := fun _ hx => by rw [← hm hx]; exact secant_strict hx d
        weight := by
          intro x hx
          rcases hx.2.eq_or_lt with rfl | hg
          · exact sub_pos.mpr hu
          exact sub_pos.mpr ((frac_mono (h.pos.trans_le hx.1) hg).trans hu) }
    let w : MaxLobe s :=
      { c := c
        d := d
        d_pos := hd
        n_lt := hu
        last := hc
        G := rfl
        U := by
          intro x hx
          change secant p d x = _
          unfold secant J frac
          field_simp; ring }
    have ha : a ≤ p.p ∨ 2*c ≤ 3*a := by
      rcases le_or_gt a p.p with ha | ha
      · exact .inl ha
      rcases ht with ht | ht
      · right; unfold threshold at ht; linarith
      have h₁ := (le_div_iff₀ hk).mp ht
      have h₂ := mul_pos (sub_pos.mpr ha) (sub_pos.mpr (ha.trans (hn.trans hu)))
      linarith only [h₁,h₂,hfac p.p]
    have hh := w.maximum hp h ha
    change lobeD p a (fun z => c-z) l/heightD p l <
      lobeD p a (fun z => c-z) n/heightD p n at hh
    rwa [← hm h.pos,← hm h.high] at hh
  rcases lt_or_ge c (frac l) with hw | hw
  · let s : Lobe p l n :=
      { a := a
        U := -secant p d
        G := fun z => z-c
        hl := h.pos
        hn := h.lower.trans h.upper
        lower := hl
        upper := hn
        eq := congrArg Neg.neg he
        smooth := fun _ hx => by rw [← hv hx]; exact (secant_strict hx d).neg
        weight := by
          intro x hx
          rcases hx.1.eq_or_lt with rfl | hg
          · exact sub_pos.mpr hw
          exact sub_pos.mpr (hw.trans (frac_mono h.pos hg)) }
    have hi : StrictMonoOn s.H (Icc l n) := by
      intro x hx y hy hxy
      have hx' := h.pos.trans_le hx.1
      have hz := frac_mono hx' hxy
      have hg : 0 < frac x-c := s.weight _ hx
      have h₁ := frac_pos hx'
      have h₂ := frac_pos (hx'.trans hxy)
      change (frac x)^2*(frac x-c)<(frac y)^2*(frac y-c)
      gcongr
    have hh := s.minimum hp h hi
    change lobeD p a (fun z => z-c) n/heightD p n <
      lobeD p a (fun z => z-c) l/heightD p l at hh
    rwa [← hv h.pos,← hv h.high,neg_div,neg_div,neg_lt_neg_iff] at hh
  have hdl := heightD_left p h.pos h.lower
  have hdn := heightD_right p h.high h.upper
  rw [secant_rate h.pos,secant_rate h.high,hfac,hfac]
  have h₁ := div_pos (S_pos p h.pos) h.pos
  have h₂ := div_pos (S_pos p h.high) h.high
  have hl' := sub_pos.mpr hl
  have hn' := sub_neg.mpr hn
  rcases hw.eq_or_lt with hw | hw
  · have hu' : c < frac n := hw ▸ hl.trans hn
    rw [← hw,sub_self,mul_zero,mul_zero,zero_div]
    exact div_pos (mul_pos h₂ (mul_pos_of_neg_of_neg hn' (sub_neg.mpr (hl.trans hn)))) hdn
  exact (div_neg_of_pos_of_neg (mul_pos h₁ (mul_pos hl' (sub_pos.mpr hw))) hdl).trans_le
    (div_nonneg (mul_nonneg h₂.le (mul_nonneg_of_nonpos_of_nonpos hn'.le (sub_nonpos.mpr hu))) hdn.le)

def DStar (p : Params) (t : ℝ) := -D p (left p t) (right p t)

theorem secant_deriv_iff (hp : p.saddleRange) (hk : 0 < p.k) (h : Pair p l n) :
    deriv (DStar p) (height p l) < 0 ↔
      secantD p (-D p l n) l/heightD p l < secantD p (-D p l n) n/heightD p n := by
  have hs : S p l < S p n := Real.rpow_lt_rpow h.pos.le (h.lower.trans h.upper) hk
  have hs' := sub_pos.mpr hs
  let t := height p l
  have hL := Saddle.left_deriv p hp h.pos h.lower
  have hN := Saddle.right_deriv p hp h.upper
  rw [← h.equal] at hN
  obtain ⟨hl,hn⟩ := h.final hp
  have hd₁ := ((J_deriv p h.high).comp_of_eq t hN hn.symm).sub
    ((J_deriv p h.pos).comp_of_eq t hL hl.symm)
  have hd₂ := ((S_deriv p h.high).comp_of_eq t hN hn.symm).sub
    ((S_deriv p h.pos).comp_of_eq t hL hl.symm)
  have hδ := (hd₁.div hd₂ (by
    simpa only [t,Pi.sub_apply,Function.comp_apply,hl,hn] using hs'.ne')).neg
  change HasDerivAt (DStar p) _ t at hδ
  simp only [t,Pi.sub_apply,Function.comp_apply,hl,hn,← div_eq_mul_inv] at hδ
  rw [hδ.deriv,neg_neg_iff_pos,div_pos_iff_of_pos_right (sq_pos_of_pos hs')]
  have hd' : D p l n * (S p n-S p l) = J p n-J p l := div_mul_cancel₀ _ hs'.ne'
  rw [← hd']
  unfold secantD
  simp only [div_eq_mul_inv]
  constructor
  · intro hu
    apply lt_of_mul_lt_mul_right _ hs'.le
    linarith only [hu]
  intro hu
  linarith only [mul_lt_mul_of_pos_right hu hs']

/-- Lemma 7.5. The initial secant is `level p`, and the radius
threshold is written in the fraction p(A). -/
theorem secant_decreases (hp : p.saddleRange) (hk : 0 < p.k) (h : Pair p l n)
    (hD : D p l n < 0) (ht : threshold p ≤ p.p ∨ -D p l n ≤ level p) :
    deriv (DStar p) (height p l) < 0 := by
  exact (secant_deriv_iff hp hk h).mpr (secant_test hp hk h (neg_pos.mpr hD) (h.secant_eq hk) ht)

theorem threshold_eq (hp : p.saddleRange) (hq : 0 < p.q) (hk : 0 < p.k) :
    threshold p ≤ p.p ↔ 2*(1+2*index p)/(3+index p) ≤ p.A := by
  have hA := hp.1
  have hm : 0 < index p := div_pos hk hq
  unfold threshold Params.p
  rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  unfold index
  field_simp
  unfold Params.k
  constructor <;> intro h <;> linarith only [h]

theorem level_eq (hp : p.saddleRange) (hq : 0 < p.q) (hk : 0 < p.k) :
    level p = (p.A-index p)/(index p*(1+p.A)^2) := by
  have hA := hp.1
  unfold level Params.p index
  field_simp
  unfold Params.k
  ring

end
end FourCycles.One
