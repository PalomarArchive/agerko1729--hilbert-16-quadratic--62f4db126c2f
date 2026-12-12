module

public import FourCycles.PairPos

@[expose] public section

/-! # The secant test in Lemma 5.2 -/

namespace FourCycles.Saddle
open Set
noncomputable section
variable {p : Params}

theorem secant_bounds (hp : p.saddleRange) (hk : 0 < p.k) {l n : ℝ} (hl : 0 < l) (hlA : l < p.A) (hAn : p.A < n) :
    D p l n < 1 / (1 + n) ∧ 1 / (1 + n) < 1 / (n - p.A) ∧ 1 / (n - p.A) < T p l n := by
  have hn := hp.1.trans hAn
  have hs : 0 < S p n - S p l := sub_pos.mpr (Real.rpow_lt_rpow hl.le (hlA.trans hAn) hk)
  have hsl := S_pos p hl
  refine ⟨?_, one_div_lt_one_div_of_lt (sub_pos.mpr hAn) (by linarith [hp.1]), ?_⟩
  · rw [D, div_lt_iff₀ hs]
    have h₁ := div_lt_div_of_pos_left hsl (show 0 < 1 + l by linarith)
      (show 1 + l < 1 + n by linarith)
    unfold J
    simp only [div_eq_mul_inv] at h₁ ⊢
    linarith only [h₁]
  · rw [T, lt_div_iff₀ hs]
    have h₁ := div_pos hsl (sub_pos.mpr hAn)
    have h₂ := div_neg_of_pos_of_neg hsl (sub_neg.mpr hlA)
    unfold pole
    simp only [div_eq_mul_inv] at h₁ h₂ ⊢
    linarith only [h₁, h₂]


theorem Shape.exists_level (hk : 0 < p.k) {d : ℝ} (h₀ : 0 < d) (h₁ : d < 1) :
    ∃ w : Shape p, 1 < w.c ∧ p.f w.b = d := by
  have hhi : p.f (min p.k 1) = 0 := by
    rcases le_total p.k 1 with h | h
    · simp [min_eq_left h,Params.f]
    · simp [min_eq_right h,Params.f]
  have hlo : p.f 0 = 1 := by simp [Params.f,hk.ne']
  have hc : Continuous p.f := by unfold Params.f; fun_prop
  obtain ⟨b,hb,he⟩ := intermediate_value_Icc' (le_min hk.le zero_le_one)
    hc.continuousOn (show d ∈ Icc _ _ by rw [hhi,hlo]; exact ⟨h₀.le,h₁.le⟩)
  have hl : 0 < b := lt_of_le_of_ne hb.1 (by intro h; rw [← h,hlo] at he; linarith)
  have hu : b < min p.k 1 := lt_of_le_of_ne hb.2 (by intro h; rw [h,hhi] at he; linarith)
  rw [lt_min_iff] at hu
  exact ⟨⟨b,hl,hu.2,hu.1.le⟩,by change 1 < 1+p.k-b; linarith [hu.1],he⟩

theorem Shape.f_le (w : Shape p) {x : ℝ} (hl : w.b ≤ x) (hu : x ≤ 1) : p.f x ≤ p.f w.b := by
  have hk := w.pos.trans_le w.kin
  unfold Params.f
  rw [div_le_div_iff_of_pos_right hk]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ 1+p.k-w.b-x by linarith [w.kin])]

theorem Shape.UD_eq (w : Shape p) {y : ℝ} (hy : 0 < y) :
    w.UD y = Jd p y - p.f w.b * Sd p y :=
  (w.derivative hy).unique ((J_deriv p hy).sub ((S_deriv p hy).const_mul (p.f w.b)))

/-- Unnormalized derivative of the difference of two secants.
The omitted normalization factor is S(n) - S(l). -/
def test (p : Params) (g : ℝ → ℝ) (l n d : ℝ) : ℝ :=
  (g n - d*Sd p n) / heightD p n - (g l - d*Sd p l) / heightD p l

theorem D_drop (hp : p.saddleRange) (hk : 0 < p.k) {l n : ℝ} (hl : 0 < l)
    (hlA : l < p.A) (hAn : p.A < n) (he : height p l = height p n)
    (hd : 0 < D p l n) (hh : D p l n < p.f p.p ∨ p.p ≤ p.pStar) :
    test p (Jd p) l n (D p l n) < 0 := by
  have hn := hp.1.trans hAn
  have hs : 0 < S p n - S p l := sub_pos.mpr (Real.rpow_lt_rpow hl.le (hlA.trans hAn) hk)
  have hu := (secant_bounds hp hk hl hlA hAn).1
  have hb := hu.trans (show 1/(1+n)<1 from (div_lt_one (by linarith)).mpr (by linarith))
  obtain ⟨w,hc,hb⟩ := Shape.exists_level hk hd hb
  have heq : w.U l = w.U n := by
    unfold Shape.U
    rw [hb]
    have hm := div_mul_cancel₀ (J p n - J p l) hs.ne'
    change D p l n * (S p n - S p l) = _ at hm
    linarith only [hm]
  have hp' : p.p < w.b := by
    by_contra! h
    rcases hh with h₁ | h₂
    · exact h₁.not_ge ((w.f_le h (z_mem hp.1).2.le).trans_eq hb)
    have hsig : 3*w.b ≤ 2*w.c := by unfold Params.pStar at h₂; unfold Shape.c; linarith
    obtain ⟨s,hs⟩ := w.peak.pair_of_eq hl (hlA.trans hAn) heq
    have hf := w.small hp s hc hsig h
    rw [Shape.Δ,hs,he,sub_self] at hf
    exact lt_irrefl _ hf
  have h := w.slopes hp hl hlA hAn he heq hc hp'
  rw [w.UD_eq hn,w.UD_eq hl,hb] at h
  exact sub_neg.mpr h

theorem poleD_lt (hk : 0 < p.k) {y d : ℝ} (hy : 0 < y) (hA : y ≠ p.A)
    (hd : 1/(y-p.A) < d) : poleD p y < d * Sd p y := by
  have hs := S_pos p hy
  have he := sub_ne_zero.mpr hA
  have hg : poleD p y = 1/(y-p.A) * Sd p y - S p y / (y-p.A)^2 := by
    unfold poleD Sd
    field_simp
    unfold Params.k; ring
  rw [hg]
  exact (sub_lt_self _ (div_pos hs (sq_pos_of_ne_zero he))).trans
    (mul_lt_mul_of_pos_right hd (div_pos (mul_pos hk hs) hy))

theorem T_drop (hp : p.saddleRange) (hk : 0 < p.k) {l n : ℝ} (hl : 0 < l) (hlA : l < p.A)
    (hAn : p.A < n) : 0 < T p l n ∧ test p (poleD p) l n (T p l n) < 0 := by
  have hn := hp.1.trans hAn
  have hh := (secant_bounds hp hk hl hlA hAn).2.2
  have hu := (one_div_pos.mpr (sub_pos.mpr hAn)).trans hh
  have he := poleD_lt hk hn hAn.ne' hh
  have hi := poleD_lt hk hl hlA.ne ((one_div_neg.mpr (sub_neg.mpr hlA)).trans hu)
  exact ⟨hu,sub_neg.mpr ((div_neg_of_neg_of_pos (sub_neg.mpr he) (heightD_right p hn hAn)).trans
    (div_pos_of_neg_of_neg (sub_neg.mpr hi) (heightD_left p hl hlA)))⟩

def secant (p : Params) (G : ℝ → ℝ) (t : ℝ) :=
  (G (right p t) - G (left p t)) / (S p (right p t) - S p (left p t))

theorem secant_deriv (hp : p.saddleRange) (hk : 0 < p.k) {l n : ℝ} (hl : 0 < l)
    (hlA : l < p.A) (hAn : p.A < n) (he : height p l = height p n)
    {G g : ℝ → ℝ} (h₁ : HasDerivAt G (g l) l) (h₂ : HasDerivAt G (g n) n) :
    HasDerivAt (secant p G)
      (test p g l n ((G n - G l) / (S p n - S p l)) / (S p n - S p l)) (height p n) := by
  have hn := hp.1.trans hAn
  have hs : 0 < S p n - S p l := sub_pos.mpr (Real.rpow_lt_rpow hl.le (hlA.trans hAn) hk)
  have hi := left_deriv p hp hl hlA
  rw [he] at hi
  have ho := right_deriv p hp hAn
  have hi' := left_inv p hp hl hlA.le
  rw [he] at hi'
  have ho' := right_inv p hp hAn.le
  have hG := (h₂.comp_of_eq _ ho ho'.symm).sub (h₁.comp_of_eq _ hi hi'.symm)
  have hS := ((S_deriv p hn).comp_of_eq _ ho ho'.symm).sub ((S_deriv p hl).comp_of_eq _ hi hi'.symm)
  have hd := hG.div hS (by simp only [Pi.sub_apply,Function.comp_apply,hi',ho']; exact hs.ne')
  simp only [Pi.sub_apply,Function.comp_apply,hi',ho'] at hd
  convert! hd using 1
  have hi'' := (heightD_left p hl hlA).ne
  have ho'' := (heightD_right p hn hAn).ne'
  unfold test
  field_simp
  ring

/-- Both strict derivative tests of Lemma 5.2 at positive height. -/
theorem secant_drop (hp : p.saddleRange) (hk : 0 < p.k) {l n : ℝ} (hl : 0 < l)
    (hlA : l < p.A) (hAn : p.A < n) (he : height p l = height p n) :
    deriv (secant p (pole p)) (height p n) < 0 ∧
      (0 < D p l n → D p l n < p.f p.p ∨ p.p ≤ p.pStar →
        deriv (secant p (J p)) (height p n) < 0) := by
  have hn := hp.1.trans hAn
  have hs : 0 < S p n - S p l := sub_pos.mpr (Real.rpow_lt_rpow hl.le (hlA.trans hAn) hk)
  constructor
  · rw [(secant_deriv hp hk hl hlA hAn he (pole_deriv p hl hlA.ne) (pole_deriv p hn hAn.ne')).deriv]
    exact div_neg_of_neg_of_pos (T_drop hp hk hl hlA hAn).2 hs
  intro hd hh
  rw [(secant_deriv hp hk hl hlA hAn he (J_deriv p hl) (J_deriv p hn)).deriv]
  exact div_neg_of_neg_of_pos (D_drop hp hk hl hlA hAn he hd hh) hs
end
end FourCycles.Saddle
