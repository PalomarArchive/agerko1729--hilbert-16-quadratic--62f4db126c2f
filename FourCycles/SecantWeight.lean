module

public import FourCycles.SecantPeak

@[expose] public section

/-! # Weighted peak tests for both extrema of a secant (§7.2) -/

namespace FourCycles.One
open Set Filter Saddle
open scoped Topology
noncomputable section
variable {p : Params} {l n : ℝ}

def lobeD (p : Params) (a : ℝ) (G : ℝ → ℝ) (y : ℝ) :=
  (a-frac y)*G (frac y)*S p y/y

structure Lobe (p : Params) (l n : ℝ) where
  a : ℝ
  U : ℝ → ℝ
  G : ℝ → ℝ
  hl : 0 < l
  hn : l < n
  lower : frac l < a
  upper : a < frac n
  eq : U l = U n
  smooth : ∀ y, 0 < y → HasStrictDerivAt U (lobeD p a G y) y
  weight : ∀ y ∈ Icc l n, 0 < G (frac y)

namespace Lobe
variable (s : Lobe p l n)

def B := s.a/(1-s.a)
def d := lobeD p s.a s.G
def H (y : ℝ) := (frac y)^2 * s.G (frac y)

theorem a0 : 0 < s.a := (frac_pos s.hl).trans s.lower
theorem a1 : s.a < 1 := s.upper.trans (frac_lt (s.hl.trans s.hn))
theorem B0 : 0 < s.B := div_pos s.a0 (sub_pos.mpr s.a1)
theorem frac_B : frac s.B = s.a := by
  have := sub_pos.mpr s.a1
  unfold frac B; field_simp; ring
theorem low : l < s.B := by
  have h := s.lower
  rw [frac,div_lt_iff₀ (by linarith [s.hl])] at h
  exact (lt_div_iff₀ (sub_pos.mpr s.a1)).mpr (by linarith only [h])
theorem high : s.B < n := by
  have h := s.upper
  rw [frac,lt_div_iff₀ (by linarith [s.hl,s.hn])] at h
  exact (div_lt_iff₀ (sub_pos.mpr s.a1)).mpr (by linarith only [h])

def span : PeakSpan l n where
  B := s.B
  U := s.U
  d := s.d
  hl := s.hl
  lower := s.low
  upper := s.high
  eq := s.eq
  smooth := s.smooth
  increasing x hx := by
    have hp := s.hl.trans_le hx.1
    have h := frac_mono hp hx.2
    rw [s.frac_B] at h
    exact div_pos (mul_pos (mul_pos (sub_pos.mpr h) (s.weight x ⟨hx.1,hx.2.le.trans s.high.le⟩))
      (S_pos p hp)) hp
  decreasing x hx := by
    have hp := s.B0.trans hx.1
    have h := frac_mono s.B0 hx.1
    rw [s.frac_B] at h
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr h)
      (s.weight x ⟨s.low.le.trans hx.1.le,hx.2⟩)) (S_pos p hp)) hp

theorem Hpos {x : ℝ} (hx : x ∈ Icc l n) : 0 < s.H x :=
  mul_pos (sq_pos_of_pos (frac_pos (s.hl.trans_le hx.1))) (s.weight x hx)

def weighted (hp : p.saddleRange) : PeakWeight p s.span where
  a := s.a
  eq := s.frac_B
  H := s.H
  pos _ hx := s.Hpos hx
  rate x hx he := by
    have h := s.hl.trans_le hx.1
    have hf := frac_pos h
    have hA := hp.1
    have hG := s.weight x hx
    have ha : frac x ≠ s.a := by
      rcases he.lt_or_gt with ho | ho
      · exact ((frac_mono h ho).trans_eq s.frac_B).ne
      exact (s.frac_B.symm.trans_lt (frac_mono s.B0 ho)).ne'
    change heightD p x = -s.d x*(1+p.A)*shift p s.a x/s.H x
    unfold heightD d lobeD H shift
    field_simp
    unfold frac Params.p
    field_simp
    ring

theorem minimum (hp : p.saddleRange) (h : Pair p l n) (hs : StrictMonoOn s.H (Icc l n)) :
    s.d n / heightD p n < s.d l / heightD p l := by
  apply (s.weighted hp).below hp h
  intro t ht
  have hv := s.span.interior ht
  have ht' : t ∈ Icc l n := ⟨(s.low.trans ht.1).le,ht.2.le⟩
  have hv' : s.span.partner t ∈ Icc l n := ⟨hv.1.le,(hv.2.trans s.high).le⟩
  have hl := left_mem_Icc.mpr s.hn.le
  have hn := right_mem_Icc.mpr s.hn.le
  change 1 < s.H t/s.H (s.span.partner t) ∧
    s.H t/s.H (s.span.partner t) < s.H n/s.H (s.span.partner n)
  rw [s.span.endpoint]
  exact ⟨(one_lt_div (s.Hpos hv')).mpr (hs hv' ht' (hv.2.trans ht.1)),
    (div_lt_div_of_pos_right (hs ht' hn ht.2) (s.Hpos hv')).trans
      (div_lt_div_of_pos_left (s.Hpos hn) (s.Hpos hl) (hs hl hv' hv.1))⟩

end Lobe

/-! ## Variation of the two weights at a maximum -/

structure MaxLobe (s : Lobe p l n) where
  c : ℝ
  d : ℝ
  d_pos : 0 < d
  n_lt : frac n < c
  last : c < 1
  G : s.G = fun x => c-x
  U : ∀ y, 0 < y → s.U y = (1+d-frac y)*S p y

namespace MaxLobe
variable {s : Lobe p l n} (w : MaxLobe s)

def ν (x : ℝ) := (2*w.c-3*x)/(s.a-x)
def κ (x : ℝ) := ((1-x)/(w.c-x))*((1+w.d-x)/(w.c-x))
def ψ (x : ℝ) := w.ν x*w.κ x
def diff (t : ℝ) := w.ψ (frac (s.span.partner t))-w.ψ (frac t)

theorem Kpos {x : ℝ} (hx : x < w.c) : 0 < w.κ x := by
  have h₁ := hx.trans w.last
  have h₂ : x < 1+w.d := by linarith [w.d_pos]
  unfold κ; positivity

theorem Kinc {x y : ℝ} (hxy : x < y) (hy : y < w.c) : w.κ x < w.κ y := by
  have he (a : ℝ) (h : 1 ≤ a) : (a-x)/(w.c-x) < (a-y)/(w.c-y) := by
    rw [div_lt_div_iff₀ (sub_pos.mpr (hxy.trans hy)) (sub_pos.mpr hy)]
    linarith only [mul_pos (sub_pos.mpr hxy) (sub_pos.mpr (w.last.trans_le h))]
  have h := hy.trans w.last
  exact mul_lt_mul (he _ le_rfl) (he _ (by linarith [w.d_pos])).le
    (div_pos (by linarith [w.d_pos]) (sub_pos.mpr (hxy.trans hy)))
    (div_nonneg (by linarith) (sub_nonneg.mpr hy.le))

theorem negative {x y : ℝ} (h : 2*w.c ≤ 3*s.a) (hx : x < s.a) (hy : s.a < y) (hc : y < w.c) :
    w.ψ x < w.ψ y := by
  have h₁ : w.ν x ≤ 3 := (div_le_iff₀ (sub_pos.mpr hx)).mpr (by linarith)
  have h₂ : 3 ≤ w.ν y := (le_div_iff_of_neg (sub_neg.mpr hy)).mpr (by linarith)
  exact (mul_le_mul_of_nonneg_right h₁ (w.Kpos (hx.trans (hy.trans hc))).le).trans_lt
    ((mul_lt_mul_of_pos_left (w.Kinc (hx.trans hy) hc) (by norm_num)).trans_le
      (mul_le_mul_of_nonneg_right h₂ (w.Kpos hc).le))

theorem later {x y X Y : ℝ} (hx : X < x) (h : x < s.a) (h' : s.a < y) (hy : y < Y)
    (hY : Y < w.c) (he : w.ψ x ≤ w.ψ y) : w.ψ X < w.ψ Y := by
  rcases le_or_gt (2*w.c) (3*s.a) with hh | hh
  · exact w.negative hh (hx.trans h) (h'.trans hy) hY
  have hL : 0 < w.ν X := div_pos (by linarith) (by linarith)
  have h₁ : w.ν X < w.ν x := by
    unfold ν
    rw [div_lt_div_iff₀ (sub_pos.mpr (hx.trans h)) (sub_pos.mpr h)]
    linarith only [mul_pos (sub_pos.mpr hx) (sub_pos.mpr hh)]
  have h₂ : w.ν y < w.ν Y := by
    unfold ν
    rw [show s.a-y = -(y-s.a) by ring,show s.a-Y = -(Y-s.a) by ring,div_neg,div_neg,
      neg_lt_neg_iff,div_lt_div_iff₀ (by linarith) (by linarith)]
    linarith only [mul_pos (sub_pos.mpr hy) (sub_pos.mpr hh)]
  have h₃ := w.Kpos (hy.trans hY)
  have h₄ := w.Kpos (h.trans (h'.trans (hy.trans hY)))
  have hR := pos_of_mul_pos_left ((mul_pos (hL.trans h₁) h₄).trans_le he) h₃.le
  exact (mul_lt_mul h₁ (w.Kinc hx (by linarith)).le (w.Kpos (by linarith)) (hL.trans h₁).le).trans_le
    (he.trans (mul_lt_mul h₂ (w.Kinc hy hY).le h₃ (hR.trans h₂).le).le)

theorem Hd {x : ℝ} (hx : 0 < x) :
    HasDerivAt s.H (frac x*(2*w.c-3*frac x)/(1+x)^2) x := by
  have hz : HasDerivAt frac (1/(1+x)^2) x := by
    convert! (hasDerivAt_id x).div ((hasDerivAt_id x).const_add 1) (by change 1 + x ≠ 0; positivity) using 1
    simp only [id_eq]; ring
  have he : s.H = fun y => (frac y)^2*(w.c-frac y) := by funext y; rw [Lobe.H,w.G]
  rw [he]
  convert! (hz.pow 2).mul ((hasDerivAt_const x w.c).sub hz) using 1
  simp only [Pi.sub_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring

include w in
theorem value_pos {x : ℝ} (hx : 0 < x) : 0 < s.U x := by
  rw [w.U x hx]
  exact mul_pos (by linarith [frac_lt hx,w.d_pos]) (S_pos p hx)

theorem relative_deriv {x : ℝ} (hx : 0 < x) (ha : frac x ≠ s.a) (hc : frac x < w.c) :
    HasDerivAt s.H (s.H x * (s.d x / s.U x) * w.ψ (frac x)) x := by
  convert! w.Hd hx using 1
  have h₁ := S_pos p hx
  have h₂ := sub_ne_zero.mpr ha.symm
  have h₃ : 0 < 1+w.d-frac x := by linarith [frac_lt hx,w.d_pos]
  have h₄ := sub_pos.mpr hc
  rw [w.U x hx]
  unfold Lobe.H Lobe.d lobeD ψ ν κ
  rw [w.G]
  dsimp only
  field_simp
  unfold frac; field_simp; ring

variable (hp : p.saddleRange)

theorem ratio_d {t : ℝ} (ht : t ∈ Ioo s.B n) :
    ∃ k, 0 < k ∧ HasDerivAt (s.weighted hp).ratio (k*w.diff t) t := by
  have hpos := (s.weighted hp).ratio_pos ⟨ht.1.le,ht.2.le⟩
  obtain ⟨_,hl,hr,hn⟩ := (s.weighted hp).positions ht
  have ht' := s.B0.trans ht.1
  have hx := s.span.interior ht
  have hx' := s.hl.trans hx.1
  have hn' := hn.trans w.n_lt
  have hd₁ := w.relative_deriv ht' hr.ne' hn'
  have hd₂ := w.relative_deriv hx' hl.ne (hl.trans (hr.trans hn'))
  have hHx := s.Hpos ⟨hx.1.le,(hx.2.trans s.high).le⟩
  have d₁ : s.d t < 0 := s.span.decreasing _ ⟨ht.1,ht.2.le⟩
  have d₂ : 0 < s.d (s.span.partner t) := s.span.increasing _ ⟨hx.1.le,hx.2⟩
  have hUt := w.value_pos ht'
  have eq : s.U (s.span.partner t) = s.U t := (s.span.partner_spec ⟨ht.1.le,ht.2.le⟩).2
  refine ⟨(s.weighted hp).ratio t*(-s.d t/s.U t),mul_pos hpos (div_pos (neg_pos.mpr d₁) hUt),?_⟩
  have htD : HasDerivAt s.span.partner (s.d t/s.d (s.span.partner t)) t := s.span.partner_deriv ht
  convert! hd₁.div (hd₂.comp t htD) hHx.ne' using 1
  change s.H t/s.H (s.span.partner t)*(-s.d t/s.U t)*w.diff t = _
  rw [eq]
  simp only [Function.comp_apply,diff]
  field_simp
  ring

include w in
theorem ratio_cont : ContinuousOn (s.weighted hp).ratio (Icc s.B n) := by
  have hc : ContinuousOn s.H (Icc l n) :=
    fun x hx => (w.Hd (s.hl.trans_le hx.1)).continuousAt.continuousWithinAt
  have hl (x : ℝ) (hx : x ∈ Icc s.B n) : s.span.partner x ∈ Icc l n :=
    Icc_subset_Icc_right s.high.le (s.span.partner_spec hx).1
  exact (hc.mono (Icc_subset_Icc_left s.low.le)).div (hc.comp s.span.cont hl)
    (fun x hx => (s.Hpos (hl _ hx)).ne')

theorem ratio_below (h : 2*w.c ≤ 3*s.a) {t : ℝ} (ht : t ∈ Ioo s.B n) :
    (s.weighted hp).ratio t < 1 := by
  have he := Excursion.rises ht.1 ((w.ratio_cont hp).neg.mono (Icc_subset_Icc_right ht.2.le)) (by
    intro x hx
    have hx' : x ∈ Ioo s.B n := ⟨hx.1,hx.2.trans ht.2⟩
    obtain ⟨k,hk,hd⟩ := w.ratio_d hp hx'
    obtain ⟨_,hl,hr,hn⟩ := (s.weighted hp).positions hx'
    change 0 < deriv (-(s.weighted hp).ratio) _
    rw [hd.neg.deriv,neg_pos]
    exact mul_neg_of_pos_of_neg hk (sub_neg.mpr (w.negative h hl hr (hn.trans w.n_lt))))
  change -(s.weighted hp).ratio s.span.B < -(s.weighted hp).ratio t at he
  rwa [(s.weighted hp).ratio_center,neg_lt_neg_iff] at he

include w in
theorem ratio_drop {t : ℝ} (ht : t ∈ Ioo s.B n) (he : (s.weighted hp).ratio t ≤ 1) :
    (s.weighted hp).ratio n < (s.weighted hp).ratio t := by
  have hc := w.ratio_cont hp
  have start : ∃ x ∈ Ioo s.B t, w.diff x ≤ 0 := by
    by_contra! h
    have hh := Excursion.rises ht.1 (hc.mono (Icc_subset_Icc_right ht.2.le)) (by
      intro x hx
      obtain ⟨k,hk,hd⟩ := w.ratio_d hp ⟨hx.1,hx.2.trans ht.2⟩
      rw [hd.deriv]; exact mul_pos hk (h x hx))
    exact he.not_gt (((s.weighted hp).ratio_center.symm).trans_lt hh)
  obtain ⟨x,hx,hx'⟩ := start
  have hxi : x ∈ Ioo s.B n := ⟨hx.1,hx.2.trans ht.2⟩
  have hh := Excursion.rises ht.2 (hc.neg.mono (Icc_subset_Icc_left ht.1.le)) (by
    intro y hy
    have hyi : y ∈ Ioo s.B n := ⟨ht.1.trans hy.1,hy.2⟩
    have hxy := hx.2.trans hy.1
    obtain ⟨k,hk,hd⟩ := w.ratio_d hp hyi
    obtain ⟨_,hl,hr,_⟩ := (s.weighted hp).positions hxi
    have hn := (s.weighted hp).positions hyi
    have hanti := s.span.anti ⟨hxi.1.le,hxi.2.le⟩ ⟨hyi.1.le,hyi.2.le⟩ hxy
    have hpair := frac_mono (s.hl.trans (s.span.interior hyi).1) hanti
    change 0 < deriv (-(s.weighted hp).ratio) _
    rw [hd.neg.deriv,neg_pos]
    exact mul_neg_of_pos_of_neg hk (sub_neg.mpr (w.later hpair hl hr
      (frac_mono (s.B0.trans hx.1) hxy) (hn.2.2.2.trans w.n_lt) (sub_nonpos.mp hx'))))
  exact neg_lt_neg_iff.mp hh

include hp in
theorem maximum (h : Pair p l n) (he : s.a ≤ p.p ∨ 2*w.c ≤ 3*s.a) :
    s.d l/heightD p l < s.d n/heightD p n := by
  exact (s.weighted hp).above hp h (he.imp_right (fun hh _ ht => w.ratio_below hp hh ht))
    (fun _ ht h' => w.ratio_drop hp ht h')

end MaxLobe

end
end FourCycles.One
