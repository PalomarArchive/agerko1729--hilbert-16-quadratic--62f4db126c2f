module

public import FourCycles.LowSource

@[expose] public section

/-!
# Local extrema at paired heights (§7, Lemma 7.5)

Only the tested interval is used. Its endpoints have equal values
of a section function and there is a single interior maximum.
The section function may have other extrema outside the interval.
-/

namespace FourCycles.One
open Set Filter Saddle
open scoped Topology
noncomputable section

structure PeakSpan (l n : ℝ) where
  B : ℝ
  U : ℝ → ℝ
  d : ℝ → ℝ
  hl : 0 < l
  lower : l < B
  upper : B < n
  eq : U l = U n
  smooth : ∀ x, 0 < x → HasStrictDerivAt U (d x) x
  increasing : ∀ x ∈ Ico l B, 0 < d x
  decreasing : ∀ x ∈ Ioc B n, d x < 0

namespace PeakSpan
variable {l n : ℝ} (v : PeakSpan l n)

theorem pos : 0 < v.B := v.hl.trans v.lower

theorem inc : StrictMonoOn v.U (Icc l v.B) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun x hx => (v.smooth x (v.hl.trans_le hx.1)).hasDerivAt.continuousAt.continuousWithinAt)
  rw [interior_Icc]
  intro x hx
  rw [(v.smooth x (v.hl.trans hx.1)).hasDerivAt.deriv]
  exact v.increasing _ ⟨hx.1.le,hx.2⟩

theorem dec : StrictAntiOn v.U (Icc v.B n) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun x hx => (v.smooth x (v.pos.trans_le hx.1)).hasDerivAt.continuousAt.continuousWithinAt)
  rw [interior_Icc]
  intro x hx
  rw [(v.smooth x (v.pos.trans hx.1)).hasDerivAt.deriv]
  exact v.decreasing _ ⟨hx.1,hx.2.le⟩

def partner := Function.invFunOn v.U (Icc l v.B) ∘ v.U

theorem origin : v.partner v.B = v.B :=
  v.inc.injOn.leftInvOn_invFunOn (right_mem_Icc.mpr v.lower.le)
theorem endpoint : v.partner n = l := by
  unfold partner Function.comp
  rw [← v.eq]
  exact v.inc.injOn.leftInvOn_invFunOn (left_mem_Icc.mpr v.lower.le)

theorem partner_spec {t : ℝ} (ht : t ∈ Icc v.B n) :
    v.partner t ∈ Icc l v.B ∧ v.U (v.partner t) = v.U t := by
  have hc : ContinuousOn v.U (Icc l v.B) :=
    fun x hx => (v.smooth x (v.hl.trans_le hx.1)).hasDerivAt.continuousAt.continuousWithinAt
  have hs : v.U t ∈ Icc (v.U l) (v.U v.B) :=
    ⟨v.eq.le.trans (v.dec.antitoneOn ht (right_mem_Icc.mpr v.upper.le) ht.2),
      v.dec.antitoneOn (left_mem_Icc.mpr v.upper.le) ht ht.1⟩
  exact Function.invFunOn_pos (intermediate_value_Icc v.lower.le hc hs)

theorem anti : StrictAntiOn v.partner (Icc v.B n) := by
  intro x hx y hy hxy
  obtain ⟨hl,he₁⟩ := v.partner_spec hx
  obtain ⟨hr,he₂⟩ := v.partner_spec hy
  exact (v.inc.lt_iff_lt hr hl).mp (he₂.trans_lt (lt_of_lt_of_eq (v.dec hx hy hxy) he₁.symm))

theorem interior {t : ℝ} (ht : t ∈ Ioo v.B n) : v.partner t ∈ Ioo l v.B := by
  have h₁ := v.anti ⟨ht.1.le,ht.2.le⟩ (right_mem_Icc.mpr v.upper.le) ht.2
  have h₂ := v.anti (left_mem_Icc.mpr v.upper.le) ⟨ht.1.le,ht.2.le⟩ ht.1
  rw [v.endpoint] at h₁
  rw [v.origin] at h₂
  exact ⟨h₁,h₂⟩

theorem partner_deriv {t : ℝ} (ht : t ∈ Ioo v.B n) :
    HasDerivAt v.partner (v.d t/v.d (v.partner t)) t := by
  have he := (v.partner_spec ⟨ht.1.le,ht.2.le⟩).2
  have hl := v.interior ht
  have h₁ := v.smooth _ (v.hl.trans hl.1)
  have h₂ : HasDerivAt (Function.invFunOn v.U (Icc l v.B)) (v.d (v.partner t))⁻¹ (v.U t) := by
    rw [← he]
    apply (h₁.to_local_left_inverse (v.increasing _ ⟨hl.1.le,hl.2⟩).ne' ?_).hasDerivAt
    filter_upwards [Ioo_mem_nhds hl.1 hl.2] with y hy
    exact v.inc.injOn.leftInvOn_invFunOn ⟨hy.1.le,hy.2.le⟩
  rw [div_eq_inv_mul]
  exact h₂.comp t (v.smooth t (v.pos.trans ht.1)).hasDerivAt

theorem cont : ContinuousOn v.partner (Icc v.B n) := by
  have hc : ContinuousOn v.U (Icc l v.B) :=
    fun x hx => (v.smooth _ (v.hl.trans_le hx.1)).hasDerivAt.continuousAt.continuousWithinAt
  let g := Function.invFunOn v.U (Icc l v.B)
  have inv : ContinuousOn g (v.U '' Icc l v.B) := by
    rw [continuousOn_iff_isClosed]
    intro s hs
    refine ⟨v.U '' (Icc l v.B ∩ s), ((isCompact_Icc.inter_right hs).image_of_continuousOn
      (hc.mono inter_subset_left)).isClosed,?_⟩
    ext x
    constructor
    · rintro ⟨he,⟨y,hy,rfl⟩⟩
      change g (v.U y) ∈ s at he
      have he' : g (v.U y) = y := v.inc.injOn.leftInvOn_invFunOn hy
      exact ⟨⟨y,⟨hy,he' ▸ he⟩,rfl⟩,y,hy,rfl⟩
    · rintro ⟨⟨y,⟨hy,he⟩,rfl⟩,ht⟩
      have he' : g (v.U y) = y := v.inc.injOn.leftInvOn_invFunOn hy
      exact ⟨show g (v.U y) ∈ s by rwa [he'],ht⟩
  exact inv.comp (fun _ hx => (v.smooth _ (v.pos.trans_le hx.1)).hasDerivAt.continuousAt.continuousWithinAt)
    (fun x hx => ⟨_,(v.partner_spec hx).1,(v.partner_spec hx).2⟩)

end PeakSpan

/-- Height derivative divided by the derivative of the section at a
critical fraction a. -/
def shift (p : Params) (a y : ℝ) := 1+(a-p.p)/(frac y-a)

theorem shift_left (p : Params) (a y : ℝ) : shift p a y = 1-(a-p.p)/(a-frac y) := by
  rw [shift,show frac y-a = -(a-frac y) by ring,div_neg]; ring

structure PeakWeight {l n : ℝ} (p : Params) (v : PeakSpan l n) where
  a : ℝ
  eq : frac v.B = a
  H : ℝ → ℝ
  pos : ∀ y ∈ Icc l n, 0 < H y
  rate : ∀ y ∈ Icc l n, y ≠ v.B →
    heightD p y = -v.d y*(1+p.A)*shift p a y/H y

namespace PeakWeight
variable {p : Params} {l n : ℝ} {v : PeakSpan l n} (w : PeakWeight p v)

def ratio (y : ℝ) := w.H y / w.H (v.partner y)
def change (y : ℝ) := shift p w.a y - w.ratio y * shift p w.a (v.partner y)

theorem ratio_pos {t : ℝ} (ht : t ∈ Icc v.B n) : 0 < w.ratio t :=
  div_pos (w.pos _ ⟨v.lower.le.trans ht.1,ht.2⟩)
    (w.pos _ (Icc_subset_Icc_right v.upper.le (v.partner_spec ht).1))

theorem ratio_center : w.ratio v.B = 1 := by
  rw [ratio,v.origin,div_self (w.pos _ ⟨v.lower.le,v.upper.le⟩).ne']

theorem positions {t : ℝ} (ht : t ∈ Ioo v.B n) :
    frac l < frac (v.partner t) ∧ frac (v.partner t) < w.a ∧
      w.a < frac t ∧ frac t < frac n := by
  obtain ⟨h₁,h₂⟩ := v.interior ht
  rw [← w.eq]
  exact ⟨frac_mono v.hl h₁, frac_mono (v.hl.trans h₁) h₂,frac_mono v.pos ht.1,
    frac_mono (v.pos.trans ht.1) ht.2⟩

theorem stationary (hp : p.saddleRange) (h : Pair p l n) :
    ∃ t ∈ Ioo v.B n, w.change t = 0 := by
  let f := height p - height p ∘ v.partner
  have hc : ContinuousOn f (Icc v.B n) := by
    have he : ContinuousOn (height p) (Ioi 0) :=
      fun _ hx => (height_derivative p hp hx).continuousAt.continuousWithinAt
    exact (he.mono (fun t ht => v.pos.trans_le ht.1)).sub
      (he.comp v.cont (fun t ht => v.hl.trans_le (v.partner_spec ht).1.1))
  have heq : f v.B = f n := by simp [f,v.origin,v.endpoint,h.equal]
  obtain ⟨t,ht,he⟩ := exists_deriv_eq_zero v.upper hc heq
  obtain ⟨hL,hB⟩ := v.interior ht
  have hl : v.partner t ∈ Icc l n := ⟨hL.le,(hB.trans v.upper).le⟩
  have hn : t ∈ Icc l n := ⟨(v.lower.trans ht.1).le,ht.2.le⟩
  have hd := (height_derivative p hp (v.pos.trans ht.1)).sub
    ((height_derivative p hp (v.hl.trans hL)).comp t (v.partner_deriv ht))
  change HasDerivAt f _ t at hd
  rw [hd.deriv,w.rate t hn ht.1.ne',w.rate _ hl hB.ne] at he
  have h₁ := w.pos t hn
  have h₂ := w.pos _ hl
  have h₃ := v.increasing _ ⟨hL.le,hB⟩
  have h₄ := v.decreasing _ ⟨ht.1,ht.2.le⟩
  have h₅ := hp.1
  refine ⟨t,ht,?_⟩
  rw [show -v.d t*(1+p.A)*shift p w.a t/w.H t -
    (-v.d (v.partner t)*(1+p.A)*shift p w.a (v.partner t)/w.H (v.partner t)) *
      (v.d t/v.d (v.partner t)) = (-v.d t*(1+p.A)/w.H t)*w.change t by
        unfold change ratio; field_simp; ring] at he
  exact (mul_eq_zero.mp he).resolve_left (by have := neg_pos.mpr h₄; positivity)

theorem slope_difference (hp : p.saddleRange) (h : Pair p l n) :
    ∃ c : ℝ, 0 < c ∧ v.d n/heightD p n - v.d l/heightD p l = c*w.change n := by
  have hln := h.lower.trans h.upper
  have h₁ := w.pos n (right_mem_Icc.mpr hln.le)
  have h₂ := w.pos l (left_mem_Icc.mpr hln.le)
  have h₃ := v.increasing _ ⟨le_rfl,v.lower⟩
  have h₄ := v.decreasing _ ⟨v.upper,le_rfl⟩
  have h₅ := hp.1
  have hh₁ := heightD_left p h.pos h.lower
  have hh₂ := heightD_right p h.high h.upper
  refine ⟨(-v.d n*v.d l*(1+p.A)/w.H n)/(heightD p n*(-heightD p l)),?_,?_⟩
  · have := neg_pos.mpr h₄
    have := neg_pos.mpr hh₁
    positivity
  unfold change ratio
  rw [v.endpoint]
  field_simp [hh₁.ne]
  rw [w.rate _ (right_mem_Icc.mpr hln.le) v.upper.ne',
      w.rate _ (left_mem_Icc.mpr hln.le) v.lower.ne]
  field_simp
  ring

theorem above (hp : p.saddleRange) (h : Pair p l n)
    (he : w.a ≤ p.p ∨ ∀ t ∈ Ioo v.B n, w.ratio t < 1)
    (hr : ∀ t ∈ Ioo v.B n, w.ratio t ≤ 1 → w.ratio n < w.ratio t) :
    v.d l/heightD p l < v.d n/heightD p n := by
  obtain ⟨t,ht,hq⟩ := w.stationary hp h
  obtain ⟨ha,hb,hc,hd⟩ := w.positions ht
  have ht' := w.ratio_pos ⟨ht.1.le,ht.2.le⟩
  have hn := w.ratio_pos (right_mem_Icc.mpr v.upper.le)
  have heq := sub_eq_zero.mp hq
  have hv : w.a ≤ p.p := by
    rcases he with h | h
    · exact h
    by_contra! h'
    have hx : 1 < shift p w.a t := lt_add_of_pos_right _ (div_pos (sub_pos.mpr h') (sub_pos.mpr hc))
    have hy : shift p w.a (v.partner t) ≤ 1 := add_le_of_nonpos_right
      (div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h'.le) (sub_nonpos.mpr hb.le))
    linarith only [hx,heq,mul_le_mul_of_nonneg_left hy ht'.le,h t ht]
  have hx : shift p w.a t ≤ 1 := add_le_of_nonpos_right
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hv) (sub_nonneg.mpr hc.le))
  have hy : 1 ≤ shift p w.a (v.partner t) := le_add_of_nonneg_right
    (div_nonneg_of_nonpos (sub_nonpos.mpr hv) (sub_nonpos.mpr hb.le))
  have hR := hr t ht (show w.ratio t ≤ 1 by
    linarith only [heq,hx,mul_le_mul_of_nonneg_left hy ht'.le])
  have h₁ : shift p w.a t ≤ shift p w.a n := by
    unfold shift
    rw [add_le_add_iff_left,div_le_div_iff₀ (sub_pos.mpr hc) (sub_pos.mpr (hc.trans hd))]
    linarith only [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hv) (sub_nonneg.mpr hd.le)]
  have h₂ : shift p w.a l ≤ shift p w.a (v.partner t) := by
    rw [shift_left,shift_left,sub_le_sub_iff_left,div_le_div_iff₀ (sub_pos.mpr hb) (sub_pos.mpr (ha.trans hb))]
    linarith only [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hv) (sub_nonneg.mpr ha.le)]
  have hh : 0 < w.change n := by
    rw [change,v.endpoint,sub_pos]
    exact (mul_le_mul_of_nonneg_left h₂ hn.le).trans_lt
      ((mul_lt_mul_of_pos_right hR (zero_lt_one.trans_le hy)).trans_le (heq.symm.le.trans h₁))
  obtain ⟨c,hp',hc'⟩ := w.slope_difference hp h
  exact sub_pos.mp (hc' ▸ mul_pos hp' hh)

theorem below (hp : p.saddleRange) (h : Pair p l n)
    (hr : ∀ t ∈ Ioo v.B n, 1 < w.ratio t ∧ w.ratio t < w.ratio n) :
    v.d n/heightD p n < v.d l/heightD p l := by
  obtain ⟨t,ht,hq⟩ := w.stationary hp h
  obtain ⟨ha,hb,hc,hd⟩ := w.positions ht
  obtain ⟨hR,hR'⟩ := hr _ ht
  have ht' := zero_lt_one.trans hR
  have heq := sub_eq_zero.mp hq
  have hv : p.p < w.a := by
    by_contra! h'
    have hx : shift p w.a t ≤ 1 := add_le_of_nonpos_right
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h') (sub_nonneg.mpr hc.le))
    have hy : 1 ≤ shift p w.a (v.partner t) := le_add_of_nonneg_right
      (div_nonneg_of_nonpos (sub_nonpos.mpr h') (sub_nonpos.mpr hb.le))
    linarith only [heq,hx,mul_le_mul_of_nonneg_left hy ht'.le,hR]
  have hx : 1 < shift p w.a t := lt_add_of_pos_right _ (div_pos (sub_pos.mpr hv) (sub_pos.mpr hc))
  have hy := pos_of_mul_pos_right ((zero_lt_one.trans hx).trans_eq heq) ht'.le
  have h₁ : shift p w.a n ≤ shift p w.a t := by
    unfold shift
    exact add_le_add_right (div_le_div_of_nonneg_left (sub_nonneg.mpr hv.le)
      (sub_pos.mpr hc) (by linarith)) _
  have h₂ : shift p w.a (v.partner t) ≤ shift p w.a l := by
    rw [shift_left,shift_left,sub_le_sub_iff_left]
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr hv.le) (sub_pos.mpr hb) (by linarith)
  have hh : w.change n < 0 := by
    rw [change,v.endpoint,sub_neg]
    exact (h₁.trans heq.le).trans_lt (mul_lt_mul hR' h₂ hy (ht'.trans hR').le)
  obtain ⟨c,hp',hc'⟩ := w.slope_difference hp h
  exact sub_neg.mp (hc' ▸ mul_neg_of_pos_of_neg hp' hh)

end PeakWeight

end
end FourCycles.One
