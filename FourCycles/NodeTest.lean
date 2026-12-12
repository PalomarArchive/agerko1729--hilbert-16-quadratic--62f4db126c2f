module

public import FourCycles.UpperContact

@[expose] public section

/-!
# A cubic slope test at the smaller damping root (§§6 and 10.5)

In the ordinate z = y/(K-y) the smooth part of the slope is
cubic. Clipping the physical projection makes the singular part
strictly favorable. The cubic increases across equal heights when
the lower root ratio reaches the critical threshold.
-/

noncomputable section
open Set
namespace FourCycles.DoubleParams.Node
variable (p : DoubleParams)

def j := 1/(p.K-1)
def z (y : ℝ) := y/(p.K-y)
def Y (s : ℝ) := p.K*s/(1+s)
def cubic (s : ℝ) := s^2*(s+j p+2-p.q)
def delta := p.L - p.V*j p*(p.q-1-j p)

theorem j_pos (h : 1 < p.K) : 0 < j p := one_div_pos.mpr (sub_pos.mpr h)
theorem z_pos {y : ℝ} (h : y ∈ Ioo 0 p.K) : 0 < z p y := div_pos h.1 (sub_pos.mpr h.2)
theorem z_mono (h : 0 < p.K) : StrictMonoOn (z p) (Iio p.K) := by
  intro x hx y hy hxy
  apply (div_lt_div_iff₀ (sub_pos.mpr hx) (sub_pos.mpr hy)).mpr
  linarith only [mul_lt_mul_of_pos_left hxy h]

theorem Y_inv {y : ℝ} (h : y ∈ Ioo 0 p.K) : Y p (z p y) = y := by
  have hk := h.1.trans h.2
  have hd := sub_pos.mpr h.2
  have hz := z_pos p h
  unfold Y
  rw [div_eq_iff (by positivity)]
  unfold z
  field_simp
  ring

theorem Y_pos (hK : 0 < p.K) {s : ℝ} (hs : 0 < s) : 0 < Y p s := by unfold Y; positivity

theorem Y_mono (hK : 0 < p.K) : StrictMonoOn (Y p) (Ioi 0) := by
  intro x hx y hy hxy
  change 0 < x at hx
  change 0 < y at hy
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [mul_lt_mul_of_pos_left hxy hK]

theorem Yd {s : ℝ} (hs : 0 < s) : HasDerivAt (Y p) (p.K/(1+s)^2) s := by
  refine (((hasDerivAt_id' s).const_mul p.K).div ((hasDerivAt_id' s).const_add 1)
    (by positivity)).congr_deriv ?_
  ring

def density (s : ℝ) := p.S (Y p s) / ((1+s)*s^3)
def H (s : ℝ) := p.F (Y p s)

theorem density_pos (hk : 0 < p.K) {s : ℝ} (hs : 0 < s) : 0 < density p s :=
  div_pos (p.S_pos (Y_pos p hk hs)) (by positivity)

theorem density_anti (hk : 0 < p.K) (hq : 1 < p.q) : StrictAntiOn (density p) (Ioi 0) := by
  intro x hx y hy hxy
  change 0 < x at hx
  change 0 < y at hy
  have h₀ : 0 < Y p x := Y_pos p hk hx
  have h₁ : Y p x < Y p y := Y_mono p hk hx hy hxy
  have h₂ : p.S (Y p y) < p.S (Y p x) :=
    Real.rpow_lt_rpow_of_neg h₀ h₁ (sub_neg.mpr hq)
  have h₃ : (1+x)*x^3 ≤ (1+y)*y^3 := by gcongr
  exact (div_le_div_of_nonneg_left (p.S_pos (h₀.trans h₁)).le (by positivity) h₃).trans_lt
    (div_lt_div_of_pos_right h₂ (by positivity))

theorem Hd (hp : p.regular) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (H p) ((j p-s)/(p.K*j p)*density p s) s := by
  have hK := zero_lt_one.trans hp.1
  have hK' := sub_pos.mpr hp.1
  refine ((p.F_deriv hp (Y_pos p hK hs)).comp s (Yd p hs)).congr_deriv ?_
  unfold Fd A density
  generalize p.S (Y p s) = S
  unfold Y j
  field_simp
  ring

theorem equal_sum (hp : p.regular) (hq : 1 < p.q) {l n : ℝ} (hl : l ∈ Ioo 0 1)
    (hn : n ∈ Ioo 1 p.K) (he : p.F l = p.F n) : 2*j p < z p l+z p n := by
  let b := j p
  let x := z p l
  let y := z p n
  have hlK : l ∈ Ioo 0 p.K := ⟨hl.1,hl.2.trans hp.1⟩
  have hnK : n ∈ Ioo 0 p.K := ⟨zero_lt_one.trans hn.1,hn.2⟩
  have hK := zero_lt_one.trans hp.1
  have hx := z_pos p hlK
  have hb : 0 < b := j_pos p hp.1
  have hxb : x < b := z_mono p hK hlK.2 hp.1 hl.2
  have hby : b < y := z_mono p hK hp.1 hnK.2 hn.1
  have hE : H p x = H p y := by unfold H x y; rw [Y_inv p hlK,Y_inv p hnK,he]
  let f := fun t => H p (b+t)-H p (b-t)
  have hd (t : ℝ) (ht : t ∈ Icc 0 (b-x)) :
      HasDerivAt f (t/(p.K*b)*(density p (b-t)-density p (b+t))) t := by
    have ht₀ : 0 < b-t := by linarith [ht.2]
    have ht₁ : 0 < b+t := by linarith [ht.1]
    refine (((Hd p hp ht₁).comp t ((hasDerivAt_id' t).const_add b)).sub
      ((Hd p hp ht₀).comp t ((hasDerivAt_id' t).const_sub b))).congr_deriv ?_
    unfold b
    ring
  have hh := Excursion.rises (sub_pos.mpr hxb)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt) (by
      intro t ht
      rw [(hd t (Ioo_subset_Icc_self ht)).deriv]
      refine mul_pos (div_pos ht.1 (mul_pos hK hb)) (sub_pos.mpr ?_)
      exact density_anti p hK hq (show 0 < b-t by linarith [ht.2])
        (show 0 < b+t by linarith [ht.1]) (by linarith [ht.1]))
  have hh' : H p y < H p (2*b-x) := by
    simp only [f,add_zero,sub_zero,sub_self,sub_sub_cancel] at hh
    rw [show b+(b-x) = 2*b-x by ring,hE] at hh
    exact sub_pos.mp hh
  have ha : StrictAntiOn (H p) (Ioi b) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioi b)
      (fun t ht => (Hd p hp (hb.trans ht)).continuousAt.continuousWithinAt)
    rw [interior_Ioi]
    intro t ht
    rw [(Hd p hp (hb.trans ht)).deriv]
    exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (sub_neg.mpr ht) (mul_pos hK hb))
      (density_pos p hK (hb.trans ht))
  change 2*b < x+y
  by_contra! hn
  exact hh'.not_ge (ha.antitoneOn hby (show b < 2*b-x by linarith) (by linarith))

theorem slope_cubic (hp : p.regular) {y : ℝ} (hy : p.A y ≠ 0) :
    p.slope y = p.γ-y^2/p.A y*(delta p+p.U*p.b 1 y)+p.V*j p*cubic p (z p y) := by
  obtain ⟨h₁,h₂⟩ := p.away hy
  have hn := (sub_pos.mpr hp.1).ne'
  unfold slope B cubic delta
  generalize p.b 1 y = b₁
  unfold b A j z k
  field_simp
  ring

theorem bracket_pos (hq : 1 < p.q) {y : ℝ} (hy : 2*p.q-1 < (2*p.q+1)*y)
    (hy' : y ≠ 1) : 0 < p.b 1 y := by
  unfold b k
  refine div_pos ?_ (sq_pos_of_ne_zero (sub_ne_zero.mpr hy'))
  apply pos_of_mul_pos_right _ (show 0 ≤ 2*p.q+1 by linarith)
  linarith only [mul_lt_mul_of_pos_left hy (zero_lt_one.trans hq)]

theorem cubic_rises {x y : ℝ} (hx : 0 < x) (hxy : x < y)
    (h : 4*(p.q-2-j p) ≤ 3*(x+y)) : cubic p x < cubic p y := by
  have ha := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ x+y by linarith)
  have hs : 0 < x^2+y*x+y^2+(j p+2-p.q)*(x+y) := by
    linarith only [ha,sq_pos_of_pos (sub_pos.mpr hxy)]
  unfold cubic
  linarith only [mul_pos (sub_pos.mpr hxy) hs]


variable {m c : ℝ} {g : p.Graph m}

theorem low_attracts (hp : p.regular) (hq : 1 < p.q) (hu : 0 < p.U)
    (hv : 0 < p.V) (hd : 0 ≤ delta p) (hj : 2*(p.q-2)/5 ≤ j p)
    (hg : g.confined) (hm : 1 < m) (h : g.Low c) : g.τ c < g.τ g.l := by
  have hk := zero_lt_one.trans hp.1
  have hγ := p.γ_pos (zero_lt_one.trans hq)
  have hj' := j_pos p hp.1
  have hJ := mul_pos hv hj'
  let f := fun y => p.γ+p.V*j p*cubic p (z p y)
  have hb (y : ℝ) (hy : g.l < y) (hy₁ : y ≠ 1) : 0 < delta p+p.U*p.b 1 y := by
    have hq' : 1/2 < p.q := by linarith
    have hy' := (hg.2 hq').trans (mul_lt_mul_of_pos_left hy (show 0 < 2*p.q+1 by linarith))
    exact add_pos_of_nonneg_of_pos hd (mul_pos hu (bracket_pos p hq hy' hy₁))
  have hlow (x : ℝ) (hx : x ∈ Ioo g.l 1) : p.slope x < f x := by
    have hA := p.A_low hp.1 hx.2
    rw [slope_cubic p hp hA.ne']
    have hs := mul_pos (div_pos (sq_pos_of_pos (g.lp.trans hx.1)) hA) (hb x hx.1 hx.2.ne)
    unfold f; linarith only [hs]
  have hmid (y : ℝ) (hy : y ∈ Ioo 1 c) : f y < p.slope y := by
    have hA := p.A_middle ⟨hy.1,hy.2.trans_le h.cap⟩
    rw [slope_cubic p hp hA.ne]
    have hs := mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg (sq_pos_of_pos (zero_lt_one.trans hy.1)) hA)
      (hb y (h.start.trans hy.1) hy.1.ne')
    unfold f; linarith only [hs]
  have hxz (x : ℝ) (hx : x ∈ Ioo g.l 1) : 0 < z p x ∧ z p x < j p :=
    ⟨z_pos p ⟨g.lp.trans hx.1,hx.2.trans hp.1⟩,z_mono p hk (hx.2.trans hp.1) hp.1 hx.2⟩
  have hyz (y : ℝ) (hy : y ∈ Ioo 1 c) : j p < z p y :=
    z_mono p hk hp.1 (hy.2.trans_le h.cap) hy.1
  by_cases hh : p.q-2 ≤ 2*j p
  · refine h.attracts hp hm ?_
    intro x hx y hy _
    obtain ⟨hx',hx''⟩ := hxz x hx
    have hy' := hyz y hy
    have hp' : 0 < cubic p (z p y) :=
      mul_pos (sq_pos_of_pos (hj'.trans hy')) (by linarith)
    have hxy : cubic p (z p x) < cubic p (z p y) := by
      by_cases hs : z p x+j p+2-p.q ≤ 0
      · exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hs).trans_lt hp'
      exact cubic_rises p hx' (hx''.trans hy') (by linarith)
    have hfy : 0 < f y := add_pos hγ (mul_pos hJ hp')
    have hf : f x < f y := add_lt_add_right (mul_lt_mul_of_pos_left hxy hJ) _
    exact ⟨hfy.trans (hmid y hy),(hlow x hx).trans (hf.trans (hmid y hy))⟩
  refine h.attracts_of_contacts hp ?_ ?_
  · intro x hx
    have hz := (hxz x hx).2
    have hh' : cubic p (z p x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
    have hf : f x ≤ p.γ := by unfold f; linarith only [mul_nonpos_of_nonneg_of_nonpos hJ.le hh']
    exact ((hlow x hx).trans_le hf).trans (p.gamma_lt hp)
  intro x hx y hy he _
  obtain ⟨hx',hx''⟩ := hxz x hx
  have hy' := hyz y hy
  have hs := equal_sum p hp hq ⟨g.lp.trans hx.1,hx.2⟩ ⟨hy.1,hy.2.trans_le h.cap⟩ he
  have ht := cubic_rises p hx' (hx''.trans hy') (by linarith only [hs,hj])
  have hf : f x < f y := add_lt_add_right (mul_lt_mul_of_pos_left ht hJ) _
  exact (hlow x hx).trans (hf.trans (hmid y hy))

theorem high_attracts (hp : p.regular) (hq : 1 < p.q)
    (hL : 0 < p.L) (hU : 0 < p.U) (hV : 0 < p.V) (h : g.High c) : g.τ g.h < g.τ c := by
  have hk : p.k < 0 := sub_neg.mpr hq
  let f := fun y => p.L/p.k-p.U/(y-1)-p.V/(y-p.K)
  have hbr (y : ℝ) (hy : p.K < y) : f y < 0 := by
    unfold f
    linarith only [div_neg_of_pos_of_neg hL hk,div_pos hU (sub_pos.mpr (hp.1.trans hy)),
      div_pos hV (sub_pos.mpr hy)]
  have hb (y : ℝ) (hy : 0 < y) (hA : p.A y ≠ 0) (hbr : f y < 0) : 0 < p.B y := by
    rw [p.B_bracket hp hA]
    exact add_pos_of_pos_of_nonneg (mul_pos_of_neg_of_neg hk hbr) (by positivity)
  have hhigh (x : ℝ) (hx : x ∈ Ioo p.K g.h) : p.slope x < p.γ := by
    have hA := p.A_high hp.1 hx.1
    have hxp := zero_lt_one.trans (hp.1.trans hx.1)
    exact p.slope_lt hxp (mul_pos hA (hb x hxp hA.ne' (hbr x hx.1)))
  refine h.attracts_of_contacts hp (fun x hx => (hhigh x hx).trans (p.gamma_lt hp)) ?_
  intro x hx y hy hf he
  have hy₁ := h.floor.trans_lt hy.1
  have hA := p.A_middle ⟨hy₁,hy.2⟩
  have hx₁ := hp.1.trans hx.1
  have hxp := zero_lt_one.trans hx₁
  have hyp := zero_lt_one.trans hy₁
  rw [p.D_eq hp hxp.ne' hx₁.ne' hx.1.ne',
    p.D_eq hp hyp.ne' hy₁.ne' hy.2.ne,hf] at he
  have hbd : p.S x*f x = p.S y*f y := add_left_cancel he
  have hbp := neg_of_mul_neg_right (hbd ▸ mul_neg_of_pos_of_neg (p.S_pos hxp) (hbr x hx.1)) (p.S_pos hyp).le
  exact (hhigh x hx).trans (p.slope_gt hyp (mul_neg_of_neg_of_pos hA (hb y hyp hA.ne hbp)))

theorem unique (hp : p.regular) (hq : 1 < p.q) (hL : 0 < p.L) (hU : 0 < p.U)
    (hV : 0 < p.V) (hd : 0 ≤ delta p) (hj : 2*(p.q-2)/5 ≤ j p)
    {a : Plane} (ha : 1 < a.2) : (p.field.nest a).Subsingleton := by
  apply p.unique_of_sign_confined hp (zero_lt_one.trans ha) (-1)
  intro g hg
  rw [neg_one_mul,neg_pos]
  exact g.exponent_neg hp.1 (fun _ h => low_attracts p hp hq hU hV hd hj hg ha h)
    (fun _ h => high_attracts p hp hq hL hU hV h)

end FourCycles.DoubleParams.Node
