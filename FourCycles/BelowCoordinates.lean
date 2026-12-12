module

public import FourCycles.BelowData

@[expose] public section

/-!
# The regular correction and paired rows below both roots

Writing z = (K−1)y/(K−y) isolates the poles of the height
derivative. If J ≤ 0 and δ ≤ 3/2 the regular correction on
the middle side exceeds its exterior value at every equal
height. The omitted section pole reinforces this order.
-/

open Set
namespace FourCycles.DoubleParams
noncomputable section

variable (p : DoubleParams)
namespace Below

def d := p.K-1
def z (y : ℝ) := d p*y/(p.K-y)
def δ := (p.q-2)*d p-1
def J := p.K*((p.q-1)*d p-1) - p.L*p.K*d p^2/p.V
def a := p.V/d p^4
def f (y : ℝ) := p.S y*(p.L/p.k+p.V/(p.K-y))
def S₀ (x : ℝ) := x^2*(x-δ p+J p/(1-x))
def Φ (y : ℝ) := -p.U*p.K*d p^2/p.V * p.b 1 y / (1-z p y)
def Ψ (y : ℝ) := J p/(1-z p y)+Φ p y

theorem z_sub_one {y : ℝ} (hy : y ≠ p.K) : z p y-1 = p.K*(y-1)/(p.K-y) := by
  unfold z d
  field_simp [(sub_ne_zero.mpr hy.symm)]
  ring

theorem z_pos {y : ℝ} (hK : 1 < p.K) (hy : y ∈ Ioo 0 p.K) : 0 < z p y :=
  div_pos (mul_pos (sub_pos.mpr hK) hy.1) (sub_pos.mpr hy.2)

theorem z_low {y : ℝ} (hK : 1 < p.K) (hy : y < 1) : z p y < 1 := by
  rw [←sub_neg,z_sub_one _ (hy.trans hK).ne]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (zero_lt_one.trans hK) (sub_neg.mpr hy))
    (sub_pos.mpr (hy.trans hK))

theorem z_middle {y : ℝ} (hy : y ∈ Ioo 1 p.K) : 1 < z p y := by
  rw [←sub_pos,z_sub_one _ hy.2.ne]
  exact div_pos (mul_pos (zero_lt_one.trans (hy.1.trans hy.2)) (sub_pos.mpr hy.1)) (sub_pos.mpr hy.2)

theorem z_inc {x y : ℝ} (hK : 1 < p.K) (h : x < y) (hy : y < p.K) : z p x < z p y := by
  unfold z
  apply (div_lt_div_iff₀ (sub_pos.mpr (h.trans hy)) (sub_pos.mpr hy)).mpr
  have hd : 0 < d p := sub_pos.mpr hK
  linarith only [mul_pos (mul_pos hd (zero_lt_one.trans hK)) (sub_pos.mpr h)]

theorem z_ne {y : ℝ} (hK : 1 < p.K) (hy : y ≠ 1) (hk : y < p.K) : z p y ≠ 1 :=
  (lt_or_gt_of_ne hy).elim (fun h => (z_low p hK h).ne) (fun h => (z_middle p ⟨h,hk⟩).ne')

theorem regular_slope (hp : p.regular) (hv : p.V ≠ 0) {y : ℝ} (hy : y ≠ 1) (hk : y < p.K) :
    a p*S₀ p (z p y) = -y^2/p.A y * (p.L+p.V*p.b p.K y) := by
  have h₁ := sub_ne_zero.mpr hy
  have h₂ := sub_pos.mpr hk
  have h₃ := sub_pos.mpr hp.1
  have h₄ := zero_lt_one.trans hp.1
  rw [S₀,show 1-z p y = -(z p y-1) by ring,z_sub_one p hk.ne]
  unfold a z δ J d b A k
  rw [show y-p.K = -(p.K-y) by ring]
  field_simp
  ring

theorem slope_eq (hp : p.regular) (hv : p.V ≠ 0) {y : ℝ} (hy : y ≠ 1) (hk : y < p.K) :
    p.slope y = p.γ + a p*(z p y)^2*(z p y-δ p+Ψ p y) := by
  have hh : a p*(z p y)^2*Φ p y = -y^2/p.A y*p.U*p.b 1 y := by
    have h₁ := sub_ne_zero.mpr hy
    have h₂ := sub_pos.mpr hk
    have h₃ := sub_pos.mpr hp.1
    have h₄ := zero_lt_one.trans hp.1
    rw [Φ,show 1-z p y = -(z p y-1) by ring,z_sub_one p hk.ne]
    unfold a z d A
    rw [show y-p.K = -(p.K-y) by ring]
    field_simp
  have he := regular_slope p hp hv hy hk
  unfold slope B Ψ S₀ at *
  linear_combination - he - hh

theorem fd (hp : p.regular) (hv : p.V ≠ 0) {y : ℝ} (h₀ : 0 < y) (hy : y ≠ 1) (hk : y < p.K) :
    HasDerivAt (f p) (-(a p*S₀ p (z p y))*p.Fd y) y := by
  have h := (((hasDerivAt_const y p.V).div ((hasDerivAt_id' y).const_sub p.K)
    (sub_pos.mpr hk).ne').const_add (p.L/p.k))
  refine ((p.S_deriv h₀).mul h).congr_deriv ?_
  rw [regular_slope p hp hv hy hk]
  have h₁ := sub_ne_zero.mpr hy
  have h₂ := sub_pos.mpr hk
  have h₃ := sub_ne_zero.mpr hp.2.2.1.symm
  dsimp [Fd,A,b,k]
  rw [show y-p.K = -(p.K-y) by ring]
  field_simp
  ring

private theorem Fc (hp : p.regular) {a b : ℝ} (ha : 0 < a) : ContinuousOn p.F (Icc a b) :=
  fun _ hx => (p.F_deriv hp (ha.trans_le hx.1)).continuousAt.continuousWithinAt

private theorem Fl (hp : p.regular) {a : ℝ} (ha : 0 < a) : StrictMonoOn p.F (Icc a 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (Fc p hp ha)
  rw [interior_Icc]
  intro y hy
  rw [(p.F_deriv hp (ha.trans hy.1)).deriv]
  exact (p.Fd_sign hp (ha.trans hy.1)).1 (.inl hy.2)

private theorem Fr (hp : p.regular) {b : ℝ} (hb : b < p.K) : StrictAntiOn p.F (Icc 1 b) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (Fc p hp zero_lt_one)
  rw [interior_Icc]
  intro y hy
  rw [(p.F_deriv hp (zero_lt_one.trans hy.1)).deriv]
  exact (p.Fd_sign hp (zero_lt_one.trans hy.1)).2 hy.1 (hy.2.trans hb)

theorem paired (hp : p.regular) (hq : 1 < p.q) {l h : ℝ} (hl : l ∈ Ioo 0 1)
    (hh : h ∈ Ioo 1 p.K) (he : p.F l = p.F h) : 2 < z p l + z p h := by
  have hk : p.k < 0 := sub_neg.mpr hq
  have hs : 2 < l+h := by
    by_contra! hn
    let g := fun y => p.F y - p.F (2-y)
    have hd (x : ℝ) (hx : x ∈ Icc 1 h) : HasDerivAt g (p.Fd x+p.Fd (2-x)) x := by
      have h₁ := p.F_deriv hp (zero_lt_one.trans_le hx.1)
      have h₂ := p.F_deriv hp (show 0 < 2-x by linarith [hx.2,hl.1])
      exact (h₁.sub (h₂.comp _ ((hasDerivAt_id' x).const_sub 2))).congr_deriv (by ring)
    have hm : StrictMonoOn g (Icc 1 h) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      rw [interior_Icc]
      intro x hx
      have h₀ : 0 < 2-x := by linarith [hx.2,hl.1]
      have hxy : 2-x < x := by linarith [hx.1]
      have hs' : p.S x < p.S (2-x) := Real.rpow_lt_rpow_of_neg h₀ hxy hk
      have hx₀ := p.S_pos (h₀.trans hxy)
      have hxK := sub_pos.mpr (hx.2.trans hh.2)
      have ht : (p.K-x)*p.S x/x^3 < (p.K-(2-x))*p.S (2-x)/(2-x)^3 := by
        have hv := sub_pos.mpr (hxy.trans (hx.2.trans hh.2))
        have hu := p.S_pos h₀
        gcongr
      rw [(hd _ (Ioo_subset_Icc_self hx)).deriv]
      unfold Fd A
      simp only [div_eq_mul_inv] at ht ⊢
      linarith only [mul_lt_mul_of_pos_left ht (sub_pos.mpr hx.1)]
    have hg := hm ⟨le_rfl,hh.1.le⟩ ⟨hh.1.le,le_rfl⟩ hh.1
    change p.F 1 - p.F (2-1) < _ at hg
    norm_num only at hg
    have hu := (Fl p hp hl.1).monotoneOn ⟨le_rfl,hl.2.le⟩
      (show 2-h ∈ Icc l 1 by constructor <;> linarith [hh.1]) (by linarith)
    unfold g at hg
    linarith only [hg,hu,he]
  have hv : p.K*(1-l)/(p.K-l) < p.K*(h-1)/(p.K-h) := by
    have hp' := zero_lt_one.trans hp.1
    have ha := sub_pos.mpr hl.2
    have hb := sub_pos.mpr hh.2
    have hi := hl.2.trans hh.1
    have he' : 1-l < h-1 := by linarith
    have hg := sub_pos.mpr hh.1
    gcongr
  have h₁ := z_sub_one p (hl.2.trans hp.1).ne
  have h₂ := z_sub_one p hh.2.ne
  simp only [div_eq_mul_inv] at h₁ h₂ hv
  linarith only [h₁,h₂,hv]

theorem paired_slope (hj : J p ≤ 0) (hd : δ p ≤ 3/2)
    {x y : ℝ} (hx : x < 1) (hy : 1 < y) (hxy : 2 < x+y) : S₀ p x < S₀ p y := by
  have h₁ := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x)
    (div_nonpos_of_nonpos_of_nonneg hj (sub_pos.mpr hx).le)
  have h₂ := mul_nonneg (sq_nonneg y) (div_nonneg_of_nonpos hj (sub_neg.mpr hy).le)
  have ht : 0 < x^2+x*y+y^2-δ p*(x+y) := by
    have hs : 0 < 3*(x+y)-4*δ p := by linarith
    linarith only [sq_nonneg (y-x),mul_pos hs (show 0 < x+y by linarith)]
  unfold S₀
  linarith only [h₁,h₂,mul_pos (sub_pos.mpr (hx.trans hy)) ht]

theorem paired_order (hp : p.regular) (hq : 1 < p.q) (hv : 0 < p.V) (hj : J p ≤ 0)
    (hd : δ p ≤ 3/2) {l h : ℝ} (hl : l ∈ Ioo 0 1) (hh : h ∈ Ioo 1 p.K)
    (he : p.F l = p.F h) : f p l < f p h := by
  have hfl := Fl p hp hl.1
  have hfh := Fr p hp hh.2
  obtain ⟨E⟩ := Pullback.of_mono hl.2.le (Fc p hp hl.1) hfl rfl rfl
  obtain ⟨I⟩ := Pullback.of_anti hh.1.le (Fc p hp zero_lt_one) hfh rfl he.symm
  let H := fun t => f p (E.x t)-f p (I.x t)
  have hc : ContinuousOn (f p) (Icc l h) := by
    intro y hy
    exact ((p.S_deriv (hl.1.trans_le hy.1)).continuousAt.mul
      (continuousAt_const.add (continuousAt_const.div (continuousAt_const.sub continuousAt_id)
        (sub_pos.mpr (hy.2.trans_lt hh.2)).ne'))).continuousWithinAt
  have hm : StrictMonoOn H (Icc (p.F l) (p.F 1)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      ((hc.comp E.cont (fun t ht => Icc_subset_Icc_right hh.1.le (E.closed ht))).sub
        (hc.comp I.cont (fun t ht => Icc_subset_Icc_left hl.2.le (I.closed ht))))
    rw [interior_Icc]
    intro t ht
    have hi := I.interior ht
    have hE := E.interior ht
    have hxy := (E.right t (Ioo_subset_Icc_self ht)).trans (I.right t (Ioo_subset_Icc_self ht)).symm
    have hx : E.x t ∈ Ioo 0 1 := ⟨hl.1.trans hE.1,hE.2⟩
    have hy : I.x t ∈ Ioo 1 p.K := ⟨hi.1,hi.2.trans hh.2⟩
    have h₁ := ((p.Fd_sign hp hx.1).1 (.inl hx.2)).ne'
    have h₂ := ((p.Fd_sign hp (zero_lt_one.trans hy.1)).2 hy.1 hy.2).ne
    have he := (fd p hp hv.ne' hx.1 hx.2.ne (hx.2.trans hp.1)).comp t (E.deriv ht (p.F_deriv hp hx.1) h₁)
    have hi := (fd p hp hv.ne' (zero_lt_one.trans hy.1) hy.1.ne' hy.2).comp t
      (I.deriv ht (p.F_deriv hp (zero_lt_one.trans hy.1)) h₂)
    have hh := paired_slope p hj hd (z_low p hp.1 hx.2) (z_middle p hy) (paired p hp hq hx hy hxy)
    have ha : 0 < a p := div_pos hv (pow_pos (sub_pos.mpr hp.1) _)
    change 0 < deriv (f p ∘ E.x - f p ∘ I.x) t
    rw [(he.sub hi).deriv,mul_inv_cancel_right₀ h₁,mul_inv_cancel_right₀ h₂]
    linarith only [mul_lt_mul_of_pos_left hh ha]
  have hlt := hfl ⟨le_rfl,hl.2.le⟩ ⟨hl.2.le,le_rfl⟩ hl.2
  have ht := hm ⟨le_rfl,hlt.le⟩ ⟨hlt.le,le_rfl⟩ hlt
  unfold H at ht
  rw [E.left _ ⟨le_rfl,hl.2.le⟩,E.left _ ⟨hl.2.le,le_rfl⟩,
    I.left _ ⟨le_rfl,hh.1.le⟩,(congrArg I.x he).trans (I.left _ ⟨hh.1.le,le_rfl⟩)] at ht
  linarith only [ht]

theorem necessary (hp : p.regular) (hq : 1 < p.q) (hv : 0 < p.V) {m : ℝ}
    (g : Graph p m) (hm : m < 1) : 0 < J p ∨ 3/2 < δ p := by
  by_contra! hn
  obtain ⟨c,h⟩ := g.low_active hp.1 hm
  obtain ⟨i,hi,e,he,hf,hd⟩ := h.force hp
  have hip := zero_lt_one.trans hi.1
  have hep := g.lp.trans he.1
  have hia := p.A_middle ⟨hi.1,hi.2.trans_le h.cap⟩
  have hea := p.A_low hp.1 he.2
  have hu := g.U_neg hp.1 hm (h.stop.trans_le h.top).le
  have hh : p.S i * p.H i ≤ p.S e * p.H e := by
    rw [p.H_eq hp hip hia.ne,p.H_eq hp hep hea.ne',hf]
    linarith only [hd]
  have hb := paired_order p hp hq hv hn.1 hn.2 ⟨hep,he.2⟩ ⟨hi.1,hi.2.trans_le h.cap⟩ hf.symm
  have h₁ : f p i < p.S i*p.H i := by
    rw [p.H_low]
    exact mul_lt_mul_of_pos_left (by linarith only [div_pos_of_neg_of_neg hu (sub_neg.mpr hi.1)]) (p.S_pos hip)
  have h₂ : p.S e*p.H e < f p e := by
    rw [p.H_low]
    exact mul_lt_mul_of_pos_left (by linarith only [div_neg_of_neg_of_pos hu (sub_pos.mpr he.2)]) (p.S_pos hep)
  exact hh.not_gt ((h₂.trans hb).trans h₁)

end Below
end
end FourCycles.DoubleParams
