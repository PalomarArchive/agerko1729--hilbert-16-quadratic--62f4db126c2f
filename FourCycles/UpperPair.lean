module

public import FourCycles.UpperContact
public import FourCycles.ObliqueMean

@[expose] public section

/-!
# Equal-height inverse branches for the upper mean test (Lemmas 10.3 and 12.5)

The inverse on the interior branch is continued past the contact.
This gives a two-sided derivative of the gap there.
-/

noncomputable section
open Set Filter
open scoped Topology

namespace FourCycles.Oblique.UpperMean

def posn (z : ℝ) := 1+1/z

theorem posn_gt {z : ℝ} (hz : 0 < z) : 1 < posn z :=
  lt_add_of_pos_right _ (one_div_pos.mpr hz)

theorem posn_inv (y : ℝ) : posn (1/(y-1)) = y := by simp [posn]

theorem posn_anti {x y : ℝ} (hx : 0 < x) (hxy : x < y) : posn y < posn x :=
  add_lt_add_right (one_div_lt_one_div_of_lt hx hxy) 1

private theorem posn_deriv {z : ℝ} (hz : 0 < z) : HasDerivAt posn (-1/z^2) z := by
  refine (((hasDerivAt_const z 1).div (hasDerivAt_id' z) hz.ne').const_add 1).congr_deriv ?_
  ring

variable (p : DoubleParams) {a b : ℝ}

def H (z : ℝ) := p.F (posn z)

private theorem powers (hq : p.q = -a) (z : ℝ) : p.S (posn z) = S a z := by
  unfold DoubleParams.S DoubleParams.k posn S
  rw [hq,show 1- -a = a+1 by ring]

private theorem Hd (hp : p.regular) (hq : p.q = -a) (hb : 0 < b) (hK : p.K = posn b)
    {z : ℝ} (hz : 0 < z) :
    HasDerivAt (H p) ((z-b)*W a z/b) z := by
  refine ((p.F_deriv hp (zero_lt_one.trans (posn_gt hz))).comp z (posn_deriv hz)).congr_deriv ?_
  unfold DoubleParams.Fd DoubleParams.A
  rw [powers p hq z,hK]
  unfold posn W
  field_simp
  ring

private theorem pair_exists (hp : p.regular) (hq : p.q = -a) (hb : 0 < b) (hK : p.K = posn b)
    {x y : ℝ} (hx : 0 < x) (hxb : x < b) (hby : b < y) (he : H p x = H p y) :
    ∃ h : Pair a b, h.x = b-x ∧ h.i h.x = y ∧
      ∀ᶠ t in 𝓝 h.x, H p (b-t) = H p (h.i t) := by
  have hd {z : ℝ} (hz : 0 < z) := Hd p hp hq hb hK hz
  have hc (c d : ℝ) (hcd : 0 < c) : ContinuousOn (H p) (Icc c d) :=
    fun _ h => (hd (hcd.trans_le h.1)).continuousAt.continuousWithinAt
  have ha : StrictAntiOn (H p) (Icc x b) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (hc _ _ hx)
    rw [interior_Icc]
    intro z hz
    have hs := hx.trans hz.1
    rw [(hd hs).deriv]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hz.2) (W_pos a hs)) hb
  have hm : StrictMonoOn (H p) (Icc b (y+1)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hc _ _ hb)
    rw [interior_Icc]
    intro z hz
    have hs := hb.trans hz.1
    rw [(hd hs).deriv]
    exact div_pos (mul_pos (sub_pos.mpr hz.1) (W_pos a hs)) hb
  have hy₁ : y < y+1 := by linarith
  have hyb := hby.trans hy₁
  have hy : H p y < H p (y+1) := hm ⟨hby.le,hy₁.le⟩ ⟨hyb.le,le_rfl⟩ hy₁
  obtain ⟨I⟩ := DoubleParams.Pullback.of_mono hyb.le (hc b (y+1) hb) hm rfl rfl
  let f := fun t => H p (b-t)
  let Y := fun t => I.x (f t)-b
  have hx' : 0 < b-x := sub_pos.mpr hxb
  have htpos (t : ℝ) (ht : t ∈ Icc 0 (b-x)) : 0 < b-t := by linarith [ht.2]
  have hfp (t : ℝ) (ht : t ∈ Icc 0 (b-x)) : HasDerivAt f (t*W a (b-t)/b) t := by
    refine ((hd (htpos t ht)).comp t ((hasDerivAt_id' t).const_sub b)).congr_deriv ?_
    ring
  have hfr (t : ℝ) (ht : t ∈ Ioc 0 (b-x)) : f t ∈ Ioo (H p b) (H p (y+1)) := by
    have hz : b-t ∈ Icc x b := ⟨by linarith [ht.2],by linarith [ht.1]⟩
    refine ⟨ha hz ⟨hxb.le,le_rfl⟩ (by linarith [ht.1]),?_⟩
    exact (ha.antitoneOn ⟨le_rfl,hxb.le⟩ hz hz.1).trans_lt (he.trans_lt hy)
  have hfc : ContinuousOn f (Icc 0 (b-x)) := fun t ht => (hfp t ht).continuousAt.continuousWithinAt
  have hfm : MapsTo f (Icc 0 (b-x)) (Icc (H p b) (H p (y+1))) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | hs
    · simp only [f,sub_zero]
      exact ⟨le_rfl,(hm ⟨le_rfl,hyb.le⟩ ⟨hyb.le,le_rfl⟩ hyb).le⟩
    exact Ioo_subset_Icc_self (hfr t ⟨hs,ht.2⟩)
  have hi (t : ℝ) : b+Y t = I.x (f t) := by unfold Y; ring
  have hyp (t : ℝ) (ht : t ∈ Ioc 0 (b-x)) : 0 < Y t :=
    sub_pos.mpr (I.interior (hfr t ht)).1
  have hode (t : ℝ) (ht : t ∈ Ioc 0 (b-x)) :
      HasDerivAt Y (t*W a (b-t)/(Y t*W a (b+Y t))) t := by
    have hr := hfr t ht
    have htz := (I.interior hr).1
    have hd' : 0 < (I.x (f t)-b)*W a (I.x (f t))/b :=
      div_pos (mul_pos (sub_pos.mpr htz) (W_pos a (hb.trans htz))) hb
    have H := I.deriv hr (hd (hb.trans htz)) hd'.ne'
    refine ((H.comp t (hfp t ⟨ht.1.le,ht.2⟩)).sub_const b).congr_deriv ?_
    rw [hi]
    unfold Y
    field_simp
  have h₀ : Y 0 = 0 := by simp only [Y,f,sub_zero,I.left b ⟨le_rfl,hyb.le⟩,sub_self]
  let h : Pair a b := ⟨b-x,Y,hx',by linarith,h₀,(I.cont.comp hfc hfm).sub continuousOn_const,hyp,hode⟩
  refine ⟨h,rfl,?_,?_⟩
  · change b+Y (b-x) = y
    rw [hi,show f (b-x) = H p y by simpa [f] using he,I.left y ⟨hby.le,hy₁.le⟩]
  have hr := hfr (b-x) ⟨hx',le_rfl⟩
  have hf := (hfp (b-x) ⟨hx'.le,le_rfl⟩).continuousAt
  filter_upwards [hf.eventually (Icc_mem_nhds hr.1 hr.2)] with t ht
  change f t = H p (b+Y t)
  rw [hi,I.right _ ht]

private def force (z : ℝ) := p.D (posn z)

private theorem force_d (hp : p.regular) (hq : p.q = -a) (hb : 0 < b)
    (hK : p.K = posn b) {z : ℝ} (hz : 0 < z) (hn : posn z ≠ p.K) :
    HasDerivAt (force p) (-p.slope (posn z)*((z-b)*W a z/b)) z := by
  have he := ((p.F_deriv hp (zero_lt_one.trans (posn_gt hz))).comp z (posn_deriv hz)).unique
    (Hd p hp hq hb hK hz)
  refine ((p.D_deriv hp (zero_lt_one.trans (posn_gt hz)) (posn_gt hz).ne' hn).comp z
    (posn_deriv hz)).congr_deriv ?_
  rw [← he]; ring

private theorem force_eq (hp : p.regular) (hq : p.q = -a) (hb : 0 < b)
    (hK : p.K = posn b) {z : ℝ} (hz : 0 < z) (hn : z ≠ b) :
    force p z = -p.γ*H p z+S a z*(p.L/p.k-p.U*z-p.V*(b*z/(b-z))) := by
  have hy := posn_gt hz
  have hn' : posn z ≠ p.K := by
    rw [hK]
    rcases hn.lt_or_gt with h | h
    · exact (posn_anti hz h).ne'
    · exact (posn_anti hb h).ne
  unfold force
  rw [p.D_eq hp (zero_lt_one.trans hy).ne' hy.ne' hn',powers p hq]
  have h₁ : p.U/(posn z-1) = p.U*z := by simp [posn]
  have h₂ : p.V/(posn z-p.K) = p.V*(b*z/(b-z)) := by
    have h' : posn z-p.K = (b-z)/(b*z) := by rw [hK]; unfold posn; field_simp; ring
    rw [h',div_div_eq_mul_div]
    ring
  rw [h₁,h₂]
  rfl

private theorem divided (hp : p.regular) (hq : p.q = -a) (ha : 0 < a)
    (hK : p.K = posn b) (h : Pair a b) (ε t : ℝ) (ht : 0 < t) (ht' : t < b)
    (hy : 0 < h.Y t) (he : H p (b-t) = H p (h.i t)) :
    h.D t*h.gap (ε*(p.L/p.k)) (ε*p.U) (ε*p.V) t =
      ε*(force p (b-t)-force p (h.i t)) := by
  have hb := h.b_pos
  have hz := sub_pos.mpr ht'
  have hi : b < h.i t := lt_add_of_pos_right _ hy
  have hz' : b-t < b := by linarith
  have hs := S_pos a hz
  have hd : S a (h.i t) < S a (b-t) := S_anti ha hz (hb.trans hi) (hz'.trans hi)
  have hd' := (sub_pos.mpr hd).ne'
  have hd'' : 1-S a (h.i t)/S a (b-t) ≠ 0 := (sub_pos.mpr ((div_lt_one hs).mpr hd)).ne'
  rw [force_eq p hp hq hb hK hz hz'.ne,force_eq p hp hq hb hK (hb.trans hi) hi.ne',he]
  rw [show b-(b-t) = t by ring,show b-h.i t = -h.Y t by unfold Pair.i; ring]
  unfold Pair.gap Pair.T₁ Pair.TK Pair.D Pair.N
  dsimp only
  generalize S a (b-t) = A, S a (h.i t) = B at *
  generalize p.L/p.k = L
  field_simp
  ring

/-- Physical equal-height data yield the divided-gap test with the
actual coefficients and actual exterior coordinate. -/
theorem contact_pair_pos (hp : p.regular) (ha : 0 < a) (hq : p.q = -a)
    (hb : 0 < b) (hK : p.K = posn b) {ε : ℝ} (w : p.UpperContact ε) :
    ∃ h : Pair a b, b-h.x = 1/(w.n-1) ∧ h.i h.x = 1/(w.l-1) ∧
      h.gap (ε*(p.L/p.k)) (ε*p.U) (ε*p.V) h.x = 0 ∧
      deriv (h.gap (ε*(p.L/p.k)) (ε*p.U) (ε*p.V)) h.x ≤ 0 := by
  let x := 1/(w.n-1)
  let y := 1/(w.l-1)
  have hx : 0 < x := one_div_pos.mpr (sub_pos.mpr (hp.1.trans w.outer))
  have hy : 0 < y := one_div_pos.mpr (sub_pos.mpr w.low)
  have hx' : posn x = w.n := posn_inv _
  have hy' : posn y = w.l := posn_inv _
  have hk : 1/(p.K-1) = b := by rw [hK]; simp [posn]
  have hxb : x < b := hk ▸ one_div_lt_one_div_of_lt (sub_pos.mpr hp.1) (sub_lt_sub_right w.outer 1)
  have hby : b < y := hk ▸ one_div_lt_one_div_of_lt (sub_pos.mpr w.low) (sub_lt_sub_right w.inner 1)
  have hf : H p x = H p y := by unfold H; rw [hx',hy',w.height]
  obtain ⟨h,he,hi,hnear⟩ := pair_exists p hp hq hb hK hx hxb hby hf
  have he' : b-h.x = x := by linarith only [he]
  let f := h.gap (ε*(p.L/p.k)) (ε*p.U) (ε*p.V)
  have ht : h.x ∈ Ioc 0 h.x := ⟨h.hx,le_rfl⟩
  have hdn := h.D_pos ha ht
  have hyd := h.ode h.x ht
  have hd : (fun t => h.D t*f t) =ᶠ[𝓝 h.x] fun t => ε*(force p (b-t)-force p (h.i t)) := by
    filter_upwards [Ioo_mem_nhds h.hx h.hxb,hnear,continuousAt_const.eventually_lt
      hyd.continuousAt (h.pos _ ht)] with t ht he htp
    exact divided p hp hq ha hK h ε t ht.1 ht.2 htp he
  have h₀ : f h.x = 0 := by
    have hh := hd.self_of_nhds
    dsimp only [force] at hh
    rw [he',hi,hx',hy',w.force,sub_self,mul_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_left hdn.ne'
  refine ⟨h,he',hi,h₀,?_⟩
  have h₁ : DifferentiableAt ℝ h.T₁ h.x :=
    ((h.N_deriv ht).div (h.D_deriv ht) hdn.ne').differentiableAt
  obtain ⟨d,_,hdK⟩ := (h.TK_bounds ha ht).2
  have hdf : DifferentiableAt ℝ f h.x :=
    ((((h₁.hasDerivAt.const_mul (ε*p.U)).const_sub (ε*(p.L/p.k))).sub
      (hdK.const_mul (ε*p.V)))).differentiableAt
  have hL := (h.D_deriv ht).mul hdf.hasDerivAt
  have hdx := force_d p hp hq hb hK hx (by rw [hx']; exact w.outer.ne')
  have hdy := force_d p hp hq hb hK hy (by rw [hy']; exact w.inner.ne)
  have hₓ : HasDerivAt (fun t => force p (b-t))
      (-p.slope w.n*(h.x*W a x/b)) h.x := by
    rw [hx',←he'] at hdx
    refine (hdx.comp h.x ((hasDerivAt_id' _).const_sub b)).congr_deriv ?_
    rw [he',he]
    ring
  have hᵧ : HasDerivAt (fun t => force p (h.i t))
      (-p.slope w.l*(h.x*W a x/b)) h.x := by
    rw [hy',←hi] at hdy
    refine (hdy.comp h.x (hyd.const_add b)).congr_deriv ?_
    rw [he']
    have hz : 0 < W a (h.i h.x) := hi.symm ▸ W_pos a hy
    have hh := h.pos h.x ht
    unfold Pair.i at hz ⊢
    field_simp
    ring
  have hv := ((hₓ.sub hᵧ).const_mul ε).congr_of_eventuallyEq hd
  have hh := hL.unique hv
  rw [h₀,mul_zero,zero_add] at hh
  change deriv f h.x ≤ 0
  apply nonpos_of_mul_nonpos_right _ hdn
  have hg := mul_le_mul_of_nonneg_right w.slope (div_pos (mul_pos h.hx (W_pos a hx)) hb).le
  linarith only [hh,hg]

theorem contact_pair (hp : p.regular) (ha : 1 < a) (hq : p.q = -a)
    (hb : 0 < b) (hK : p.K = posn b) {ε : ℝ} (w : p.UpperContact ε) :
    ∃ h : Pair a b, b-h.x = 1/(w.n-1) ∧ h.i h.x = 1/(w.l-1) ∧
      h.gap (ε*(p.L/p.k)) (ε*p.U) (ε*p.V) h.x = 0 ∧
      deriv (h.gap (ε*(p.L/p.k)) (ε*p.U) (ε*p.V)) h.x ≤ 0 :=
  contact_pair_pos p hp (zero_lt_one.trans ha) hq hb hK w

end FourCycles.Oblique.UpperMean
