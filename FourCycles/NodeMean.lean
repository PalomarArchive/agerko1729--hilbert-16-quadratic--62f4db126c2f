module

public import FourCycles.NodeContact
public import FourCycles.DoubleWall

@[expose] public section

/-!
# The residue bound at the smaller oblique damping root

At equal heights the sum of the two projective ordinates grows as
the pair expands. Consequently if the smooth cubic is reversed at
one pair, it is reversed at every pair between it and the root.
Integration along those pairs then bounds the exterior residue.
-/

noncomputable section
open Set
namespace FourCycles.DoubleParams.Node
variable (p : DoubleParams) (hp : p.regular) (hq : 1 < p.q)

include hp hq in
theorem nested_sum {x y u v : ℝ} (hx : 0 < x) (hu : x < u) (hb : u < j p)
    (hs : 2*j p < x+y) (he : H p x = H p y) (hf : H p u = H p v) :
    u+v < x+y := by
  let m := x+y
  let b := j p
  let f := fun t => H p t-H p (m-t)
  let D := fun t => (b-t)*(density p t-density p (m-t))-(m-2*b)*density p (m-t)
  have hk := zero_lt_one.trans hp.1
  have hj := j_pos p hp.1
  have hK : 0 < p.K*b := mul_pos hk hj
  change 2*b < m at hs
  change u < b at hb
  have ha : StrictAntiOn (H p) (Ici b) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _) (fun t ht =>
      (Hd p hp (hj.trans_le ht)).continuousAt.continuousWithinAt)
    rw [interior_Ici]
    intro t ht
    rw [(Hd p hp (hj.trans ht)).deriv]
    exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (sub_neg.mpr ht) hK)
      (density_pos p hk (hj.trans ht))
  have hd (t : ℝ) (ht : t ∈ Icc x b) : HasDerivAt f (D t/(p.K*b)) t := by
    have ht' : 0 < m-t := by linarith [ht.2,hb,hu,hx]
    refine ((Hd p hp (hx.trans_le ht.1)).sub
      ((Hd p hp ht').comp t ((hasDerivAt_id' t).const_sub m))).congr_deriv ?_
    unfold D b
    ring
  have hD : StrictAntiOn D (Icc x b) := by
    intro s hs' t ht h
    have h₁ := hx.trans_le hs'.1
    have h₂ := h₁.trans h
    have h₃ : t < m-t := by linarith [ht.2]
    have h₄ := h₂.trans h₃
    have h₅ := h₄.trans (sub_lt_sub_left h m)
    have hν := density_anti p hk hq
    have hst := hν h₁ h₂ h
    have hts := hν h₄ h₅ (sub_lt_sub_left h m)
    have hh := hν h₂ h₄ h₃
    have hm := mul_lt_mul_of_pos_left hts (sub_pos.mpr hs)
    have hw := mul_le_mul (sub_le_sub_left h.le b) (sub_le_sub hst.le hts.le)
      (sub_nonneg.mpr hh.le) (sub_nonneg.mpr hs'.2)
    unfold D
    linarith only [hw,hm]
  have hfx : f x = 0 := by simp only [f,m,add_sub_cancel_left,he,sub_self]
  have hfb : 0 < f b := by
    have hh : b < m-b := by linarith
    exact sub_pos.mpr (ha (show b ≤ b from le_rfl) hh.le hh)
  have hu' : 0 < f u := by
    rcases lt_or_ge (D u) 0 with hn|hn
    · apply hfb.trans
      refine (strictAntiOn_of_deriv_neg (convex_Icc u b)
        (fun t ht => (hd t ⟨hu.le.trans ht.1,ht.2⟩).continuousAt.continuousWithinAt) ?_)
        (left_mem_Icc.mpr hb.le) (right_mem_Icc.mpr hb.le) hb
      rw [interior_Icc]
      intro t ht
      have ht' : t ∈ Icc x b := ⟨(hu.trans ht.1).le,ht.2.le⟩
      rw [(hd _ ht').deriv]
      exact div_neg_of_neg_of_pos ((hD ⟨hu.le,hb.le⟩ ht' ht.1).trans hn) hK
    apply hfx.symm.trans_lt
    refine Excursion.rises hu (fun t ht => (hd t ⟨ht.1,ht.2.trans hb.le⟩).continuousAt.continuousWithinAt) ?_
    intro t ht
    have ht' : t ∈ Icc x b := ⟨ht.1.le,(ht.2.trans hb).le⟩
    rw [(hd _ ht').deriv]
    exact div_pos (hn.trans_lt (hD ht' ⟨hu.le,hb.le⟩ ht.2)) hK
  change u+v < m
  by_contra! hn
  have h₁ : b ≤ m-u := by linarith
  have h₂ : m-u ≤ v := by linarith
  have h₃ := ha.antitoneOn h₁ (h₁.trans h₂) h₂
  unfold f at hu'
  linarith only [hu',h₃,hf]

private def psi (x m : ℝ) := m-x+x^2/m

private theorem psi_lt {x u m n : ℝ} (hx : 0 < x) (hu : x < u) (hm : 2*u < m) (hn : m < n) :
    psi u m < psi x n := by
  have hm' : 0 < m := by linarith
  have hn' := hm'.trans hn
  have hh : x < m := by linarith
  have hs : x^2 < m*n := by
    rw [pow_two]
    exact mul_lt_mul_of_pos_of_nonneg hh.le (hh.trans hn) hx hn'.le
  calc
    _ < psi x m := by
      rw [←sub_pos,show psi x m-psi u m = (u-x)*(m-u-x)/m by unfold psi; field_simp; ring]
      exact div_pos (mul_pos (sub_pos.mpr hu) (by linarith)) hm'
    _ < _ := by
      rw [←sub_pos,show psi x n-psi x m = (n-m)*(m*n-x^2)/(m*n) by unfold psi; field_simp; ring]
      exact div_pos (mul_pos (sub_pos.mpr hn) (sub_pos.mpr hs)) (mul_pos hm' hn')

private theorem cubic_lt {x y : ℝ} (hx : 0 < x) (hy : x < y) :
    cubic p y < cubic p x ↔ psi x (x+y) < p.q-j p-2 := by
  have hs : 0 < x+y := by linarith
  rw [←sub_pos,show cubic p x-cubic p y =
    ((y-x)*(x+y))*(p.q-j p-2-psi x (x+y)) by unfold cubic psi; field_simp; ring,
    mul_pos_iff_of_pos_left (mul_pos (sub_pos.mpr hy) hs),sub_pos]

include hp hq in
theorem nested_cubic (w : p.LowerContact) (hc : cubic p (z p w.n) < cubic p (z p w.l))
    {l n : ℝ} (hl : l ∈ Ioo w.l 1) (hn : n ∈ Ioo 1 w.n) (he : p.F l = p.F n) :
    cubic p (z p n) < cubic p (z p l) := by
  have hk := zero_lt_one.trans hp.1
  have hx : w.l ∈ Ioo 0 p.K := ⟨w.pos,w.low.trans hp.1⟩
  have hy : w.n ∈ Ioo 0 p.K := ⟨zero_lt_one.trans w.inner,w.top⟩
  have hu : l ∈ Ioo 0 p.K := ⟨w.pos.trans hl.1,hl.2.trans hp.1⟩
  have hv : n ∈ Ioo 0 p.K := ⟨zero_lt_one.trans hn.1,hn.2.trans w.top⟩
  have hxy := z_mono p hk hx.2 hy.2 (w.low.trans w.inner)
  have huv := z_mono p hk hu.2 hv.2 (hl.2.trans hn.1)
  have hx' := z_pos p hx
  have hxu := z_mono p hk hx.2 hu.2 hl.1
  have hub : z p l < j p := z_mono p hk hu.2 hp.1 hl.2
  have hs := equal_sum p hp hq ⟨w.pos,w.low⟩ ⟨w.inner,w.top⟩ w.height
  have hh := nested_sum p hp hq hx' hxu hub hs (by rw [H,H,Y_inv p hx,Y_inv p hy,w.height])
    (show H p (z p l) = H p (z p n) by rw [H,H,Y_inv p hu,Y_inv p hv,he])
  rw [cubic_lt p hx' hxy] at hc
  rw [cubic_lt p (z_pos p hu) huv]
  exact (psi_lt hx' hxu (by linarith) hh).trans hc

private def remainder (y : ℝ) := p.S y*(1/(p.K-y)-j p*(p.q-1-j p)/(p.q-1))

include hp hq in
private theorem remainder_deriv {y : ℝ} (hy : y ∈ Ioo 0 p.K) :
    HasDerivAt (remainder p) (-p.Fd y*j p*cubic p (z p y)) y := by
  have hn := (sub_pos.mpr hy.2).ne'
  have hj := (sub_pos.mpr hp.1).ne'
  have hm := (sub_pos.mpr hq).ne'
  have hd := (hasDerivAt_const y (1:ℝ)).div ((hasDerivAt_id' y).const_sub p.K) hn
  refine ((p.S_deriv hy.1).mul (hd.sub_const (j p*(p.q-1-j p)/(p.q-1)))).congr_deriv ?_
  dsimp [Fd,A,k,cubic,z,j]
  field_simp [hy.1.ne']
  ring

include hp hq in
private theorem remainder_lt (w : p.LowerContact) (hc : cubic p (z p w.n) < cubic p (z p w.l)) :
    remainder p w.n < remainder p w.l := by
  have hl : ∀ x ∈ Icc w.l 1, x ∈ Ioo 0 p.K :=
    fun _ hx => ⟨w.pos.trans_le hx.1,hx.2.trans_lt hp.1⟩
  have hn : ∀ x ∈ Icc 1 w.n, x ∈ Ioo 0 p.K :=
    fun _ hx => ⟨zero_lt_one.trans_le hx.1,hx.2.trans_lt w.top⟩
  have hc₁ : ContinuousOn p.F (Icc w.l 1) :=
    fun _ hx => (p.F_deriv hp (hl _ hx).1).continuousAt.continuousWithinAt
  have hc₂ : ContinuousOn p.F (Icc 1 w.n) :=
    fun _ hx => (p.F_deriv hp (hn _ hx).1).continuousAt.continuousWithinAt
  have h₁ : StrictMonoOn p.F (Icc w.l 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc₁
    rw [interior_Icc]
    intro x hx
    have ht := w.pos.trans hx.1
    rw [(p.F_deriv hp ht).deriv]
    exact (p.Fd_sign hp ht).1 (.inl hx.2)
  have h₂ : StrictAntiOn p.F (Icc 1 w.n) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hc₂
    rw [interior_Icc]
    intro x hx
    have ht := zero_lt_one.trans hx.1
    rw [(p.F_deriv hp ht).deriv]
    exact (p.Fd_sign hp ht).2 hx.1 (hx.2.trans w.top)
  obtain ⟨v⟩ := Pullback.of_anti w.inner.le hc₂ h₂ rfl w.height.symm
  let f := fun x => remainder p (v.x (p.F x)) - remainder p x
  have hL := left_mem_Icc.mpr w.low.le
  have hR := right_mem_Icc.mpr w.low.le
  have hm : MapsTo p.F (Icc w.l 1) (Icc (p.F w.l) (p.F 1)) :=
    fun _ hx => ⟨h₁.monotoneOn hL hx hx.1,h₁.monotoneOn hx hR hx.2⟩
  have h₃ : ContinuousOn (remainder p) (Icc w.l 1) :=
    fun _ hx => (remainder_deriv p hp hq (hl _ hx)).continuousAt.continuousWithinAt
  have h₄ : ContinuousOn (remainder p) (Icc 1 w.n) :=
    fun _ hx => (remainder_deriv p hp hq (hn _ hx)).continuousAt.continuousWithinAt
  have hF : ContinuousOn f (Icc w.l 1) := (((h₄.comp v.cont v.closed).comp hc₁ hm).sub h₃)
  have hr := Excursion.rises w.low hF (by
    intro x hx
    have hh := Ioo_subset_Icc_self hx
    have ht : p.F x ∈ Ioo (p.F w.l) (p.F 1) := ⟨h₁ hL hh hx.1,h₁ hh hR hx.2⟩
    let y := v.x (p.F x)
    have hy : y ∈ Ioo 1 w.n := v.interior ht
    have hz : p.F x = p.F y := (v.right _ (Ioo_subset_Icc_self ht)).symm
    have hy' := hn _ (Ioo_subset_Icc_self hy)
    have hg := (p.Fd_sign hp hy'.1).2 hy.1 hy'.2
    have hk := (p.Fd_sign hp (hl _ hh).1).1 (.inl hx.2)
    have hv : HasDerivAt v.x (p.Fd y)⁻¹ (p.F x) := v.deriv ht (p.F_deriv hp hy'.1) hg.ne
    have hd : HasDerivAt f (p.Fd x*j p*(cubic p (z p x)-cubic p (z p y))) x := by
      refine ((((remainder_deriv p hp hq hy').comp _ hv).comp x (p.F_deriv hp (hl _ hh).1)).sub
        (remainder_deriv p hp hq (hl _ hh))).congr_deriv ?_
      field_simp [hg.ne]
      ring
    rw [hd.deriv]
    exact mul_pos (mul_pos hk (j_pos p hp.1)) (sub_pos.mpr (nested_cubic p hp hq w hc hx hy hz)))
  have hv : v.x (p.F w.l) = w.n :=
    (congrArg v.x w.height).trans (v.left _ (right_mem_Icc.mpr w.inner.le))
  unfold f at hr
  rw [hv,v.left _ (left_mem_Icc.mpr w.inner.le),sub_self,sub_neg] at hr
  exact hr

include hp hq in
theorem contact_cubic (w : p.LowerContact) (hu : 0 < p.U) (hv : 0 < p.V) (hd : 0 < delta p)
    (hl : 2*p.q-1 < (2*p.q+1)*w.l) : cubic p (z p w.n) < cubic p (z p w.l) := by
  have hn := hl.trans (mul_lt_mul_of_pos_left (w.low.trans w.inner) (show 0 < 2*p.q+1 by linarith))
  have hb := bracket_pos p hq hl w.low.ne
  have hc := bracket_pos p hq hn w.inner.ne'
  have ha : 0 < p.A w.l :=
    mul_pos_of_neg_of_neg (sub_neg.mpr w.low) (sub_neg.mpr (w.low.trans hp.1))
  have hA : p.A w.n < 0 := mul_neg_of_pos_of_neg (sub_pos.mpr w.inner) (sub_neg.mpr w.top)
  have h₁ := mul_pos (div_pos (sq_pos_of_pos w.pos) ha) (add_pos hd (mul_pos hu hb))
  have h₂ := mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg (sq_pos_of_pos (zero_lt_one.trans w.inner)) hA)
    (add_pos hd (mul_pos hu hc))
  have hs := w.slope
  rw [slope_cubic p hp hA.ne,slope_cubic p hp ha.ne'] at hs
  apply (mul_lt_mul_iff_right₀ (mul_pos hv (j_pos p hp.1))).mp
  linarith only [hs,h₁,h₂]

include hp in
private theorem force_split {y : ℝ} (hy : y ∈ Ioo 0 p.K) (hn : y ≠ 1) :
    p.D y = -p.γ*p.F y + p.V*remainder p y + p.S y*(p.U/(1-y)-delta p/(p.q-1)) := by
  rw [p.D_eq hp hy.1.ne' hn hy.2.ne]
  unfold k delta remainder
  rw [show 1-p.q = -(p.q-1) by ring,show y-1 = -(1-y) by ring,show y-p.K = -(p.K-y) by ring]
  simp only [div_neg]
  ring

include hp hq in
theorem contact_residue (w : p.LowerContact) (hu : 0 < p.U) (hv : 0 < p.V) (hd : 0 < delta p)
    (hl : 2*p.q-1 < (2*p.q+1)*w.l) : p.U < 2/(2*p.q+1)*(delta p/(p.q-1)) := by
  have hc := contact_cubic p hp hq w hu hv hd hl
  have h₁ := mul_lt_mul_of_pos_left (remainder_lt p hp hq w hc) hv
  have hn := zero_lt_one.trans w.inner
  have hm := div_pos hd (sub_pos.mpr hq)
  have hu' := div_neg_of_pos_of_neg hu (sub_neg.mpr w.inner)
  have h₂ := mul_neg_of_pos_of_neg (p.S_pos hn) (sub_neg.mpr (hu'.trans hm))
  have hh := w.force
  rw [force_split p hp ⟨w.pos,w.low.trans hp.1⟩ w.low.ne,
    force_split p hp ⟨hn,w.top⟩ w.inner.ne',w.height] at hh
  have hlow : p.U/(1-w.l) < delta p/(p.q-1) := by
    by_contra! h
    have h₃ := mul_nonneg (p.S_pos w.pos).le (sub_nonneg.mpr h)
    linarith only [h₁,h₂,h₃,hh]
  have hw : 1-w.l < 2/(2*p.q+1) := by rw [lt_div_iff₀ (by linarith)]; linarith only [hl]
  exact ((div_lt_iff₀ (sub_pos.mpr w.low)).mp hlow).trans
    (by rw [mul_comm]; exact mul_lt_mul_of_pos_right hw hm)

end FourCycles.DoubleParams.Node
