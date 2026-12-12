module

public import FourCycles.StripNumerator

@[expose] public section

/-! # A rising divided secant forces T > 1/100 (§7.2) -/

namespace FourCycles.SinhPair
open Real Filter FourCycles.Saddle FourCycles.One
open scoped Topology
noncomputable section
variable {p : Params} {l n : ℝ}

theorem secant_falls (hp : p.saddleRange) (hq' : 1/3 < p.q) (hk : 0 < p.k)
    (s : Strip (m p) p.A) (h : Pair p l n) (hs : T p l n ≤ 1/100) :
    deriv (DStar p) (height p l) < 0 := by
  have hq : 0 < p.q := by linarith
  have hm' := s.upper
  let x := fun t => X p (left p t) (right p t)
  let y := fun t => Y (left p t) (right p t)
  let t := height p l
  have hL : left p t = l := (h.final hp).1
  have hN : right p t = n := (h.final hp).2
  have hm : 0 < m p := div_pos hk hq
  have hl : HasDerivAt (left p) (heightD p l)⁻¹ t := left_deriv p hp h.pos h.lower
  have hn : HasDerivAt (right p) (heightD p n)⁻¹ t := by
    rw [show t=height p n from h.equal]; exact right_deriv p hp h.upper
  have hl' := hl.log (hL.symm ▸ h.pos.ne')
  have hn' := hn.log (hN.symm ▸ h.high.ne')
  let dx := p.q*(((heightD p n)⁻¹/n-(heightD p l)⁻¹/l)/2)
  have hdx : 0 < dx := by
    have dl : (heightD p l)⁻¹ < 0 := by
      rw [← one_div]; exact one_div_neg.mpr (heightD_left p h.pos h.lower)
    exact mul_pos hq (div_pos (sub_pos.mpr ((div_neg_of_neg_of_pos dl h.pos).trans
      (div_pos (inv_pos.mpr (heightD_right p h.high h.upper)) h.high))) (by norm_num))
  have hx : HasDerivAt x dx t := by
    have ht := ((hn'.sub hl').div_const 2).const_mul p.q
    rw [hL,hN] at ht
    exact ht
  have hy : DifferentiableAt ℝ y t := ((hn'.add hl').div_const 2).exp.differentiableAt
  have hx' : x t=X p l n := by unfold x; rw [hL,hN]
  have hy' : y t=Y l n := by unfold y; rw [hL,hN]
  have hroot : Root (m p) p.A (x t) (y t) := by
    rw [hx',hy']
    exact ⟨X_pos hq h.pos (h.lower.trans h.upper),exp_pos _,hm,hm',hp.1,
      quadratic hq hk h.pos (h.lower.trans h.upper) h.equal⟩
  have hyd := hroot.y_deriv hx hy (by
    filter_upwards [local_pair hp h] with u hu
    exact quadratic hq hk hu.pos (hu.lower.trans hu.upper) hu.equal)
  let d := dx / x t
  have hd : 0 < d := div_pos hdx hroot.x_pos
  have hl₀ := h.pos
  have hn₀ := h.high
  let v := rateY (m p) p.A (x t) (y t)
  let z := fun u => y u / R (m p) (x u)
  let f := fun u => (1+left p u)*(1+right p u)
  have hz := R_pos hm hroot.x_pos
  have hN' : 150 < n := n_large hp hq' hk (show 1 ≤ m p by linarith only [s.lower]) s.right.le h hs
  obtain ⟨h₁,h₂,_⟩ := exponents hq h.pos h.high
  rw [← hx',← hy'] at h₁ h₂
  have ht := hroot.x_bound s h.lower hN' h₂ h₁
  have hlow := hroot.l_bound s ht h₂
  obtain ⟨hz',hslow⟩ := hroot.numerator_slow s ht
  have hfast := denominator_fast hroot.x_pos s.lower h.pos hlow hN' (hroot.y_rate_lower s ht)
  have hv : ((heightD p n)⁻¹/n+(heightD p l)⁻¹/l)/2 = d*v := by
    have hh := ((hn'.add hl').div_const 2).exp
    have he := hh.unique hyd
    change y t*(((heightD p n)⁻¹/right p t+(heightD p l)⁻¹/left p t)/2) = y t*d*v at he
    rw [hN,hL,mul_assoc] at he
    exact mul_left_cancel₀ hroot.y_pos.ne' he
  have hd' : ((heightD p n)⁻¹/n-(heightD p l)⁻¹/l)/2 = d*((m p+1)*x t) := by
    have hi : (m p+1)*p.q=1 := by unfold m Params.k; field_simp; ring
    have hu : d*x t=dx := div_mul_cancel₀ _ hroot.x_pos.ne'
    rw [show d*((m p+1)*x t)=(m p+1)*(d*x t) by ring,hu]
    unfold dx
    rw [← mul_assoc,hi,one_mul]
  have hv₁ : (heightD p n)⁻¹ = d*(v+(m p+1)*x t)*n := by
    apply (div_eq_iff hn₀.ne').mp
    linarith only [hv,hd']
  have hv₂ : (heightD p l)⁻¹ = d*(v-(m p+1)*x t)*l := by
    apply (div_eq_iff hl₀.ne').mp
    linarith only [hv,hd']
  let dz := d*((v-r (m p) (x t))*z t)
  let df := d*((v+(m p+1)*x t)*n*(1+l)+(v-(m p+1)*x t)*l*(1+n))
  have hdz : HasDerivAt z dz t := by
    convert! hyd.div ((R_deriv hm hroot.x_pos).comp t hx) hz.ne' using 1
    simp only [dz,d,v,z,Function.comp_apply]
    field_simp
  have hdf : HasDerivAt f df t := by
    convert! (hl.const_add 1).mul (hn.const_add 1) using 1
    rw [hL,hN,hv₁,hv₂]
    unfold df; ring
  have hf : f t=(1+l)*(1+n) := by unfold f; rw [hL,hN]
  have hf' : 0 < f t := by rw [hf]; positivity
  have hder : HasDerivAt (DStar p) ((dz*f t-(z t-1)*df)/(f t)^2) t := by
    apply ((hdz.sub_const 1).div hdf hf'.ne').congr_of_eventuallyEq
    filter_upwards [local_pair hp h] with u hu
    change -D p (left p u) (right p u) = _
    rw [(divided hq hk hu).1,← neg_div,neg_sub]
    rfl
  change deriv (DStar p) t < 0
  rw [hder.deriv]
  apply div_neg_of_neg_of_pos _ (sq_pos_of_pos hf')
  have hD : dz < d*(29/10*x t*(z t-1)) := mul_lt_mul_of_pos_left hslow hd
  have hF : d*(29/10*x t*f t) < df := by rw [hf]; exact mul_lt_mul_of_pos_left hfast hd
  linarith only [mul_lt_mul_of_pos_right hD hf',mul_lt_mul_of_pos_left hF
    (show 0 < z t-1 from sub_pos.mpr hz')]

theorem pole_cut (hp : p.saddleRange) (hq : 1/3 < p.q) (hk : 0 < p.k)
    (s : Strip (One.index p) p.A) (h : Pair p l n) (hd : 0 ≤ deriv (DStar p) (height p l)) :
    1/100 < T p l n :=
  lt_of_not_ge (fun ht => hd.not_gt (secant_falls hp hq hk s h ht))

end
end FourCycles.SinhPair
