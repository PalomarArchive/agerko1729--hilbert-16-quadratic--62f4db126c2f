module

public import FourCycles.StableOccupation

@[expose] public section

/-!
# The excess of a stable opposite-root profile at low indices

Compare the moment ratio with the radius `k/q` by contracting both
positions by the same factor. The potential identity bounds this factor
by the square root of the radius ratio.
-/

namespace FourCycles.One
open Set Saddle
noncomputable section
variable {p : Params} {l n : ℝ}

theorem Pair.accumulated (u : Pair p l n) (hp : p.saddleRange) (f g : ℝ → ℝ)
    (hd : ∀ y, 0 < y → HasDerivAt f (g y*heightD p y) y) :
    ∃ a b : ℝ, Pair p a b ∧ f n-f l = height p l * (g b-g a) := by
  have hh := height_pos p hp u.pos u.lower.ne
  obtain ⟨hl,hn⟩ := u.cont hp (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
  let H := f ∘ right p-f ∘ left p
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope H (fun x => g (right p x)-g (left p x))
    hh (hn.sub hl) (by
      intro x hx
      obtain ⟨v,hx'⟩ := u.earlier hp (Ioo_subset_Ioc_self hx)
      have h₁ := Saddle.left_deriv p hp v.pos v.lower
      have h₂ := Saddle.right_deriv p hp v.upper
      rw [hx'] at h₁
      rw [←v.equal,hx'] at h₂
      have h := ((hd _ v.high).comp x h₂).sub ((hd _ v.pos).comp x h₁)
      simpa only [mul_assoc,mul_inv_cancel₀ (heightD_ne p v.pos v.lower.ne),
        mul_inv_cancel₀ (heightD_ne p v.high v.upper.ne'),mul_one] using h)
  refine ⟨_,_,(u.earlier hp (Ioo_subset_Ioc_self ht)).1,?_⟩
  simp only [H,Pi.sub_apply,Function.comp_apply,(u.final hp).1,(u.final hp).2,
    left_zero p hp,right_zero p hp,sub_self,sub_zero,eq_div_iff hh.ne'] at he
  linarith only [he]

theorem Pair.reference (u : Pair p l n) (hp : p.saddleRange) (hq : 0 < p.q)
    (hQ : p.q ≤ 1/3) (hA : p.A = index p) :
    p.A*(I₀ p n-I₀ p l) ≤ I₁ p n-I₁ p l := by
  obtain ⟨a,b,v,hv⟩ := u.accumulated hp (fun x => I₁ p x-p.A*I₀ p x) (J p) (by
    intro x hx
    convert! (I₁_deriv (p := p) hx).sub ((I₀_deriv hp hx).const_mul p.A) using 1
    unfold J heightD
    field_simp)
  have hj := (one_le_div (J_pos p v.pos)).mp (v.ge hp (relative_mono hp hq hQ hA v))
  linarith only [hv,mul_nonneg (height_pos p hp u.pos u.lower.ne).le (sub_nonneg.mpr hj)]

theorem Pair.shrink_bound (v : Pair p l n) (hp : p.saddleRange) (hq : 0 < p.q)
    {M u : ℝ} (hM : 0 < M) (hu : 0 < u) (hu' : u ≤ 1)
    (w : Pair (move p M) (u*l) (u*n)) : p.A*u^2 ≤ M := by
  let a := mass p n-mass p l
  let b := moment p n-moment p l
  let c := moment' p n-moment' p l
  obtain ⟨hc,hbc,_⟩ := moment_bounds v.pos (v.lower.trans v.upper) (by linarith) hq.ne'
  change 0 < c at hc
  have hb : 0 < b := (mul_pos v.pos hc).trans hbc
  have hF := v.values (by linarith)
  rw [potential_mean hp hq v.pos,potential_mean hp hq v.high] at hF
  have hA : p.A*(b+c)=a+b := by unfold a b c; linarith only [hF]
  have hG := w.values (show -1 < (move p M).q by change -1 < p.q; linarith)
  rw [scaled_potential hp hq v.pos hu,scaled_potential hp hq v.high hu] at hG
  have hh := mul_left_cancel₀ (div_pos (S_pos p hu) (sq_pos_of_pos hu)).ne' hG
  have hf : M*(u*b+c) = u*(u*a+b) := by unfold a b c; linarith only [hh]
  apply le_of_mul_le_mul_right _ (add_pos hb hc)
  linarith only [hf,congrArg (u^2*·) hA,mul_nonneg (mul_pos (add_pos hM hu) hb).le (sub_nonneg.mpr hu')]

theorem Pair.moment_pos (v : Pair p l n) (hp : p.saddleRange) :
    0 < I₀ p n-I₀ p l ∧ 0 < I₁ p n-I₁ p l := by
  have h (f : ℝ → ℝ) (k : ℕ) (hf : ∀ x, 0 < x → HasDerivAt f ((S p x)^2/x^k) x) :
      0 < f n-f l := by
    have hm : StrictMonoOn f (Ioi 0) := by
      apply strictMonoOn_of_deriv_pos (convex_Ioi _) (fun _ h => (hf _ h).continuousAt.continuousWithinAt)
      rw [interior_Ioi]
      intro x hx
      rw [(hf _ hx).deriv]
      exact div_pos (sq_pos_of_pos (S_pos p hx)) (pow_pos hx _)
    exact sub_pos.mpr (hm v.pos v.high (v.lower.trans v.upper))
  exact ⟨h _ 3 (fun _ h => I₀_deriv hp h),h _ 2 (fun _ h => I₁_deriv h)⟩

private theorem moment_scale {M u x : ℝ} (hq : p.q ≤ 1/3) (hu : 0 < u) (hx : 0 < x) :
    I₀ (move p M) (u*x) = (S p u/u)^2*I₀ p x ∧
    I₁ (move p M) (u*x) = (S p u/u)^2*u*I₁ p x := by
  change I₀ p (u*x) = _ ∧ I₁ p (u*x) = _
  have hh : 1-2*p.q ≠ 0 := by linarith
  have hs : S p (u*x) = S p u*S p x := Real.mul_rpow hu.le hx.le
  constructor
  · unfold I₀
    rw [hs]; ring
  · unfold I₁
    rw [ite_eq_right hh,ite_eq_right hh,hs]
    field_simp

theorem Pair.moment_bound (v : Pair p l n) (hp : p.saddleRange) (hq : 0 < p.q)
    (hQ : p.q ≤ 1/3) (hi : index p ≤ p.A) :
    p.A*(I₀ p n-I₀ p l) ≤ Real.sqrt (p.A/index p)*(I₁ p n-I₁ p l) := by
  let m := index p
  have hm : 0 < m := div_pos (by unfold Params.k; linarith) hq
  obtain ⟨u,hu,hu',w⟩ := v.shrink hp hq hm hi
  have hr := w.reference (move_range hp hm) hq hQ rfl
  rw [(moment_scale hQ hu v.high).1,(moment_scale hQ hu v.high).2,
    (moment_scale hQ hu v.pos).1,(moment_scale hQ hu v.pos).2] at hr
  have hv : m*(I₀ p n-I₀ p l) ≤ u*(I₁ p n-I₁ p l) := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos (div_pos (S_pos p hu) hu))
    change m*_ ≤ _ at hr
    linarith only [hr]
  let T := Real.sqrt (p.A/m)
  have hT : 0 < T := Real.sqrt_pos.mpr (div_pos hp.1 hm)
  have he : T^2*m = p.A := (eq_div_iff hm.ne').mp (Real.sq_sqrt (div_pos hp.1 hm).le)
  have hTu : T*u ≤ 1 := by
    apply (sq_le_sq₀ (mul_pos hT hu).le zero_le_one).mp
    apply le_of_mul_le_mul_right _ hm
    linarith only [congrArg (·*u^2) he,v.shrink_bound hp hq hm hu hu' w]
  change p.A*_ ≤ T*_
  rw [←he]
  linarith only [mul_le_mul_of_nonneg_left hv (sq_nonneg T),
    mul_le_mul_of_nonneg_right hTu (mul_pos hT (v.moment_pos hp).2).le]

variable {b : Positive.Profile}

theorem Pair.primitive_bound (v : Pair p l n) (hp : p.saddleRange)
    (hk : 0 < p.k) (ht : threshold p ≤ p.p) (hlev : 0 < level p) :
    let a := 1+1/level p
    0 < I₂ p n-I₂ p l+(a-p.A)*(I₁ p n-I₁ p l)-p.A*a*(I₀ p n-I₀ p l) := by
  let a := 1+1/level p
  let f := fun t => I₂ p t+(a-p.A)*I₁ p t-p.A*a*I₀ p t
  obtain ⟨x,y,u,he⟩ := v.accumulated hp f (fun t => S p t+J p t/level p) (by
    intro x hx
    convert! ((I₂_deriv hp hx).add ((I₁_deriv (p := p) hx).const_mul (a-p.A))).sub
      ((I₀_deriv hp hx).const_mul (p.A*a)) using 1
    unfold J heightD a
    field_simp; ring)
  have hi : -D p x y < level p := by
    rcases lt_or_ge (D p x y) 0 with hh|hh
    · exact u.secant_bound hp hk hh ht
    · exact (neg_nonpos.mpr hh).trans_lt hlev
  have hS : 0 < S p y-S p x := sub_pos.mpr (Real.rpow_lt_rpow u.pos.le (u.lower.trans u.upper) hk)
  rw [D,←neg_div,div_lt_iff₀ hS] at hi
  have hu : 0 < S p y+J p y/level p-(S p x+J p x/level p) := by
    field_simp
    linarith only [hi]
  have hr := mul_pos (height_pos p hp v.pos v.lower.ne) hu
  dsimp only [f] at he
  change 0 < I₂ p n-I₂ p l+(a-p.A)*_ - p.A*a*_
  linarith only [he,hr]

theorem sink_work (h : Positive.Represents p b) (hp : p.saddleRange) (s : Flights p) :
    ∃ l n, Pair p l n ∧ work p b n ≤ work p b l := by
  by_contra! hn
  let d := min s.e.h s.i.h
  have he : d = min s.i.h s.e.h := min_comm _ _
  have hw : s.e.Work s.i d := {
    left := min_le_left _ _
    right := min_le_right _ _
    primitive := netWork p b
    cont := he.symm ▸ net_cont hp s
    start := net_zero hp
    positive := by
      intro x hx
      have hx' : x ∈ Ioc 0 (min s.i.h s.e.h) := ⟨hx.1,hx.2.le.trans_eq he⟩
      obtain ⟨hl,hlA,hl'⟩ := s.left x ⟨hx.1,hx'.2.trans (min_le_left _ _)⟩
      obtain ⟨hAn,hn'⟩ := s.right x ⟨hx.1,hx'.2.trans (min_le_right _ _)⟩
      obtain ⟨h₁,h₂⟩ := net_at hp s hx'
      change 0 < work p b (right p x)-work p b (left p x)
      rw [h₁,h₂,sub_pos]
      exact hn _ _ ⟨hl,hlA,hAn,hl'.trans hn'.symm⟩
    rate := fun _ ht => net_deriv h hp s ⟨ht.1,ht.2.le.trans_eq he⟩ }
  exact lt_irrefl d (hw.before_turn s.common (lt_min s.e.h_pos s.i.h_pos))

def excess (b : Positive.Profile) := (b.A-b.ρ)*(b.A+b.S)/b.A

theorem sink_excess (h : Positive.Represents p b) (hd : b.d < 0) (s : Flights p)
    (hQ : p.q ≤ 1/3) :
    excess b < (Pi b-(1+1/level p))*(Real.sqrt (p.A/index p)-1) := by
  have hq := h.q ▸ b.q_pos
  have hA := h.A ▸ b.A_pos
  have hk : 0 < p.k := sub_pos.mpr (h.q ▸ b.q_lt)
  have hm : 0 < index p := div_pos hk hq
  have hp := p.saddleRange_of_positive hA hq (h.q ▸ b.q_lt)
  obtain ⟨hi,hP⟩ := (sink_occupation h hd s).2.2.2 (.inl hQ)
  have ht : threshold p ≤ p.p :=
    le_trans (by unfold threshold Params.k; linarith) ((station_index hp hq).mpr hi.le)
  have hlev : 0 < level p := by rw [level_eq hp hq hk]; positivity
  let a := 1+1/level p
  obtain ⟨l,n,v,hv⟩ := sink_work h hp s
  have hg := v.primitive_bound hp hk ht hlev
  have hr := v.moment_bound hp hq hQ hi.le
  have hcoeff₁ : Pi b*p.A = b.S*b.ρ := by rw [Pi,h.A]; field_simp
  have hcoeff₂ : Pi b-p.A+excess b = b.S-b.ρ := by
    rw [Pi,excess,h.A]; field_simp; ring
  let x := I₁ p n-I₁ p l
  let y := I₀ p n-I₀ p l
  let z := I₂ p n-I₂ p l
  have hh : z+(Pi b-p.A+excess b)*x-Pi b*p.A*y ≤ 0 := by
    rw [hcoeff₁,hcoeff₂]
    unfold work at hv
    have hw := (mul_le_mul_iff_of_pos_left b.u_pos).mp hv
    unfold z x y
    linarith only [hw]
  change 0 < z+(a-p.A)*x-p.A*a*y at hg
  change p.A*y ≤ Real.sqrt (p.A/index p)*x at hr
  change a < Pi b at hP
  change excess b < (Pi b-a)*_
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ x from (v.moment_pos hp).2.le)
  linarith only [hg,hh,mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hP.le)]

end
end FourCycles.One
