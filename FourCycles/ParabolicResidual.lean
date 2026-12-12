module

public import FourCycles.ParabolicAverages

@[expose] public section

/-!
# Bounds on the height at the reversed turn

Factoring the scalar operator with characteristic roots
minus a quarter and minus three quarters controls both
the affine turn time and the late quadratic height.
-/

namespace FourCycles.Quarter.Parabolic.Dirichlet

open Set Filter
open scoped Topology ContDiff

noncomputable section

variable {u : Data} {s t : ℝ}

theorem ode_bound {f g : ℝ → ℝ} {V : ℝ} (ht : 0 ≤ t)
    (hf : ∀ s ∈ Icc 0 t, HasDerivAt f (g s) s)
    (hg : ∀ s ∈ Icc 0 t, DifferentiableAt ℝ g s)
    (hd : ∀ s ∈ Ioo 0 t, deriv g s+g s+3*f s/16 ≤ 0)
    (ha : g 0+3*f 0/4 ≤ V/2) :
    Real.exp (3*t/4)*f t ≤ f 0+V*(Real.exp (t/2)-1) := by
  let a := fun s => Real.exp (s/4)*(g s+3*f s/4)
  let b := fun s => Real.exp (3*s/4)*f s-V*Real.exp (s/2)
  have ad (x : ℝ) (hx : x ∈ Icc 0 t) : HasDerivAt a
      (Real.exp (x/4)*(deriv g x+g x+3*f x/16)) x := by
    convert! (((hasDerivAt_id' x).div_const 4).exp).mul
      ((hg _ hx).hasDerivAt.add (((hf _ hx).const_mul 3).div_const 4)) using 1
    simp only [Pi.add_apply]
    ring
  have hb (x : ℝ) (hx : x ∈ Icc 0 t) : a x ≤ V/2 := by
    have hi := gain_le (a := -a) hx.1
      (fun _ hy => (ad _ ⟨hy.1,hy.2.trans hx.2⟩).neg.continuousAt.continuousWithinAt)
      (fun y hy => by
        have hv : y ∈ Ioo 0 t := ⟨hy.1,hy.2.trans_le hx.2⟩
        exact ⟨_,(ad y (Ioo_subset_Icc_self hv)).neg,neg_nonneg.mpr
          (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (hd _ hv))⟩)
    simp only [Pi.neg_apply,neg_le_neg_iff,a,zero_div,Real.exp_zero,one_mul] at hi
    exact hi.trans ha
  have bd (x : ℝ) (hx : x ∈ Icc 0 t) : HasDerivAt b
      (Real.exp (x/2)*(a x-V/2)) x := by
    have ho := hasDerivAt_id' x
    convert! (((((ho.const_mul 3).div_const 4).exp).mul (hf _ hx)).sub
      ((ho.div_const 2).exp.const_mul V)) using 1
    rw [show Real.exp (3*x/4)=Real.exp (x/2)*Real.exp (x/4) by rw [← Real.exp_add]; congr 1; ring]
    unfold a
    ring
  have hi := gain_le (a := -b) ht (fun _ hx => (bd _ hx).neg.continuousAt.continuousWithinAt)
    (fun x hx => ⟨_,(bd x (Ioo_subset_Icc_self hx)).neg,neg_nonneg.mpr
      (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hb _ (Ioo_subset_Icc_self hx))))⟩)
  simp only [Pi.neg_apply,neg_le_neg_iff,b,mul_zero,zero_div,Real.exp_zero,mul_one,one_mul] at hi
  nlinarith only [hi]

theorem affine_turn (a : Ref) (ht : 0<t) (ha : a.k ≤ 1/4) :
    Real.exp ((t-(reverse a ht).h)/2) ≤ 3 := by
  let u := straight a t
  have h := straight_domain a ht
  have he := (cuts h.1).before
  let D := -center u
  let f := fun s => v (visit (s,u))
  let g := fun s => acc (visit (s,u))
  have hs : D ≤ u.1 := by
    have hh := (cuts h.1).after
    change 0 < center u + u.1 at hh
    linarith only [hh]
  have hv (s : ℝ) (hz : s ∈ Icc 0 D) := (valid h ⟨hz.1,hz.2.trans hs⟩).2.2
  have hd (s : ℝ) (hz : s ∈ Icc 0 D) : HasDerivAt f (g s) s :=
    Valid.shift (a := (s,u)) (hv s hz).vd
  have hb (s : ℝ) (hz : s ∈ Icc 0 D) : HasDerivAt g (-g s-a.l*f s) s := by
    have hi := Valid.shift (a := (s,u)) (hv s hz).Ad
    change HasDerivAt g (-g s-(a.l+0*x (visit (s,u)))*f s) s at hi
    simpa only [zero_mul,add_zero] using hi
  have h₀ : f 0=p u := by simp [f,start_vel]
  have h₁ : g 0= -p u-F u := by rw [show g 0=acc (out u) by simp [g]]; rfl
  have h₂ : f D=0 := by simp [f,D]
  have hh := ode_bound (V := -p u/2) (neg_pos.mpr he).le hd
    (fun s hz => (hb s hz).differentiableAt)
    (fun s hz => by
      rw [(hb s (Ioo_subset_Icc_self hz)).deriv]
      have hi : 3/16 ≤ a.l := by unfold Jacobi.Reference.l; nlinarith only [a.nonneg,ha]
      have hi := mul_le_mul_of_nonneg_right hi (show 0≤f s from (forward_speed h.1 ⟨hz.1.le,hz.2⟩).le)
      linarith only [hi])
    (by rw [h₀,h₁]; linarith only [force_pos h])
  change Real.exp ((3*D)/4)*f D ≤ _ at hh
  rw [h₀,h₂,mul_zero] at hh
  change Real.exp ((t-(center u+t))/2) ≤ 3
  rw [show t-(center u+t)=D by unfold D; ring]
  apply le_of_mul_le_mul_left _ (positive_p h.1)
  nlinarith only [hh]

namespace Good
variable (h : Good u)
include h

theorem remain (hs : s ∈ Icc 0 u.1) :
    y (s,u) ≤ 2*N u*(Real.exp ((u.1-s)/2)-1) := by
  let a := fun s => 2*N u*Real.exp ((u.1-s)/2)
  have hd (s : ℝ) : HasDerivAt a (-N u*Real.exp ((u.1-s)/2)) s := by
    convert! ((((hasDerivAt_id' s).const_sub u.1).div_const 2).exp.const_mul (2*N u)) using 1
    ring
  have hh := compare_le (a := a) (c := eval y u) hs.2 (fun x _ => (hd x).differentiableAt)
    (fun _ hx => (h.height_law.x _ ⟨hs.1.trans hx.1,hx.2⟩).differentiableAt)
    (fun x hx => by
      have hv : x ∈ Ioo 0 u.1 := ⟨hs.1.trans_lt hx.1,hx.2⟩
      have hw := Ioo_subset_Icc_self hv
      rw [(hd _).deriv,(h.height_law.x _ hw).deriv,eval,(h.yes hw).decomp]
      have hm : m (x,u) ≤ Real.exp ((u.1-x)/2) := by
        rw [sub_div,Real.exp_sub,le_div_iff₀ (Real.exp_pos _)]
        apply le_of_mul_le_mul_left _ h.Tpos
        have hi := (h.chords hw).2.trans (mul_le_mul_of_nonneg_right hv.2.le (Real.exp_pos _).le)
        change _ ≤ u.1*E u
        nlinarith only [hi]
      nlinarith only [mul_le_mul_of_nonneg_left hm h.Npos.le,mul_pos h.Ppos (h.pair hv).1])
  simp only [a,eval,sub_self,zero_div,Real.exp_zero,mul_one,h.y_zero.2] at hh
  nlinarith only [hh]

theorem reversed_height (a : Ref) (ha : a.k≤1/4) : y ((reverse a h.Tpos).h,u) ≤ 4*N u := by
  have hb := h.remain (Ioo_subset_Icc_self (reverse a h.Tpos).inside)
  nlinarith only [hb,mul_le_mul_of_nonneg_left (affine_turn a h.Tpos ha) h.Npos.le]

theorem dip (hs : s ∈ Icc 0 u.1) (hq : deficit u≤1/16) :
    y (s,u)*Real.exp (s/4) ≤ 2*P u := by
  have hv := Icc_subset_Icc (le_refl (0:ℝ)) hs.2
  have hh := ode_bound (V := 2*P u) hs.1 (fun x hx => h.height_law.x _ (hv hx))
    (fun x hx => (h.height_law.v _ (hv hx)).differentiableAt)
    (fun x hx => by
      have hi := hv (Ioo_subset_Icc_self hx)
      rw [(h.height_law.v _ hi).deriv]
      have hc := mul_nonneg (sub_nonneg.mpr hq) (h.nonny hi)
      simp only [eval,deficit,y] at hc ⊢
      nlinarith only [hc,h.Wpos,sq_nonneg (point (x,u)-input u)])
    (by simp only [eval,h.y_zero.1,h.p0]; linarith)
  simp only [eval,h.y_zero.1] at hh
  rw [show 3*s/4=s/2+s/4 by ring,Real.exp_add] at hh
  apply le_of_mul_le_mul_left _ (Real.exp_pos (s/2))
  nlinarith only [hh,h.Ppos]

end Good

def Reject (a : Ref) (t : ℝ) :=
  ratio a t ≤ low t ∨ Quarter.Y (Real.exp (t/2)) (ratio a t) ≤ t

theorem Reject.above {a : Ref} (hr : Reject a u.1) (h : u ∈ family.domain) (ha : u.2.1<1/4)
    (hl : large u) : ratio a u.1 < r u := by
  rcases hr with hr|hr
  · exact hr.trans_lt (large_data h hl).2.1
  by_contra! hv
  exact (large_data h hl).2.2.not_ge ((Y_le h hl hv).trans (hr.trans (length_le h ha)))

theorem Good.prescribed {a : Ref} {Q : ℝ} (h : Good u) (hl : large u)
    (hr : Reject a u.1) (hq : a.k^2≤Q) (hh : Q<1)
    (hc : 3*a.k^2≤Q ∨ a.k≤1/4 ∧
      ∀ v, Good v → v.1=u.1 → large v → deficit v=Q → 4*N v+4*a.k^2≤2*Q) :
    deficit u < Q := by
  by_contra! hn
  obtain ⟨v,hv,ht,hs,ha,hb⟩ := h.reduce hl hn
  rw [←ht] at hr
  have hz := hr.above hv hs ha
  rcases hb with ⟨he,hf⟩|⟨hg,hf⟩
  · have hp : v.2.1 ≤ a.l := by
      simp only [deficit,input,slope,he,zero_mul,add_zero] at hf
      unfold Jacobi.Reference.l
      linarith only [hf,hq]
    exact hz.not_ge ((affine_order a hv he).1 hp)
  have hi := Real.sq_sqrt (hg.deficit_pos.le)
  have hu : Real.sqrt (deficit v)<1 := by nlinarith only [hi,hf,hh]
  refine hz.not_ge (hg.against a (Real.sqrt_nonneg _) hi.ge hu ?_).le
  rw [hf]
  rcases hc with hc|⟨hc,hd⟩
  · exact Or.inl hc
  exact Or.inr ((add_le_add_left (hg.reversed_height a hc) _).trans (hd v hg ht ha hf))

end
end FourCycles.Quarter.Parabolic.Dirichlet
