module

public import FourCycles.CorrectedPositive
public import FourCycles.PositiveChart

@[expose] public section

/-!
# Opposite roots of the corrected quadratic, §7.1

The same profile as in §§8–9 applies when the angular discriminant
is negative. An increasing smooth factor orders the two wings
before the force crossing and bounds all left secants after it.
-/

namespace FourCycles
open Set Excursion
noncomputable section

namespace One

theorem correction_zero (p : Params) :
    Positive.correction p 0 = residue p-p.A*offset p := by
  unfold Positive.correction residue offset
  ring

/-- Existential normalization when the corrected constant term is negative. -/
theorem represented {p : Params} (hA : 0 < p.A) (hq : 0 < p.q) (hk : 0 < p.k)
    (hθ : p.θ < 0) (hc : Positive.correction p 0 < 0) :
    ∃ b : Positive.Profile, Positive.Represents p b := by
  let u := -p.θ
  let B := offset p + p.θ*p.A
  let c := Positive.correction p 0
  have hu : 0 < u := neg_pos.mpr hθ
  have he (x : ℝ) : Positive.correction p x = u*x^2+B*x+c := by
    unfold u B c Positive.correction offset; ring
  let D := Real.sqrt (B^2-4*u*c)
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hdc : 4*u*c < 0 := mul_neg_of_pos_of_neg (by positivity) hc
  have hd : D^2 = B^2-4*u*c := Real.sq_sqrt (by nlinarith only [hdc,sq_nonneg B])
  let ρ := (D-B)/(2*u)
  let S := (D+B)/(2*u)
  have hρ : 0 < ρ := div_pos (by nlinarith only [hdc,hd,hD]) (by positivity)
  have hS : 0 < S := div_pos (by nlinarith only [hdc,hd,hD]) (by positivity)
  apply Positive.represents_of_roots p hq (sub_pos.mp hk) hA hθ.le
    (fun h => (hθ.ne h).elim) hρ hS
  · rw [he]
    unfold ρ; field_simp
    linarith only [hd]
  · rw [he]
    unfold S; field_simp
    linarith only [hd]

end One

namespace Positive
namespace Profile
variable (p : Profile)

def smooth (x : ℝ) := x^p.k * p.R x
def cutoff := 2*(p.k/p.q)+1

theorem smooth_pos {x : ℝ} (hx : 0 < x) : 0 < p.smooth x :=
  mul_pos (Real.rpow_pos_of_pos hx _) (p.R_pos hx)

theorem smooth_H (x : ℝ) : p.H x = p.smooth x * p.Q x := by
  unfold H smooth Ψ; ring

theorem smoothD {x : ℝ} (hx : 0 < x) :
    HasDerivAt p.smooth
      (x^p.k/(x*(1+x)^2)*(p.k*(x+p.S)*(1+x)-x*(p.S-1))) x := by
  have hd := (hasDerivAt_id x).rpow_const (p := p.k) (.inl hx.ne')
  have he := ((hasDerivAt_id x).add_const p.S).div ((hasDerivAt_id x).const_add 1)
    (show 1+x ≠ 0 by positivity)
  convert! hd.mul he using 1
  simp only [id_eq, Pi.div_apply, Real.rpow_sub hx, Real.rpow_one]
  field_simp
  ring

theorem smoothD_pos (hs : p.S ≤ p.cutoff^2) {x : ℝ} (hx : 0 < x) (hne : x ≠ p.cutoff) :
    0 < deriv p.smooth x := by
  have hk := p.k_pos
  have hq := p.q_pos
  have hS := p.S_pos
  rw [(p.smoothD hx).deriv]
  apply mul_pos (by positivity)
  rcases le_or_gt (p.q*x) p.k with h | h
  · rw [show p.k*(x+p.S)*(1+x)-x*(p.S-1) = p.k*x*(1+x)+x+p.S*(p.k-p.q*x) by
      unfold k; ring]
    have := sub_nonneg.mpr h
    positivity
  rw [show p.k*(x+p.S)*(1+x)-x*(p.S-1) =
    p.k*(x-p.cutoff)^2+(p.q*x-p.k)*(p.cutoff^2-p.S) by unfold cutoff; field_simp; unfold k; ring]
  exact add_pos_of_pos_of_nonneg (mul_pos hk (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)))
    (mul_nonneg (sub_pos.mpr h).le (sub_nonneg.mpr hs))

theorem smooth_inc (hs : p.S ≤ p.cutoff^2) : StrictMonoOn p.smooth (Ioi 0) := by
  have h {l n : ℝ} (hl : 0 < l) (hln : l < n) (he : p.cutoff ∉ Ioo l n) :
      p.smooth l < p.smooth n := by
    apply rises hln (fun x hx => (p.smoothD (hl.trans_le hx.1)).continuousAt.continuousWithinAt)
    exact fun x hx => p.smoothD_pos hs (hl.trans hx.1) (by rintro rfl; exact he hx)
  intro l hl n _ hln
  by_cases he : p.cutoff ∈ Ioo l n
  · exact (h hl he.1 (by simp)).trans (h (hl.trans he.1) he.2 (by simp))
  exact h hl hln he

theorem smooth_separated (hs : StrictMonoOn p.smooth (Ioi 0))
    {x y : ℝ} (hx : 0 < x) (hl : x < p.A) (hr : p.A < y) (hd : p.d ≤ 0) :
    p.H x < p.H y := by
  have hy := p.A_pos.trans hr
  have ql : p.Q x ≤ 1 := by
    apply (div_le_iff_of_neg (sub_neg.mpr hl)).mpr
    unfold d at hd
    linarith
  have qr : 1 ≤ p.Q y := by
    apply (le_div_iff₀ (sub_pos.mpr hr)).mpr
    unfold d at hd
    linarith
  rw [p.smooth_H, p.smooth_H]
  linarith only [mul_le_mul_of_nonneg_left ql (p.smooth_pos hx).le, hs hx hy (hl.trans hr),
    mul_le_mul_of_nonneg_left qr (p.smooth_pos hy).le]

theorem smooth_left (hs : StrictMonoOn p.smooth (Ioi 0)) (hd : 0 < p.d)
    {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y < p.A) : p.H x < p.H y := by
  have hx' := hxy.trans hy
  rw [p.smooth_H,p.smooth_H]
  exact (mul_lt_mul_of_pos_right (hs hx (hx.trans hxy) hxy)
    (zero_lt_one.trans (p.Q_left_gt hx' hd))).trans
    (mul_lt_mul_of_pos_left (p.Q_left_inc hxy hy hd) (p.smooth_pos (hx.trans hxy)))

theorem smooth_right (hs : StrictMonoOn p.smooth (Ioi 0)) (hd : 0 < p.d)
    {x y : ℝ} (hx : p.ρ < x) (hxy : x < y) : p.H x < p.H y := by
  have hx' := p.ρ_pos.trans hx
  have hAx : p.A < x := (sub_pos.mp hd).trans hx
  have hQ : 0 < p.Q x := div_pos (sub_pos.mpr hx) (sub_pos.mpr hAx)
  have hu : p.Q x < p.Q y := by
    rw [p.Q_right hAx,p.Q_right (hAx.trans hxy)]
    linarith only [div_lt_div_of_pos_left hd (sub_pos.mpr hAx) (sub_lt_sub_right hxy p.A)]
  rw [p.smooth_H,p.smooth_H]
  exact (mul_lt_mul_of_pos_right (hs hx' (hx'.trans hxy) hxy) hQ).trans
    (mul_lt_mul_of_pos_left hu (p.smooth_pos (hx'.trans hxy)))

end Profile

namespace Wings
variable {p : Profile} {W V : ℝ → ℝ} {v : Flight W} {w : Flight V} (a : Wings p v w)

include a
theorem smooth_shift (hm : v.Match w) (hs : StrictMonoOn p.smooth (Ioi 0)) : 0 < p.d := by
  by_contra! hd
  obtain ⟨c,hc,he⟩ := hm.equal_force
  have hl := a.left c ⟨hc.1, hc.2.le.trans (min_le_left _ _)⟩
  have hr := a.right c ⟨hc.1, hc.2.le.trans (min_le_right _ _)⟩
  exact (p.smooth_separated hs hl.1 hl.2 hr hd).ne (a.equal_H ⟨hc.1,hc.2.le⟩ he)

theorem smooth_switch (hs : StrictMonoOn p.smooth (Ioi 0)) (hd : 0 < p.d)
    {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y ≤ min v.h w.h)
    (he : W x ≤ V x) : W y < V y := by
  have hl : x ∈ Ioc 0 (min v.h w.h) := ⟨hx,hxy.le.trans hy⟩
  have hr : y ∈ Ioc 0 (min v.h w.h) := ⟨hx.trans hxy,hy⟩
  have hv := hy.trans (min_le_left _ _)
  have hw := hy.trans (min_le_right _ _)
  have hn := p.smooth_right hs hd (a.beyond_root hl hd he) (a.r_inc hx hxy hw)
  have hi := p.smooth_left hs hd (a.left y ⟨hr.1,hv⟩).1 (a.l_dec hx hxy hv)
    (a.left x ⟨hx,hxy.le.trans hv⟩).2
  linarith only [a.difference hl, a.difference hr,he,mul_lt_mul_of_pos_left hn p.u_pos,
    mul_lt_mul_of_pos_left hi p.u_pos]

theorem smooth_duration (hm : v.Match w) (hs : StrictMonoOn p.smooth (Ioi 0)) :
    w.duration < v.duration := by
  have hd := a.smooth_shift hm hs
  obtain ⟨c, hc, he⟩ := hm.equal_force
  let sw : v.Switch w := ⟨c, hc.1, hc.2.trans_le (min_le_left _ _),
    hc.2.trans_le (min_le_right _ _), fun x hx => lt_of_not_ge (fun ho =>
      he.not_lt (a.smooth_switch hs hd hx.1 hx.2 hc.2.le ho)),
    fun x hx => a.smooth_switch hs hd hc.1 hx.1 hx.2 he.le⟩
  obtain ⟨X⟩ := v.has_motion
  obtain ⟨Y⟩ := w.has_motion
  apply sw.secant hm X Y
  intro x y h₁ h₂ h₃
  have hx := hc.1.trans h₁
  have hl : x ∈ Ioc 0 v.h := ⟨hx, h₂.le.trans h₃⟩
  have hr : y ∈ Ioc 0 v.h := ⟨hx.trans h₂, h₃⟩
  have h := p.smooth_left hs hd (a.left y hr).1 (a.l_dec hx h₂ h₃) (a.left x hl).2
  rw [a.Lforce y hr, a.Lforce x hl, Profile.W, Profile.W, a.left_F hl, a.left_F hr]
  linarith only [mul_lt_mul_of_pos_left h p.u_pos,
    mul_lt_mul_of_pos_right (gamma_bounds p.q_pos).2 (sub_pos.mpr h₂)]

end Wings

/-- Lemma 7.4 in the physical nest. -/
theorem Side.unique_of_smooth {p : Params} {b : Profile} {N : Set Orbit} (s : Side p N)
    (h : Represents p b) (hs : StrictMonoOn b.smooth (Ioi 0)) : N.Subsingleton := by
  apply s.unique
  intro z
  rw [← Real.exp_zero, Real.exp_lt_exp, sub_neg]
  exact (z.wings h).smooth_duration z.common hs

theorem Side.empty_of_smooth {p : Params} {b : Profile} {N : Set Orbit} (s : Side p N)
    (h : Represents p b) (hs : StrictMonoOn b.smooth (Ioi 0)) (hd : b.d ≤ 0) : N = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro Γ hΓ
  obtain ⟨z⟩ := s.flight Γ hΓ
  exact hd.not_gt ((z.wings h).smooth_shift z.common hs)

theorem Represents.shift_eq {p : Params} {b : Profile} (h : Represents p b) :
    (1+p.A)*p.α = -b.u*b.d*(p.A+b.S) := by
  have he := h.correction_eq p.A
  unfold correction at he
  unfold Profile.d
  rw [h.A]
  linarith only [he]

theorem Represents.u_eq {p : Params} {b : Profile} (h : Represents p b) : b.u = -p.θ := by
  have h₀ := h.correction_eq 0
  have h₁ := h.correction_eq 1
  have h₂ := h.correction_eq (-1)
  unfold correction at *
  linarith only [h₀,h₁,h₂]

/-- Remaining configurations under the negative angular discriminant,
after Lemmas 7.3 and 7.4 and the large positive shift criterion. -/
theorem remaining {p : Params} (hp : p.saddleRange) (hc : 1+4*p.k*p.C < 0)
    {m : Plane} (hr : Saddle.RegularNest p m) (hn : ¬ (p.field.nest m).Subsingleton) :
    ∃ b : Profile, Represents p b ∧ b.cutoff^2 < b.S ∧ (0 < b.d → ¬ b.criterion) := by
  have ho : ¬ (p.q < 0 ∨ 1 < p.q) := by
    intro h
    have he : p.oneDirection := ⟨hp.1,h,by intro he; apply hp.2.2.2; linarith,hc⟩
    exact hn (One.nest_oneDirection he hr)
  have hq : 0 < p.q := lt_of_le_of_ne (le_of_not_gt (fun h => ho (.inl h))) hp.2.2.1.symm
  have hk : 0 < p.k := lt_of_le_of_ne (sub_nonneg.mpr (le_of_not_gt (fun h => ho (.inr h))))
    hp.2.1.symm
  have hb : Positive.correction p 0 < 0 := by
    rw [One.correction_zero,sub_neg]
    exact lt_of_not_ge (fun h => hn (One.nest_corrected hp hq hk hc h hr))
  obtain ⟨hs,hs'⟩ := One.scale_bounds hp hk hc
  obtain ⟨b,h⟩ := One.represented hp.1 hq hk (by linarith) hb
  have side := Side.of_regular hr
  exact ⟨b,h, lt_of_not_ge (fun hh => hn (side.unique_of_smooth h (b.smooth_inc hh))),
    fun hd hc' => hn (side.unique_of_criterion h hd hc')⟩

end Positive
end
end FourCycles
