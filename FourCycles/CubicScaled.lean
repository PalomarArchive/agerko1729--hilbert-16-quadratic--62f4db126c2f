module

public import FourCycles.CubicGerm
public import FourCycles.CubicFit

@[expose] public section

/-!
# Expansion of the scaled closure coefficients

Only the ordinary three low-order coefficients of the measured
response enter. No differentiation of polynomial fits is needed.
-/

noncomputable section
namespace FourCycles.Cubic.Short

open Set Filter Closure
open scoped Topology

def P (t : ℝ) := (Motion.E t+Motion.M t)/2
def R (t : ℝ) := (Motion.E t-Motion.M t)/(2*t)
def g (t : ℝ) := (P t-1)/sq t
def f (t : ℝ) := (R t-1/2)/sq t

private theorem exponential (a : ℝ) : ∃ h, Bdd h ∧ ∀ᶠ t in clock,
    Real.exp (a*t) = 1+a*t+(a*t)^2/2+(a*t)^3/6+(a*t)^4/24+t^5*h t := by
  let F := fun t : ℝ => Real.exp (a*t)
  have hd (t : ℝ) : HasDerivAt F (a*F t) t :=
    (((hasDerivAt_id' t).const_mul a).exp).congr_deriv (by unfold F; ring)
  have hu (n : ℕ) : iteratedDeriv n F = fun t => a^n*F t := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iteratedDeriv_succ,ih]
      funext t
      rw [((hd t).const_mul (a^n)).deriv]
      ring
  have hv (n : ℕ) : iteratedDeriv n F 0 = a^n := by rw [hu]; simp [F]
  have ha : AnalyticAt ℝ F 0 := by unfold F; fun_prop
  obtain ⟨h,hh,he⟩ := ha.exists_eventuallyEq_sum_add_pow_mul 5
  refine ⟨h,Bdd.of_lim (hh.continuousAt.tendsto.mono_left nhdsWithin_le_nhds),?_⟩
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with t ht
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,smul_eq_mul,hv] at ht
  change F t = _
  rw [ht]
  norm_num
  ring

theorem exp_coefficients : Close g (fun _ => 1/8) ∧ Close f (fun _ => 1/48) := by
  obtain ⟨u,hu,he⟩ := exponential (1/2)
  obtain ⟨v,hv,hm⟩ := exponential (-1/2)
  constructor
  · apply Close.of_gap (Bdd.const _)
    apply ((Bdd.const (1/384)).add
      (((Bdd.of_lim time).mul (hu.add hv)).mul (Bdd.const (1/2)))).agree
    filter_upwards [pos,he,hm] with t ht he hm
    unfold g sq P Motion.E Motion.M
    rw [show t/2=1/2*t by ring,show -t/2=-1/2*t by ring,he,hm]
    field_simp
    ring
  apply Close.of_gap (Bdd.const _)
  apply ((hu.sub hv).mul (Bdd.const (1/2))).agree
  filter_upwards [pos,he,hm] with t ht he hm
  unfold f sq R Motion.E Motion.M
  rw [show t/2=1/2*t by ring,show -t/2=-1/2*t by ring,he,hm]
  field_simp
  ring

theorem p0 : Close P (fun _ => 1) := Close.of_gap (Bdd.const _) exp_coefficients.1.left
theorem r0 : Close R (fun _ => 1/2) := Close.of_gap (Bdd.const _) exp_coefficients.2.left

theorem star_bound {t : ℝ} (ht : 0 < t) : zStar t ≤ t/6 := by
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope zStar (fun u => (1-zStar u^2)/6) ht
    Strip.star_cont.continuousOn (fun x _ => Ordinary.Neutral.zd x)
  rw [Ordinary.Neutral.z0,sub_zero,sub_zero,eq_div_iff ht.ne'] at he
  linarith only [he,mul_nonneg (sq_nonneg (zStar x)) ht.le]

theorem zero_bound {t : ℝ} (ht : 0 < t) : Strip.zZero t ≤ t/4 := by
  have h := star_bound (show 0 < 3*t/2 by positivity)
  rw [zStar_exp,show 3*t/2/3=t/2 by ring] at h
  rw [Strip.zZero_exp]
  unfold Motion.E
  linarith only [h]

def L (ζ : ℝ) := -1/108 - 16*ζ
def U (ζ : ℝ) := -2/27 - 32*ζ

def x (w : ℝ → ℝ) (t : ℝ) := w t/t
def a (w : ℝ → ℝ) (t : ℝ) := (x w t-1/6)/sq t
def l (T : ℝ → ℝ) (t : ℝ) := (T t/sq t-2/3)/sq t
def u (G : ℝ → ℝ) (t : ℝ) := (G t/t^3+4/9)/sq t
def y (w : ℝ → ℝ) (t : ℝ) := 1-w t^2
def h (w : ℝ → ℝ) (t : ℝ) := (H t (w t)-1)/sq t
def j (w : ℝ → ℝ) (t : ℝ) := J t (w t)/t^3
def b (w T : ℝ → ℝ) (t : ℝ) := B t (w t) (T t)/t^3
def slack (w T : ℝ → ℝ) (t : ℝ) := 3*j w t-2*b w T t
def total (w T : ℝ → ℝ) (t : ℝ) := b w T t+j w t

/-- Through order five, a single coefficient determines all
three ordinary responses. -/
structure Turn (z T G : ℝ → ℝ) (ζ : ℝ) : Prop where
  ratio : Close (a z) (fun _ => ζ)
  first : Close (l T) (fun _ => L ζ)
  second : Close (u G) (fun _ => U ζ)

variable {z T G w A Gm : ℝ → ℝ} {ζ : ℝ}

def Matched (z T Gm w A : ℝ → ℝ) := ∀ᶠ t in clock, Fit t (z t) (T t) (Gm t) (w t) (A t)

theorem x0 (hw : Bdd (a w)) : Close (x w) (fun _ => 1/6) :=
  Close.of_gap (Bdd.const _) hw

theorem y0 (hw : Bdd (x w)) : Close (y w) (fun _ => 1) := by
  apply Close.of_gap (Bdd.const _)
  apply (hw.pow 2).neg.agree
  filter_upwards [pos] with t ht
  unfold y x sq
  field_simp
  ring

theorem Matched.xbound (hm : Matched z T Gm w A) (hz : Bdd (a z)) :
    ∀ᶠ t in clock, 1/7 ≤ x w t ∧ x w t ≤ 1/4 := by
  have hu := (x0 hz).lim.eventually (eventually_ge_nhds (by norm_num : (1:ℝ)/7 < 1/6))
  filter_upwards [pos,hm,hu] with t ht hm hu
  refine ⟨hu.trans (div_le_div_of_nonneg_right hm.raised ht.le), (div_le_iff₀ ht).mpr ?_⟩
  rcases hm.range with hl | hr
  · linarith only [hl,star_bound ht,ht]
  linarith only [hr.1,zero_bound ht]

theorem zero_scaled (hw : Bdd (x w)) (hl : ∀ᶠ t in clock, 0 < w t ∧ w t < 1) :
    Close (fun t => zeroT t (w t)/sq t) (fun t => 12*x w t*(1-4*x w t)) := by
  have X := Close.ref hw
  have Y := y0 hw
  have h := ((((Close.const 24).mul X).mul
    ((r0.mul ((Close.const 1).add (Close.square.mul (X.pow 2)))).sub
      (((Close.const 2).mul p0).mul X))).div (Y.pow 2) (by norm_num))
  apply h.eq
  · filter_upwards [pos,hl] with t ht hs
    have h₁ := sub_pos.mpr hs.2
    have h₂ := hs.1
    have h₃ : 0 < 1-w t^2 := by nlinarith only [h₂,hs.2]
    change 12*w t*(Motion.E t/(1+w t)^2-Motion.M t/(1-w t)^2)/sq t = _
    unfold R P sq x y
    field_simp
    ring
  exact .of_forall (by intro t; ring)

theorem Matched.bounded (hm : Matched z T Gm w A) (hz : Bdd (a z)) (hT : Bdd (l T)) :
    Bdd (a w) := by
  have hx := hm.xbound hz
  have h : Bdd (x w) := by
    refine ⟨1/4,?_⟩
    filter_upwards [hx] with t ht
    rw [abs_of_nonneg (by linarith only [ht.1])]
    exact ht.2
  have hzero := zero_scaled h (hm.mono fun _ h => ⟨h.positive,h.upper⟩)
  obtain ⟨c,hc⟩ := hzero.gap
  obtain ⟨d,hd⟩ := hT
  obtain ⟨e,he⟩ := hz
  refine ⟨c+d+e,?_⟩
  filter_upwards [pos,hm,hx,hc,hd,he] with t ht hm hx hc hd he
  have hs : 0 < sq t := sq_pos_of_pos ht
  have h₁ : a z t ≤ a w t := by
    unfold a x
    gcongr
    exact hm.raised
  have h₂ : 0 ≤ c := (abs_nonneg _).trans hc
  have h₃ : 0 ≤ d := (abs_nonneg _).trans hd
  have h₄ : 0 ≤ e := (abs_nonneg _).trans he
  refine abs_le.mpr ⟨by linarith only [h₁,h₂,h₃,(abs_le.mp he).1],?_⟩
  rcases le_or_gt (a w t) 0 with hn|hn
  · linarith only [h₂,h₃,h₄,hn]
  have aw : a w t*sq t = x w t-1/6 := div_mul_cancel₀ _ hs.ne'
  rcases hm.range with hl|hr
  · have hu : x w t ≤ 1/6 := (div_le_iff₀ ht).mpr (by linarith only [hl,star_bound ht])
    linarith only [mul_pos hn hs,aw,hu]
  have hl : T t/sq t ≤ zeroT t (w t)/sq t := div_le_div_of_nonneg_right hr.2 hs.le
  have hm := (div_le_iff₀ hs).mp (abs_le.mp hc).2
  have hv : -d*sq t ≤ T t/sq t-2/3 := (le_div_iff₀ hs).mp (abs_le.mp hd).1
  apply le_trans _ (le_add_of_nonneg_right h₄)
  apply (mul_le_mul_iff_of_pos_right hs).mp
  have hg : 0 ≤ x w t-1/6 := aw ▸ (mul_pos hn hs).le
  linarith only [hm,hv,hl,aw,mul_nonneg hg (show 0 ≤ 48*x w t-5 by linarith only [hx.1])]

theorem h0 (hw : Bdd (a w)) : Close (h w) (fun _ => -1/24) := by
  have X := x0 hw
  have he := (exp_coefficients.1.add (((Close.const 3).mul p0).mul (X.pow 2))).sub
    (r0.mul (((Close.const 3).mul X).add (Close.square.mul (X.pow 3))))
  apply he.eq
  · filter_upwards [pos] with t ht
    unfold h H Strip.H Chart.H g P R x sq
    field_simp
    ring
  exact .of_forall (by intro t; norm_num)

theorem H0 (hw : Bdd (a w)) : Close (fun t => H t (w t)) (fun _ => 1) :=
  Close.of_gap (Bdd.const _) (h0 hw).left

def j0val (v : ℝ) := -1/216-3*v

theorem j0 (hw : Bdd (a w)) : Close (j w) (fun t => j0val (a w t)) := by
  have X := x0 hw
  have he := (((exp_coefficients.2.sub ((Close.const 3).mul (Close.ref hw))).sub
    (((Close.const 3).mul exp_coefficients.1).mul X)).add
    (((Close.const 3).mul r0).mul (X.pow 2))).sub (p0.mul (X.pow 3))
  apply he.eq
  · filter_upwards [pos] with t ht
    unfold j J Strip.K Chart.J f g a P R x sq
    field_simp
    ring
  exact .of_forall (by intro t; unfold j0val; ring)

def b0val (ζ v : ℝ) := (3*j0val v + 12*(v-ζ))/2

theorem b0 (hw : Bdd (a w)) (hl : Close (l T) (fun _ => L ζ)) :
    Close (b w T) (fun t => b0val ζ (a w t)) := by
  have X := x0 hw
  have Y := y0 X.left
  have hn := (hl.mul (Y.pow 3)).sub
    (((Close.const (2/3)).mul (X.pow 2)).mul (((Close.const 1).add Y).add (Y.pow 2)))
  have hh := ((((X.add (Close.const (1/6))).mul (Close.ref hw)).add
    (X.mul (j0 hw))).add ((X.pow 2).mul (h0 hw)))
  have hd := ((Close.const 16).mul X).mul Y
  have he := (hn.sub ((Close.const 24).mul hh)).div hd (by norm_num)
  apply he.eq
  · filter_upwards [pos,X.lim.eventually (eventually_ne_nhds (by norm_num : (1:ℝ)/6 ≠ 0)),
      Y.lim.eventually (eventually_ne_nhds (by norm_num : (1:ℝ) ≠ 0))] with t ht hx hy
    have hu : w t ≠ 0 := by intro hh; exact hx (by simp [x,hh])
    change 1-w t^2 ≠ 0 at hy
    change (T t*(1-w t^2)^3-24*w t*(J t (w t)+w t*H t (w t)))/(16*w t*(1-w t^2))/t^3 = _
    unfold l y j h a x sq
    field_simp
    ring
  exact .of_forall (by intro t; unfold b0val j0val L; ring)

theorem slack0 (hw : Bdd (a w)) (hl : Close (l T) (fun _ => L ζ)) :
    Close (slack w T) (fun t => 12*(ζ-a w t)) := by
  have h := ((Close.const 3).mul (j0 hw)).sub ((Close.const 2).mul (b0 hw hl))
  exact h.eq .rfl (.of_forall (by intro t; unfold b0val; ring))

theorem cap0 (hw : Bdd (a w)) (hl : Close (l T) (fun _ => L ζ)) :
    Close (fun t => cap t (w t) (T t)) (fun _ => 1) := by
  have X := x0 hw
  have Y := y0 X.left
  have h := (((H0 hw).mul X).add
    (Close.square.mul (((b0 hw hl).mul Y).add (j0 hw)))).div (X.mul Y) (by norm_num)
  apply h.eq
  · filter_upwards [pos] with t ht
    change (B t (w t) (T t)*(1-w t^2)+H t (w t)*w t+J t (w t))/(w t*(1-w t^2)) = _
    unfold b j y x sq
    field_simp
    ring
  exact .of_forall (by intro t; ring)

end FourCycles.Cubic.Short
