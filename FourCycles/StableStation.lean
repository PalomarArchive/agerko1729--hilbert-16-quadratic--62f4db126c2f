module

public import FourCycles.StableProjection

@[expose] public section

/-! # Simplicity of the unique upper equilibrium throughout the deformation -/

namespace FourCycles.One.Stable
open Set Filter Saddle
open scoped Topology
noncomputable section
variable {p : Params} {b : Positive.Profile} {g : Drive} {x t : ℝ}

private theorem root_rate (hp : p.saddleRange) (hq : 0 < p.q)
    (hx : x ∈ Ioo 0 p.A) (he : p.R x = 0) (hs : 0 < Saddle.slope p x) :
    Confinement.slope p x < 0 := by
  have hv := S_deriv p hx.1
  have hd := Confinement.slope_deriv p hx.1.ne'
  have hu := hasDerivAt_id' x
  have hz : (x-p.A)*(1+x) < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr hx.2) (by linarith [hx.1])
  have hi := (hv.neg.mul hd).div ((hu.sub_const p.A).mul (hu.const_add 1)) hz.ne
  have hh := (W_deriv_all p hp (by linarith) hx.1 hx.2.ne).unique hi
  simp only [Pi.mul_apply,Pi.neg_apply,he,mul_zero,zero_add,zero_mul,sub_zero] at hh
  have hr := (mul_neg_of_pos_of_neg hs (heightD_left p hx.1 hx.2))
  rw [hh] at hr
  have h₁ := (div_neg_iff.mp hr).resolve_left (fun h => (sq_nonneg _).not_gt h.2) |>.1
  exact neg_of_mul_pos_right (pos_of_mul_neg_left h₁ hz.le) (neg_nonpos.mpr (S_pos p hx.1).le)

private theorem joined_rate (hp : p.saddleRange) (hq : 0 < p.q) (ha : p.α = 0)
    (he : p.R p.A = 0) (hs : 0 < Power.Ω p p.A) : Confinement.slope p p.A < 0 := by
  have hA := hp.1
  let u := fun x => -S p x*p.R x
  let v := fun x => Power.Ω p x*((x-p.A)*(1+x))
  have heq : u =ᶠ[𝓝 p.A] v := by
    filter_upwards [eventually_gt_nhds hA] with x hx
    rcases eq_or_ne x p.A with rfl|h
    · simp [u,v,he]
    have hw := Saddle.Measure.base_eq hp (by linarith) ha hx h
    exact (div_eq_iff (mul_ne_zero (sub_ne_zero.mpr h) (by positivity))).mp hw
  have hu := ((S_deriv p hA).neg.mul (Confinement.slope_deriv p hA.ne'))
  have hΩ : DifferentiableAt ℝ (Power.Ω p) p.A :=
    ((((F_deriv_regular p hp.2.1 hq.ne' (by positivity) hA).const_mul (-p.γ)).sub
      ((S_deriv p hA).const_mul p.θ)).add ((J_deriv p hA).const_mul p.β)).differentiableAt
  have hd := hasDerivAt_id' p.A
  have hv := hΩ.hasDerivAt.mul ((hd.sub_const p.A).mul (hd.const_add 1))
  have hh := hu.unique (hv.congr_of_eventuallyEq heq)
  simp only [Pi.mul_apply,Pi.neg_apply,he,sub_self,mul_zero,zero_mul,one_mul,zero_add,add_zero] at hh
  have hz : 0 < -S p p.A*Confinement.slope p p.A := by rw [hh];positivity
  exact neg_of_mul_pos_right hz (neg_nonpos.mpr (S_pos p hA).le)

namespace Path
variable (w : Path p g)
include w

theorem conditions (hp : Conditions p) (ht : t ∈ Ico 0 1) : Conditions (g.shift p t) := by
  have hb := w.beta ht.1
  refine ⟨hp.A,w.q,w.k,w.alpha ht.2,w.amplitude.trans_le hb,fun hz => ?_⟩
  obtain ⟨hl,hu⟩ := hp.large hz
  have ht' : p.θ ≤ (g.shift p t).θ := by
    rw [Drive.shifted_θ]
    exact le_add_of_nonneg_right (mul_nonneg ht.1 w.quad_ge)
  refine ⟨lt_of_le_of_lt ?_ hl,hu⟩
  have h₁ := mul_le_mul_of_nonpos_right hb
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (frac_lt hp.A).le) (sub_nonpos.mpr hu.le))
  rw [show frac p.A = p.p from rfl] at h₁
  unfold Q
  rw [Drive.shifted_p,Drive.shifted_k]
  linarith only [h₁,mul_le_mul_of_nonneg_left ht' w.k.le]

theorem internal_rate (h : Positive.Represents p b) (s : Flights p)
    (hp : Conditions p) (ht : t ∈ Ico 0 1) (hx : x ∈ Ioo 0 p.A)
    (he : (g.shift p t).R x = 0) : Confinement.slope (g.shift p t) x < 0 := by
  let v := g.shift p t
  have hz : W v x = 0 := by unfold W v;rw [he,mul_zero,zero_div]
  obtain ⟨y,hy,hg⟩ := w.earlier h s ht.1 hx hz.le
  have hm : p.γ < Saddle.slope v x := by
    by_contra! hn
    let f := fun z => W v z-p.γ*height v z
    have hd (z : ℝ) (hj : z ∈ Icc y x) : HasDerivAt f
        ((Saddle.slope v z-p.γ)*heightD v z) z := by
      have hpos := hy.1.trans_le hj.1
      have hne := (hj.2.trans_lt hx.2).ne
      convert! (W_deriv_all v (w.range t) (by change p.q ≠ -1;linarith [w.q]) hpos hne).sub
        ((height_derivative v (w.range t) hpos).const_mul p.γ) using 1
      ring
    have hf : f y < f x := Excursion.rises hy.2
      (fun _ hj => (hd _ hj).continuousAt.continuousWithinAt) (by
        intro z hj
        have hu : Saddle.slope v z < p.γ := lt_of_not_ge (fun he =>
          hn.not_gt (upward (w.conditions hp ht) (hy.1.trans hj.1) hj.2 hx.2 le_rfl he))
        rw [(hd _ (Ioo_subset_Icc_self hj)).deriv]
        exact mul_pos_of_neg_of_neg (sub_neg.mpr hu) (heightD_left v (hy.1.trans hj.1) (hj.2.trans hx.2)))
    unfold f at hf
    rw [hz] at hf
    change W (g.shift p t) y-p.γ*height p y < 0-p.γ*height p x at hf
    linarith only [hf,hg]
  exact root_rate (w.range t) w.q hx he (w.gamma.1.trans hm)

theorem root_bounds (h : Positive.Represents p b) (s : Flights p) (hp : Conditions p)
    (ht : t ∈ Icc 0 1) (hx : 0 < x) (he : (g.shift p t).R x = 0) :
    x ≤ p.A ∧ Confinement.slope (g.shift p t) x < 0 := by
  have hzero : W (g.shift p t) x = 0 := by unfold W;rw [he,mul_zero,zero_div]
  have hx' : x ≤ p.A := le_of_not_gt fun hn => (w.right_positive ht s hn).ne' hzero
  refine ⟨hx',?_⟩
  rcases ht.2.eq_or_lt with rfl|hr
  · rcases hx'.eq_or_lt with rfl|hl
    · exact joined_rate (w.range 1) w.q w.joined he (w.section_shift s zero_le_one)
    exact ((w.joined_positive h s ⟨hx,hl⟩).ne' hzero).elim
  rcases hx'.eq_or_lt with rfl|hl
  · have ha := w.alpha hr
    rw [Params.α,Drive.shifted_A,he,neg_zero,zero_div] at ha
    exact ha.false.elim
  exact w.internal_rate h s hp ⟨ht.1,hr⟩ ⟨hx,hl⟩ he

theorem roots_equal (h : Positive.Represents p b) (s : Flights p) (hp : Conditions p)
    (ht : t ∈ Icc 0 1) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h₁ : (g.shift p t).R x = 0) (h₂ : (g.shift p t).R y = 0) : x = y := by
  let v := g.shift p t
  have key (u z : ℝ) (hu : 0 < u) (he : v.R u = 0) (hf : v.R z = 0) : ¬ u < z := by
    intro hlt
    have hd (y : ℝ) (hy : y ∈ Icc u z) := (Confinement.slope_deriv v (hu.trans_le hy.1).ne').neg
    have hh := Excursion.upcross (f := -v.R) hlt (fun y hy => (hd y hy).differentiableAt)
      (fun y hy he' => by
        rw [(hd y hy).deriv]
        exact neg_pos.mpr (w.root_bounds h s hp ht (hu.trans_le hy.1) (neg_eq_zero.mp he')).2)
      (by simp [he])
    simp [hf] at hh
  exact le_antisymm (le_of_not_gt (key y x hy h₂ h₁)) (le_of_not_gt (key x y hx h₁ h₂))

theorem mark_bounds (h : Positive.Represents p b) (s : Flights p) (hp : Conditions p)
    (ht : t ∈ Icc 0 1) {z : Plane} (hx : 0 ≤ z.2) (he : (g.shift p t).field.eval z = 0) :
    z.2 ∈ Ioc 0 p.A ∧ 0 < (g.shift p t).field.det z ∧ (g.shift p t).field.trace z ≤ 0 := by
  let v := g.shift p t
  have hg : 0 < v.A/(1+2*v.q) := div_pos w.H.1 (by change 0 < 1+2*p.q;linarith [w.q])
  have hz : 0 < z.2 := lt_of_le_of_ne hx (by
    intro hh
    have hu := congrArg Prod.snd he
    rw [Params.field_eval] at hu
    change z.1*z.2+v.A/(1+2*v.q) = 0 at hu
    rw [←hh,mul_zero,zero_add] at hu
    exact hg.ne' hu)
  have hform := Params.nullcline_of_mark hz he
  have hR : v.R z.2 = 0 := by rw [hform,Params.field_nullcline _ hz.ne'] at he;exact congrArg Prod.fst he
  obtain ⟨hr,hv⟩ := w.root_bounds h s hp ht hz hR
  refine ⟨⟨hz,hr⟩,?_,?_⟩
  · rw [hform,Confinement.det_eq _ hz.ne'];exact mul_pos_of_neg_of_neg (neg_neg_of_pos hz) hv
  rw [Params.mark_trace (w.range t) hz he]
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr)
    (by linarith)) hz.le

theorem marks_equal (h : Positive.Represents p b) (s : Flights p) (hp : Conditions p)
    (ht : t ∈ Icc 0 1) {u v : Plane} (hu : 0 ≤ u.2) (hv : 0 ≤ v.2)
    (h₁ : (g.shift p t).field.eval u = 0) (h₂ : (g.shift p t).field.eval v = 0) : u = v := by
  have h₃ := (w.mark_bounds h s hp ht hu h₁).1.1
  have h₄ := (w.mark_bounds h s hp ht hv h₂).1.1
  have hU := Params.nullcline_of_mark h₃ h₁
  have hV := Params.nullcline_of_mark h₄ h₂
  rw [hU,Params.field_nullcline _ h₃.ne'] at h₁
  rw [hV,Params.field_nullcline _ h₄.ne'] at h₂
  rw [hU,hV,w.roots_equal h s hp ht h₃ h₄ (congrArg Prod.fst h₁) (congrArg Prod.fst h₂)]

end Path
end
end FourCycles.One.Stable
