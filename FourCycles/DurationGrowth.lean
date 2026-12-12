module

public import FourCycles.ExteriorComparison

@[expose] public section

/-!
# Slope comparison by finite differences

The exterior duration need not be differentiated. An affine lower
bound on the gain of initial speed controls the horizontal shift of
a periodic continuation and gives a differentiable upper barrier
for its intermediate weight.
-/

namespace FourCycles.Variation

open Set Filter MeasureTheory Restoration
open scoped Topology

noncomputable section

private lemma grows {f : ℝ → ℝ} {x d : ℝ} (df : HasDerivAt f d x) (hd : 0 < d) :
    ∀ᶠ y in 𝓝[>] x, f x < f y := by
  have ht := eventually_nhdsWithin_sign_eq_of_deriv_pos (f := fun y => f y-f x)
    ((df.sub_const (f x)).deriv.symm ▸ hd) (by simp)
  filter_upwards [ht.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y hy hy'
  rw [sign_pos (sub_pos.mpr (show x < y from hy')),sign_eq_one_iff] at hy
  exact sub_pos.mp hy

private lemma small {f g : ℝ → ℝ} {x K : ℝ} (df : HasDerivAt f 0 x)
    (h : ∀ᶠ y in 𝓝 x, |g y-g x| ≤ K*|f y-f x|) : HasDerivAt g 0 x := by
  rw [hasDerivAt_iff_isLittleO] at df ⊢
  simp only [smul_zero,sub_zero] at df ⊢
  apply Asymptotics.IsBigO.trans_isLittleO _ df
  apply Asymptotics.IsBigO.of_bound K
  simpa only [Real.norm_eq_abs] using h

private lemma stationary {f w : ℝ → ℝ} {x m : ℝ} (df : HasDerivAt f 0 x) (h : f x = 1)
    (hm : m < 1) :
    HasDerivAt (fun y => 1+(f y-1)/(1-min (w y) m)) 0 x := by
  refine small (K := (1-m)⁻¹) df (Eventually.of_forall ?_)
  intro y
  have hp : 0 < 1-m := sub_pos.mpr hm
  have hl : 1-m ≤ 1-min (w y) m := sub_le_sub_left (min_le_right _ _) _
  simp only [h,sub_self,zero_div,add_zero,add_sub_cancel_left,abs_div,abs_of_pos (hp.trans_le hl)]
  rw [inv_mul_eq_div]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hp hl

variable {p : Params} {k : Trajectory (shift p 0)} {x t : ℝ}

theorem Passages.falling_under {z g : ℝ} (u : Passages k t)
    (hp : p.admissible) (hu : k.w k.T = 1)
    {S w f W : ℝ → ℝ} (dS : HasDerivAt S z x) (dW : HasDerivAt W g x) (hg : g < 0)
    (df : HasDerivAt f 0 x) (hS : S x = k.S) (hW : W x = k.w t) (he : f x = 1)
    (compares : ∀ᶠ y in 𝓝[>] x, ∃ (b : ℝ) (h : Trajectory (shift p b)) (r : ℝ),
      (shift p b).admissible ∧ Passages h r ∧ Nonempty (Turns h r) ∧ Faster k h ∧
      S y = h.S ∧ w y = h.w r ∧ f y = h.w h.T ∧ w y ≤ W y) : z < 0 := by
  have h₀ : (shift p 0).admissible := by simpa using hp
  let a := u.wings h₀
  let m := k.w t
  let c := fun y => W y/(1-W y)
  let l := fun y => 1+(f y-1)/(1-min (w y) m)
  have hm : m < 1 := (u.mid h₀).1
  have hn : 0 < 1-W x := by rw [hW]; exact sub_pos.mpr hm
  have dc : HasDerivAt c (g/(1-W x)^2) x := by
    convert! dW.div (dW.const_sub 1) hn.ne' using 1
    ring
  have dg : g/(1-W x)^2 < 0 := div_neg_of_neg_of_pos hg (sq_pos_of_pos hn)
  have es : S x = a.S := hS.trans (u.moment h₀).symm
  have ec : c x = a.e.c := by simp [c,hW,a,(u.constants h₀).2.1]
  have el : l x = a.balance := by simp [l,he,a,(u.neutral h₀ hu).1]
  have hl : HasDerivAt l 0 x := stationary df he hm
  have hd := grows ((df.const_mul m).sub dW) (by simpa using neg_pos.mpr hg)
  have hv := grows dW.neg (neg_pos.mpr hg)
  apply a.falling_of_le hp dS dc dg hl es ec el
  filter_upwards [compares,hd,hv] with y hy hd hv
  obtain ⟨b,h,r,hb,v,⟨ht⟩,hf,hS,hw,hf',hWY⟩ := hy
  have hh : W y < m := by simpa [hW] using hv
  have hi : W y < m*f y := by
    change m*f x - W x < m*f y-W y at hd
    rw [he,hW] at hd
    dsimp only [m] at hd ⊢
    linarith
  have hn' : 0 < 1-W y := sub_pos.mpr (hh.trans hm)
  have hw' : w y < m := hWY.trans_lt hh
  obtain ⟨e,b₁,b₂⟩ := v.constants hb
  rw [←hw,←hf'] at e b₂
  rw [←hw] at b₁
  have h₁ : (v.wings hb).e.c ≤ c y := by
    rw [b₁]
    apply (div_le_div_iff₀ (sub_pos.mpr (hw'.trans hm)) hn').mpr
    linarith only [hWY]
  have h₂ : c y ≤ c x := by
    apply (div_le_div_iff₀ hn' hn).mpr
    rw [hW]
    dsimp only [m] at hh
    linarith only [hh]
  have h₃ : (v.wings hb).i.c ≤ a.i.c := by
    have hj := (v.mid hb).2
    rw [←hw,←hf'] at hj
    rw [b₂,(u.neutral h₀ hu).2,←ec]
    apply (div_le_div_iff₀ (sub_pos.mpr hj) hn).mpr
    rw [hW]
    dsimp only [m] at hi
    linarith only [hi,hWY]
  have h₄ : l y = (v.wings hb).balance := by
    rw [e]
    unfold l
    rw [min_eq_left hw'.le]
    field_simp [(sub_pos.mpr (hw'.trans hm)).ne']
    ring
  exact ⟨v.wings hb,u.nested v h₀ hb ht hf (h₁.trans (ec ▸ h₂)) h₃,
    hS.trans (v.moment hb).symm,h₁,h₂,h₄⟩

variable {m : Maps} {D : Family} {β : ℝ → ℝ}

theorem Branch.at_zero (v : Branch D x β) :
    Tendsto (fun y => point y (β y)) (𝓝 x) (𝓝 (point x 0)) := by
  simpa only [v.start] using v.velocity.continuousAt.tendsto

namespace Regular

variable {u : Input} (r : Regular m p D u)

include r in
/-- A common bound on mechanical speed all the way through the
return. It uses only smoothness near the original compact tour. -/
theorem speed_bound : ∃ B > 0, ∀ᶠ v in 𝓝 u,
    ∀ t ∈ Icc 0 (m.time v), -B ≤ Exterior.speed p (m.run v t) := by
  let f := fun t => -Exterior.speed p (m.run u t)
  have hc : ContinuousOn f (Icc 0 (m.time u)) := fun t ht =>
    ((Exterior.speed_cont p _ (r.upper t ht)).comp_of_eq (r.solution ht).continuousAt rfl).neg.continuousWithinAt
  obtain ⟨L,hL⟩ := isCompact_Icc.bddAbove_image hc
  let B := max L 0 + 1
  have hB : L < B := lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one
  refine ⟨B,lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one,?_⟩
  have hv : ∀ᶠ v in 𝓝 u, ∀ t ∈ Icc (0:ℝ) 1, -B < Exterior.speed p (m.run v (t*m.time v)) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have hf : ContinuousAt (fun w : Input × ℝ => (w.2 * m.time w.1,w.1)) (u,t) :=
      (continuousAt_snd.mul (r.dtime.continuousAt.comp_of_eq continuousAt_fst rfl)).prodMk
        continuousAt_fst
    have hy : t * m.time u ∈ Icc 0 (m.time u) :=
      ⟨mul_nonneg ht.1 r.period_pos.le,by simpa using mul_le_mul_of_nonneg_right ht.2 r.period_pos.le⟩
    have he : -B < Exterior.speed p (m.run u (t*m.time u)) :=
      neg_lt.mp ((hL ⟨_,hy,rfl⟩).trans_lt hB)
    have hu := (Exterior.speed_cont p _ (r.upper _ hy)).comp_of_eq (r.smooth _ hy).continuousAt rfl
    exact hf.eventually (hu.eventually (lt_mem_nhds he))
  filter_upwards [hv,r.eventually] with v hv hr t ht
  have hi := hv (t/m.time v) ⟨div_nonneg ht.1 hr.period_pos.le,(div_le_one hr.period_pos).mpr ht.2⟩
  rw [div_mul_cancel₀ t hr.period_pos.ne'] at hi
  exact hi.le

variable (r : Regular m p D (point x 0)) (hz : D (point x 0) = 0)

theorem start_eq : (r.path hz).z 0 = m.sec (point x 0) := r.start.self_of_nhds

theorem initial_gain (u : Passages (r.path hz) t) (hp : p.admissible)
    (v : Branch D x β) (ht : 0 < (m.tangent (point x 0)).1) :
    ∃ a > 0, ∀ᶠ y in 𝓝[>] x, ∀ (s : Regular m p D (point y (β y))) (hy : D (point y (β y)) = 0),
      (s.path hy).y 0 = p.A →
      a*(y-x) + |β y| * (Saddle.S p p.A / p.A) * (s.path hy).T <
        Exterior.speed p ((s.path hy).z 0) - Exterior.speed p ((r.path hz).z 0) := by
  let V := Saddle.S p p.A / p.A
  have hV : 0 < V := div_pos (Saddle.S_pos _ hp.1) hp.1
  let T := fun y => m.time (point y (β y))
  let X := fun y => (m.sec (point y (β y))).1
  let d := (m.tangent (point x 0)).1
  have hsec := (r.chart.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq
    x v.velocity (by rw [v.start])
  have dX : HasDerivAt X d x := by
    have hg := (hasFDerivAt_fst (𝕜 := ℝ) (p := m.sec (point x (β x)))).comp_hasDerivAt x hsec
    exact hg
  have dT : DifferentiableAt ℝ T x :=
    ((r.dtime.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq
      x v.velocity (by rw [v.start])).differentiableAt
  have dB : HasDerivAt (fun y => |β y|) 0 x := by
    apply small (K := 1) v.deriv
    simp [v.start]
  let a := V*d/2
  have ha : 0 < a := half_pos (mul_pos hV ht)
  let f := fun y => V*X y - |β y| *V*T y - a*(y-x)
  have df : HasDerivAt f a x := by
    convert! ((dX.const_mul V).sub ((dB.mul_const V).mul dT.hasDerivAt)).sub
      (((hasDerivAt_id x).sub_const x).const_mul a) using 1
    simp only [v.start,abs_zero,zero_mul,zero_add,sub_zero,mul_one]
    unfold a
    ring
  refine ⟨a,ha,?_⟩
  filter_upwards [grows df ha] with y hy s hr he
  rw [Exterior.speed_at p _ he,Exterior.speed_at p _ u.starts,r.start_eq hz,
    show (s.path hr).z 0 = m.sec (point y (β y)) from s.start.self_of_nhds]
  change a*(y-x) + |β y| * V * T y < V*(X y+p.t) - V*(_+p.t)
  simp only [f,X,v.start,abs_zero,zero_mul,sub_self,mul_zero,sub_zero] at hy
  unfold X
  linarith only [hy]

end Regular

/-- Geometric continuation data. The comparison of duration is now
a consequence of the quadratic equations and the initial orientation. -/
structure Outward (r : Regular m p D (point x 0)) (hz : D (point x 0) = 0)
    (β τ : ℝ → ℝ) : Prop where
  base : Passages (r.path hz) (τ x)
  tangent : 0 < (m.tangent (point x 0)).1
  nested : ∀ᶠ y in 𝓝[>] x, ∀ (k : Regular m p D (point y (β y))) (h₀ : D (point y (β y)) = 0),
    Passages (k.path h₀) (τ y) ∧ Nonempty (Turns (k.path h₀) (τ y)) ∧ Faster (r.path hz) (k.path h₀)

theorem Outward.falling {r : Regular m p D (point x 0)} {hz : D (point x 0) = 0}
    {τ : ℝ → ℝ} (u : Outward r hz β τ) (v : Branch D x β) (hp : p.admissible)
    (hd : deriv (slice D 0) x = 0) (h₂ : iteratedDeriv 2 (slice D 0) x = 0) :
    deriv (fun y => m.S p (point y (β y))) x < 0 := by
  have e : Regular m p D (x,0) := r
  have dw := e.slope v hp hd h₂
  have df := e.final_rate v hd h₂
  have hm := r.final_neutral hz hd
  obtain ⟨B,hB,hbound⟩ := r.speed_bound
  obtain ⟨a,ha,hgain⟩ := r.initial_gain hz u.base hp v u.tangent
  let h := r.path hz
  let W := fun y => h.w (τ x) / (1 + a*(y-x)*u.base.duration/B)
  let w := fun y => m.weight p (point y (β y)) (τ y)
  have ht := u.base.duration_pos (by simpa using hp)
  have hw := h.positive _ (Ioo_subset_Icc_self u.base.cross)
  have dW : HasDerivAt W (-(h.w (τ x)*(a*u.base.duration/B))) x := by
    have dh := (((((hasDerivAt_id x).sub_const x).const_mul a).mul_const u.base.duration).div_const B).const_add 1
    have hh := (hasDerivAt_const x (h.w (τ x))).div dh (by simp)
    simpa only [id_eq,sub_self,mul_zero,zero_mul,zero_div,add_zero,one_pow,mul_one,
      zero_sub,div_one] using! hh
  rw [dw.deriv]
  apply u.base.falling_under (w := w) hp hm dw dW (neg_neg_of_pos (mul_pos hw (div_pos (mul_pos ha ht) hB))) df
  · rw [v.start,r.path_S hz]
  · simp [W,h]
  · rw [v.start]
    exact hm
  have hv := v.at_zero.mono_left (nhdsWithin_le_nhds (s := Ioi x))
  have hp' := ((continuous_snd.tendsto (point x 0)).comp hv).eventually (p.vary_eventually hp)
  filter_upwards [hv.eventually r.eventually,v.roots.filter_mono nhdsWithin_le_nhds,hp',u.nested,
    hv.eventually hbound,hgain,self_mem_nhdsWithin] with y k he hb hk hbound hgain hxy
  obtain ⟨hs,hc,hf⟩ := hk k he
  change (p.vary (0,β y)).admissible at hb
  rw [vary_shift] at hb
  refine ⟨β y,k.path he,τ y,hb,hs,hc,hf,(k.path_S he).symm,rfl,rfl,?_⟩
  exact hs.quantitative hp hb u.base (mul_pos ha (sub_pos.mpr hxy)) hB (hgain k he hs.starts) hbound

/-- Physical excursion data for the comparison. In addition to the regular
sections, these require just geometric nesting and outward orientation. -/
structure GeometricOrder (D : Family) (p : Params) (L R : ℝ) : Prop where
  charts : ∀ x, Neutral (slice D 0) L R x → ∃ m : Maps, Regular m p D (x,0)
  pairs : ∀ x y, ∀ (hx : Neutral (slice D 0) L R x) (hy : Neutral (slice D 0) L R y), x < y →
    ∃ (m n : Maps) (r : Regular m p D (point x 0)) (s : Regular n p D (point y 0)) (a b : ℝ),
      Passages (r.path hx.1.2) a ∧ Passages (s.path hy.1.2) b ∧ Nonempty (Turns (s.path hy.1.2) b) ∧
      Faster (r.path hx.1.2) (s.path hy.1.2) ∧ (r.path hx.1.2).x 0 < (s.path hy.1.2).x 0
  triples : ∀ x, ∀ hx : Triple (slice D 0) L R x, 0 < iteratedDeriv 3 (slice D 0) x →
    ∃ (m : Maps) (r : Regular m p D (point x 0)) (β τ : ℝ → ℝ),
      Branch D x β ∧ Outward r hx.1.1.2 β τ

theorem GeometricOrder.moments {L R : ℝ} (v : GeometricOrder D p L R) (hp : p.admissible) :
    Moments D p L R := by
  refine ⟨v.charts,?_,?_⟩
  · intro x y hx hy hxy
    obtain ⟨m,n,r,s,a,b,hr,hs,⟨ht⟩,hf,hw⟩ := v.pairs x y hx hy hxy
    refine ⟨m,n,r,s,?_⟩
    have hk : (shift p 0).admissible := by simpa using hp
    have hh := hr.order hs hk hk hp ht hf (r.final_neutral _ hx.2) (s.final_neutral _ hy.2)
      (hr.same_order hs hp hw).le
    erw [r.path_S hx.1.2,s.path_S hy.1.2] at hh
    exact hh
  · intro x hx h₃
    obtain ⟨m,r,β,τ,hb,hu⟩ := v.triples x hx h₃
    exact ⟨m,β,r,hb,hu.falling hb hp hx.1.2 hx.2⟩

theorem GeometricOrder.splittingData {L R : ℝ} (v : GeometricOrder D p L R) (hp : p.admissible)
    (hc : ∀ r ∈ Icc L R, ContDiffAt ℝ 3 D (r, 0))
    (hl : slice D 0 L < 0) (hr : slice D 0 R ≠ 0)
    (hm : FourCountingMultiplicity (slice D 0) L R) : SplittingData D L R :=
  (v.moments hp).splittingData hp hc hl hr hm

end
end FourCycles.Variation
