module

public import FourCycles.FrontFamily
public import FourCycles.SwingLimit

@[expose] public section

/-!
# Continuation of a positive leg under a stronger restoring force

Order propagates backward from the seam independently of the sign of
the velocity coefficient. The reference graph supplies a positive lower
bound in the compactness argument.
-/

open Set Filter
open scoped Topology ContDiff NNReal
noncomputable section
namespace FourCycles.Shooting.Front

private theorem bound_quot {f : ℝ → ℝ} {h : ℝ} {k : ℝ≥0} (hc : ContinuousOn f (Icc 0 h))
    (hd : ∀ x ∈ Ioo 0 h, ∃ v, HasDerivAt f v x ∧ |v| ≤ k) : LipschitzOnWith k f (Icc 0 h) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  have H (x y : ℝ) (hx : x ∈ Icc 0 h) (hy : y ∈ Icc 0 h) (hl : x < y) :
      dist (f y) (f x) ≤ k*dist y x := by
    have h₁ : Ioo x y ⊆ Ioo 0 h := Ioo_subset_Ioo hx.1 hy.2
    obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope f hl (hc.mono (Icc_subset_Icc hx.1 hy.2))
      (fun t ht => (hd t (h₁ ht)).choose_spec.1.differentiableAt.differentiableWithinAt)
    obtain ⟨v,hv,hb⟩ := hd t (h₁ ht)
    rw [hv.deriv] at he
    rw [Real.dist_eq,Real.dist_eq,←(eq_div_iff (sub_pos.mpr hl).ne').mp he,abs_mul]
    exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
  intro x hx y hy
  rcases lt_trichotomy x y with h | rfl | h
  · rw [dist_comm (f x),dist_comm x]; exact H _ _ hx hy h
  · simp
  exact H _ _ hy hx h

variable {a b : ℝ → ℝ} {W h x : ℝ} (v : Front a b h W)

theorem nonneg (hx : x ∈ Icc 0 h) : 0 ≤ v.u x := (v.pos _ hx).le

def flat := v.u ∘ clip h

theorem flat_eq (hx : x ∈ Icc 0 h) : v.flat x = v.u x := congrArg v.u (clip_eq hx)
theorem flat_d (hx : x ∈ Ioo 0 h) : HasDerivAt v.flat (a x*speed (v.flat x)+b x) x := by
  rw [v.flat_eq (Ioo_subset_Icc_self hx)]
  apply (v.rate x hx).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy
  exact v.flat_eq hy

theorem bounds {K : ℝ≥0} (hh : 0 < h) (hk : h ≤ K) (hW : Real.sqrt (1+2*W) ≤ K)
    (hab : ∀ x ∈ Icc 0 h, |a x| ≤ K ∧ |b x| ≤ K) :
    (∀ x, v.flat x ∈ Icc 0 (((K:ℝ)+2*(K:ℝ)^2)^2)) ∧ LipschitzWith (K*(1+K+2*K^2)) v.flat := by
  let g := fun x => Real.sqrt (1+2*v.u x)
  have gp (x : ℝ) (hx : x ∈ Icc 0 h) : 1 ≤ g x :=
    Real.one_le_sqrt.mpr (by linarith only [v.nonneg hx])
  have gm (x : ℝ) : speed (v.u x) ≤ g x := Real.sqrt_le_sqrt (by linarith)
  have hp (x : ℝ) (hx : x ∈ Icc 0 h) : |a x*speed (v.u x)+b x| ≤ (K:ℝ)*(g x+1) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (show 0 ≤ speed (v.u x) from Real.sqrt_nonneg _)]
    linarith only [mul_le_mul (hab _ hx).1 (gm x) (Real.sqrt_nonneg _) K.coe_nonneg,(hab _ hx).2]
  have hl : LipschitzOnWith (2*K) g (Icc 0 h) := by
    apply bound_quot ((continuousOn_const.add (continuousOn_const.mul v.c)).sqrt)
    intro x hx
    have h₁ := Ioo_subset_Icc_self hx
    have h₂ := v.pos _ h₁
    have h₃ := gp _ h₁
    have h₄ := zero_lt_one.trans_le h₃
    have hd : HasDerivAt g ((a x*speed (v.u x)+b x)/g x) x := by
      apply ((((v.rate x hx).const_mul 2).const_add 1).sqrt (by positivity)).congr_deriv
      change 2*_/(2*g x) = _
      field_simp
    refine ⟨_,hd,?_⟩
    rw [abs_div,abs_of_pos h₄,div_le_iff₀ h₄,NNReal.coe_mul,NNReal.coe_ofNat]
    linarith only [hp _ h₁,mul_le_mul_of_nonneg_left h₃ K.coe_nonneg]
  have hg (x : ℝ) (hx : x ∈ Icc 0 h) : g x ≤ (K:ℝ)+2*(K:ℝ)^2 := by
    have hd := hl.dist_le_mul _ hx _ (right_mem_Icc.mpr hh.le)
    have he : g h ≤ K := by simpa only [g,v.last] using hW
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hx.2),NNReal.coe_mul,NNReal.coe_ofNat] at hd
    linarith only [hd,he,le_abs_self (g x-g h),mul_nonneg K.coe_nonneg hx.1,mul_le_mul_of_nonneg_left hk K.coe_nonneg]
  constructor
  · intro x
    have hu := clip_mem hh.le x
    have hv := v.nonneg hu
    have ht := (sq_le_sq₀ (zero_le_one.trans (gp _ hu)) (by positivity)).mpr (hg _ hu)
    have he : g (clip h x)^2 = 1+2*v.u (clip h x) := Real.sq_sqrt (by positivity)
    exact ⟨hv,show v.u (clip h x) ≤ _ by linarith only [ht,he,hv]⟩
  have hu : LipschitzOnWith (K*(1+K+2*K^2)) v.u (Icc 0 h) := by
    apply bound_quot v.c
    intro x hx
    refine ⟨_,v.rate x hx,(hp x (Ioo_subset_Icc_self hx)).trans ?_⟩
    push_cast
    apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
    linarith only [hg x (Ioo_subset_Icc_self hx)]
  intro x y
  exact (hu (clip_mem hh.le x) (clip_mem hh.le y)).trans
    (mul_le_mul_right (show edist (clip h x) (clip h y) ≤ edist x y by simpa using clip_lip h x y) _)

theorem dominates {c : ℝ → ℝ} {Z : ℝ} (u : Front a c h Z) (hl : 0 ≤ h) (hW : Z ≤ W)
    (ha : ContinuousOn a (Icc 0 h)) (hf : ∀ x ∈ Ioo 0 h, b x ≤ c x) :
    ∀ x ∈ Icc 0 h, u.u x ≤ v.u x := by
  let B := fun y => -(2*a y)/(speed (v.u y)+speed (u.u y))
  have hp (y : ℝ) (hy : y ∈ Icc 0 h) : 0 < speed (v.u y)+speed (u.u y) :=
    add_pos (speed_pos (v.pos _ hy)) (speed_pos (u.pos _ hy))
  have hb : ContinuousOn B (Icc 0 h) :=
    (continuousOn_const.mul ha).neg.div ((speed_cont.comp_continuousOn v.c).add
      (speed_cont.comp_continuousOn u.c)) (fun y hy => (hp _ hy).ne')
  let g := B ∘ clip h
  have hg : Continuous g := hb.comp_continuous (clip_lip h).continuous (fun _ => clip_mem hl _)
  let m := fun y => Real.exp (∫ s in 0..y, g s)
  have hd (y : ℝ) : HasDerivAt m (m y*g y) y := (hg.integral_hasStrictDerivAt 0 y).hasDerivAt.exp
  let q := m*(v.u-u.u)
  have hq : ContinuousOn q (Icc 0 h) :=
    (continuous_iff_continuousAt.mpr (fun y => (hd y).continuousAt)).continuousOn.mul (v.c.sub u.c)
  have hk (y) (hy : y ∈ Ioo 0 h) : HasDerivAt q (m y*(b y-c y)) y := by
    refine ((hd y).mul ((v.rate y hy).sub (u.rate y hy))).congr_deriv ?_
    have he : g y = B y := by dsimp only [g,Function.comp_apply]; rw [clip_eq (Ioo_subset_Icc_self hy)]
    rw [he,Pi.sub_apply]
    have hn := hp y (Ioo_subset_Icc_self hy)
    unfold B
    field_simp
    linear_combination (m y*a y)*speed_sq (v.nonneg (Ioo_subset_Icc_self hy)) -
      (m y*a y)*speed_sq (u.nonneg (Ioo_subset_Icc_self hy))
  have anti : AntitoneOn q (Icc 0 h) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hq
    · rw [interior_Icc];exact fun _ hx => (hk _ hx).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro y hy
    rw [(hk _ hy).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hf _ hy))
  intro x hx
  have he : 0 ≤ q h := by
    change 0 ≤ m h*(v.u h-u.u h)
    rw [v.last,u.last]
    exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hW)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (he.trans (anti hx (right_mem_Icc.mpr hl) hx.2)) (Real.exp_pos _))

variable {A R t : ℝ} {k : ℝ → ℝ → ℝ} {V : ℝ → ℝ}

def domain (a : ℝ → ℝ) (k : ℝ → ℝ → ℝ) (A R : ℝ) (V : ℝ → ℝ) :=
  {t | t ∈ Icc 0 R ∧ Nonempty (Front a (k t) A (V t))}

theorem closed (u : Front a (k 0) A (V 0)) (hA : 0 < A) (hs : ∀ t ∈ Icc 0 R, Smooth a k t A)
    (hc : Continuous V) (hV : ∀ t ∈ Icc 0 R, V 0 ≤ V t)
    (hle : ∀ t ∈ Ioc 0 R, ∀ x ∈ Ioo 0 A, k t x ≤ k 0 x) : IsClosed (domain a k A R V) := by
  apply IsSeqClosed.isClosed
  intro r p h hp
  have hr (n : ℕ) := (h n).1
  let v := fun n : ℕ => (h n).2.some
  have hR := (hr 0).1.trans (hr 0).2
  have hp' := isClosed_Icc.mem_of_tendsto hp (Eventually.of_forall hr)
  have ha : ContinuousOn a (Icc 0 A) := fun _ h => (hs _ hp' _ h).1.continuousAt.continuousWithinAt
  have hb : ContinuousOn (Function.uncurry k) (Icc 0 R ×ˢ Icc 0 A) :=
    fun _ h => (hs _ h.1 _ h.2).2.continuousAt.continuousWithinAt
  have hW : Continuous (fun t => Real.sqrt (1+2*V t)) := (continuous_const.add (continuous_const.mul hc)).sqrt
  obtain ⟨m,hm⟩ := (isCompact_Icc.image_of_continuousOn ha.nnnorm).bddAbove
  obtain ⟨n,hn⟩ := ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hb.nnnorm).bddAbove
  obtain ⟨q,hq⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := R)).image_of_continuousOn hW.continuousOn).bddAbove
  let K := max (max A q).toNNReal (max m n)
  have hK : max A q ≤ (K:ℝ) := (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr (le_max_left _ _))
  have hbound (i : ℕ) := (v i).bounds hA ((le_max_left _ _).trans hK)
    ((hq ⟨r i,hr i,rfl⟩).trans ((le_max_right _ _).trans hK)) (by
      intro x hx
      exact ⟨(hm ⟨x,hx,rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _)),
        (hn ⟨(r i,x),⟨hr i,hx⟩,rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))⟩)
  obtain ⟨z,φ,hφ,hz',hz⟩ := ascoli hA.le (fun n => (hbound n).1) (fun n => (hbound n).2)
  let f := fun n x => (v (φ n)).flat (clip A x)
  have hf (n : ℕ) (x : ℝ) (hx : x ∈ Icc 0 A) : f n x = (v (φ n)).u x := by
    dsimp only [f]; rw [clip_eq hx,flat_eq _ hx]
  have hr' := hp.comp hφ.tendsto_atTop
  have hz₀ : z A = V p := by
    apply tendsto_nhds_unique (hz.tendsto_at A)
    apply (hc.continuousAt.tendsto.comp hr').congr'
    filter_upwards with n
    exact ((hf _ _ (right_mem_Icc.mpr hA.le)).trans (v (φ n)).last).symm
  have hp₀ (x : ℝ) (hx : x ∈ Icc 0 A) : 0 < z x := by
    have h₁ (n : ℕ) : u.u x ≤ f n x := by
      rw [hf _ _ hx]
      apply (v _).dominates u hA.le (hV _ (hr _)) ha _ x hx
      intro y hy
      rcases (hr (φ n)).1.eq_or_lt with he|he
      · rw [←he]
      exact hle _ ⟨he,(hr _).2⟩ _ hy
    exact (u.pos _ hx).trans_le (ge_of_tendsto (hz.tendsto_at x) (Eventually.of_forall h₁))
  let D := fun (q : ℝ × Plane) => a (clip A q.2.1)*speed q.2.2 + k (clip R q.1) (clip A q.2.1)
  have hD : Continuous D := by
    have h₁ : Continuous (fun q : ℝ × Plane => clip A q.2.1) :=
      (clip_lip A).continuous.comp continuous_snd.fst
    have h₂ : Continuous (fun q : ℝ × Plane => clip R q.1) := (clip_lip R).continuous.comp continuous_fst
    exact ((ha.comp_continuous h₁ (fun _ => clip_mem hA.le _)).mul (speed_cont.comp continuous_snd.snd)).add
      (hb.comp_continuous (h₂.prodMk h₁) (fun _ => ⟨clip_mem hR _,clip_mem hA.le _⟩))
  let g := fun n x => (clip A x,f n x)
  let w := fun x => (clip A x,z x)
  have ht : TendstoUniformly g w atTop := by
    rw [Metric.tendstoUniformly_iff] at hz ⊢
    intro ε hε
    filter_upwards [hz ε hε] with n hn x
    exact max_lt (by simpa [w,g] using hε) (hn x)
  have ht' := Confinement.compose_limit (K := Icc 0 A ×ˢ Icc 0 (((K:ℝ)+2*(K:ℝ)^2)^2))
    (isCompact_Icc.prod isCompact_Icc) (fun n x => ⟨clip_mem hA.le x,(hbound (φ n)).1 _⟩) ht hr' hD
  have hd (x : ℝ) (hx : x ∈ Ioo 0 A) : HasDerivAt z (a x*speed (z x)+k p x) x := by
    have he : ∀ᶠ n in atTop, ∀ t ∈ Ioo 0 A, HasDerivAt (f n) (D (r (φ n),g n t)) t := by
      filter_upwards with n t ht
      have h₂ : f n =ᶠ[𝓝 t] (v (φ n)).u := by
        filter_upwards [Icc_mem_nhds ht.1 ht.2] with x hx
        exact hf n x hx
      simpa only [D,g,clip_eq (hr (φ n)),clip_eq (Ioo_subset_Icc_self ht),h₂.eq_of_nhds] using
        ((v (φ n)).rate t ht).congr_of_eventuallyEq h₂
    have hd' := hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo ht'.tendstoUniformlyOn he
      (fun t _ => hz.tendsto_at t) hx
    simpa only [D,w,clip_eq hp',clip_eq (Ioo_subset_Icc_self hx)] using hd'
  exact ⟨hp',⟨⟨z,hz₀,hz'.continuousOn,hp₀,hd⟩⟩⟩

theorem continuation (u : Front a (k 0) A (V 0)) (hl : 0 < A) (ht : t ∈ Icc 0 R)
    (hs : ∀ t ∈ Icc 0 R, Smooth a k t A) (hc : Continuous V) (hV : ∀ t ∈ Icc 0 R, V 0 ≤ V t)
    (hle : ∀ t ∈ Ioc 0 R, ∀ x ∈ Ioo 0 A, k t x ≤ k 0 x) : Nonempty (Front a (k t) A (V t)) := by
  have h₀ : 0 ∈ domain a k A R V := ⟨left_mem_Icc.mpr (ht.1.trans ht.2),⟨u⟩⟩
  have hk := (isCompact_Icc (a := (0:ℝ)) (b := t)).inter_right (u.closed hl hs hc hV hle)
  obtain ⟨x,⟨hx,hx'⟩,hm⟩ := hk.exists_isMaxOn ⟨0,left_mem_Icc.mpr ht.1,h₀⟩ continuous_id.continuousOn
  obtain ⟨hp,⟨v⟩⟩ := hx'
  rcases hx.2.lt_or_eq with hh|rfl
  swap
  · exact ⟨v⟩
  have hi : ContinuousAt (fun t => (t,V t)) x := continuousAt_id.prodMk hc.continuousAt
  have h := hi.tendsto.eventually (v.smooth hl (hs _ hp)).2
  obtain ⟨y,hy,hw⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT hh)
    (h.filter_mono nhdsWithin_le_nhds)).exists
  exact (hy.1.not_ge (hm ⟨⟨hx.1.trans hy.1.le,hy.2.le⟩,⟨hx.1.trans hy.1.le,hy.2.le.trans ht.2⟩,hw⟩)).elim

theorem continue_force (u : Front a (k 0) A W) (hl : 0 < A) (ht : t ∈ Icc 0 R)
    (hs : ∀ r ∈ Icc 0 R, Smooth a k r A) (hb : ∀ r ∈ Ioc 0 R, ∀ x ∈ Ioo 0 A, k r x ≤ k 0 x) :
    Nonempty (Front a (k t) A W) :=
  u.continuation (V := fun _ => W) hl ht hs continuous_const (fun _ _ => le_rfl) hb

include v in
theorem strengthen {c : ℝ → ℝ} (hl : 0 < h) (ha : ∀ x ∈ Icc 0 h, ContDiffAt ℝ ω a x)
    (hb : ∀ x ∈ Icc 0 h, ContDiffAt ℝ ω b x) (hc : ∀ x ∈ Icc 0 h, ContDiffAt ℝ ω c x)
    (he : ∀ x ∈ Ioo 0 h, c x ≤ b x) : Nonempty (Front a c h W) := by
  let k := fun t x => b x + t*(c x-b x)
  have h₀ : k 0 = b := by ext; simp [k]
  have h₁ : k 1 = c := by ext; simp [k]
  have hV : Nonempty (Front a (k 0) h W) := by rw [h₀]; exact ⟨v⟩
  have hs (t : ℝ) (_ : t ∈ Icc 0 1) : Smooth a k t h := by
    intro x hx
    have h₁ := (hb _ hx).comp (t,x) (f := Prod.snd) contDiffAt_snd
    have h₂ := (hc _ hx).comp (t,x) (f := Prod.snd) contDiffAt_snd
    exact ⟨ha _ hx,h₁.add (contDiffAt_fst.mul (h₂.sub h₁))⟩
  rw [←h₁]
  apply hV.some.continue_force hl (right_mem_Icc.mpr zero_le_one) hs
  intro r hr x hx
  rw [h₀]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hr.1.le (sub_nonpos.mpr (he _ hx)))

include v in
theorem raise {U : ℝ} (hl : 0 < h) (ha : ∀ x ∈ Icc 0 h, ContDiffAt ℝ ω a x)
    (hb : ∀ x ∈ Icc 0 h, ContDiffAt ℝ ω b x) (he : W ≤ U) : Nonempty (Front a b h U) := by
  let V := fun t : ℝ => W+t
  have h₀ : V 0 = W := add_zero W
  have h₁ : V (U-W) = U := by dsimp only [V]; ring
  have hv : Nonempty (Front a b h (V 0)) := by rw [h₀]; exact ⟨v⟩
  rw [←h₁]
  exact hv.some.continuation (k := fun _ => b) (V := V) hl (right_mem_Icc.mpr (sub_nonneg.mpr he))
    (fun _ _ => Smooth.const ha hb) (continuous_const.add continuous_id)
    (fun _ ht => add_le_add_right ht.1 W) (fun _ _ _ _ => le_rfl)

end FourCycles.Shooting.Front
end
