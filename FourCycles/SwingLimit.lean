module

public import FourCycles.SwingFamily
public import FourCycles.PeriodicLimit

@[expose] public section

/-!
# Compactness of kinetic graphs

Clipping at the turn preserves uniform Lipschitz bounds. The
pair of energies therefore has a uniformly convergent subsequence.
The differential equations pass to the limit before the turn,
including at possible interior zeros.
-/

namespace FourCycles.Shooting
open Set Filter
open scoped Topology NNReal BoundedContinuousFunction
noncomputable section

def clip (h t : ℝ) := min (max t 0) h

theorem clip_mem {h : ℝ} (hh : 0 ≤ h) (x : ℝ) : clip h x ∈ Icc 0 h :=
  ⟨le_min (le_max_right _ _) hh,min_le_right _ _⟩
theorem clip_eq {h x : ℝ} (hx : x ∈ Icc 0 h) : clip h x = x := by
  rw [clip,max_eq_left hx.1,min_eq_left hx.2]
theorem clip_lip (h : ℝ) : LipschitzWith 1 (clip h) := (LipschitzWith.id.max_const 0).min_const h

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

namespace Leg
variable {a b : ℝ → ℝ} {h x : ℝ} (v : Leg a b h)

def flat := v.u ∘ clip h

theorem flat_eq (hx : x ∈ Icc 0 h) : v.flat x = v.u x := congrArg v.u (clip_eq hx)
theorem flat_d (hx : x ∈ Ioo 0 h) : HasDerivAt v.flat (a x*speed (v.flat x)+b x) x := by
  rw [v.flat_eq (Ioo_subset_Icc_self hx)]
  apply (v.rate x hx).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy
  exact v.flat_eq hy

theorem bounds {K : ℝ≥0} (hh : 0 < h) (hk : h ≤ K)
    (hab : ∀ x ∈ Icc 0 h, |a x| ≤ K ∧ |b x| ≤ K) :
    (∀ x, v.flat x ∈ Icc 0 ((1+2*(K:ℝ)^2)^2)) ∧ LipschitzWith (K*(2+2*K^2)) v.flat := by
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
    have h₂ := v.pos _ (Ioo_subset_Ico_self hx)
    have h₃ := gp _ h₁
    have h₄ := zero_lt_one.trans_le h₃
    have hd : HasDerivAt g ((a x*speed (v.u x)+b x)/g x) x := by
      apply ((((v.rate x hx).const_mul 2).const_add 1).sqrt (by positivity)).congr_deriv
      change 2*_/(2*g x) = _
      field_simp
    refine ⟨_,hd,?_⟩
    rw [abs_div,abs_of_pos h₄,div_le_iff₀ h₄,NNReal.coe_mul,NNReal.coe_ofNat]
    linarith only [hp _ h₁,mul_le_mul_of_nonneg_left h₃ K.coe_nonneg]
  have hg (x : ℝ) (hx : x ∈ Icc 0 h) : g x ≤ 1+2*(K:ℝ)^2 := by
    have hd := hl.dist_le_mul _ hx _ (right_mem_Icc.mpr hh.le)
    have he : g h = 1 := by simp [g,v.zero]
    rw [he,Real.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hx.2),NNReal.coe_mul,NNReal.coe_ofNat] at hd
    linarith only [hd,le_abs_self (g x-1),mul_nonneg K.coe_nonneg hx.1,mul_le_mul_of_nonneg_left hk K.coe_nonneg]
  constructor
  · intro x
    have hu := clip_mem hh.le x
    have hv := v.nonneg hu
    have ht := (sq_le_sq₀ (zero_le_one.trans (gp _ hu)) (by positivity)).mpr (hg _ hu)
    have he : g (clip h x)^2 = 1+2*v.u (clip h x) := Real.sq_sqrt (by positivity)
    exact ⟨hv,show v.u (clip h x) ≤ _ by linarith only [ht,he,hv]⟩
  have hu : LipschitzOnWith (K*(2+2*K^2)) v.u (Icc 0 h) := by
    apply bound_quot v.c
    intro x hx
    refine ⟨_,v.rate x hx,(hp x (Ioo_subset_Icc_self hx)).trans ?_⟩
    push_cast
    apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
    linarith only [hg x (Ioo_subset_Icc_self hx)]
  intro x y
  exact (hu (clip_mem hh.le x) (clip_mem hh.le y)).trans
    (mul_le_mul_right (show edist (clip h x) (clip h y) ≤ edist x y by simpa using clip_lip h x y) _)

end Leg

variable {a : ℝ → ℝ} {b : ℝ → ℝ → ℝ} {R A h E p : ℝ}

theorem ascoli {f : ℕ → ℝ → ℝ} {K : ℝ≥0} (hr : 0 ≤ R)
    (hb : ∀ n x, f n x ∈ Icc 0 A) (hc : ∀ n, LipschitzWith K (f n)) :
    ∃ z : ℝ → ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Continuous z ∧
      TendstoUniformly (fun n x => f (φ n) (clip R x)) z atTop := by
  let I := Icc (0:ℝ) R
  let F (n : ℕ) : I →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun t => f n t, (hc n).continuous.comp continuous_subtype_val⟩
  have hF : IsCompact (closure (range F)) := by
    apply BoundedContinuousFunction.arzela_ascoli (Icc 0 A) isCompact_Icc (range F)
    · rintro _ x ⟨n,rfl⟩; exact hb n x
    apply UniformEquicontinuous.equicontinuous
    apply LipschitzWith.uniformEquicontinuous _ K
    rintro ⟨_,n,rfl⟩
    exact fun t u => hc n t.val u.val
  obtain ⟨g,_,φ,hφ,ht⟩ := hF.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  have hu : TendstoUniformly (fun n (t : I) => f (φ n) t) g atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp ht
  let π : ℝ → I := fun x => ⟨clip R x,clip_mem hr x⟩
  exact ⟨g ∘ π,φ,hφ,g.continuous.comp ((clip_lip R).continuous.subtype_mk _),hu.comp π⟩

structure Shadow (a b : ℝ → ℝ) (h E : ℝ) where
  f : ℝ → ℝ
  cont : Continuous f
  nonneg : ∀ x, 0 ≤ f x
  start : f 0 = E
  rest : f h = 0
  law : ∀ x ∈ Ioo 0 h, HasDerivAt f (a x*speed (f x)+b x) x

variable {r y : ℕ → ℝ}

theorem shadow (v : ∀ n, Leg a (b (r n)) (y n)) (hr : ∀ n, r n ∈ Icc 0 R)
    (hy : ∀ n, y n ∈ Ioc 0 A) (hp : Tendsto r atTop (𝓝 p)) (hh : Tendsto y atTop (𝓝 h))
    (he : Tendsto (fun n => (v n).u 0) atTop (𝓝 E))
    (ha : ContinuousOn a (Icc 0 A)) (hb : ContinuousOn (Function.uncurry b) (Icc 0 R ×ˢ Icc 0 A)) :
    ∃ z : Shadow a (b p) h E, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoUniformly (fun n x => (v (φ n)).flat (clip A x)) z.f atTop := by
  have hA := ((hy 0).1.trans_le (hy 0).2).le
  have hR := (hr 0).1.trans (hr 0).2
  have hp' := isClosed_Icc.mem_of_tendsto hp (Eventually.of_forall hr)
  have hh' := isClosed_Icc.mem_of_tendsto hh (Eventually.of_forall fun n => Ioc_subset_Icc_self (hy n))
  obtain ⟨k,hk⟩ := (isCompact_Icc.image_of_continuousOn ha.nnnorm).bddAbove
  obtain ⟨l,hl⟩ := ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hb.nnnorm).bddAbove
  let K := max A.toNNReal (max k l)
  have hK : A ≤ (K:ℝ) := (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr (le_max_left _ _))
  have hbound (n : ℕ) := (v n).bounds (hy n).1 ((hy n).2.trans hK) (by
    intro x hx
    have hx' := Icc_subset_Icc_right (hy n).2 hx
    exact ⟨(hk ⟨x,hx',rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hl ⟨(r n,x),⟨hr n,hx'⟩,rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))⟩)
  obtain ⟨z,φ,hφ,hc,hz⟩ := ascoli hA (fun n => (hbound n).1) (fun n => (hbound n).2)
  let f := fun n x => (v (φ n)).flat (clip A x)
  have hr' := hp.comp hφ.tendsto_atTop
  have hy' := hh.comp hφ.tendsto_atTop
  have hm : Tendsto (fun n => f n (y (φ n))) atTop (𝓝 (z h)) :=
    hz.tendsto_comp hc.continuousAt hy'
  have hz₀ : z h = 0 := by
    apply tendsto_nhds_unique hm
    apply tendsto_const_nhds.congr'
    filter_upwards with n
    rw [show f n (y (φ n)) = (v (φ n)).flat (clip A (y (φ n))) from rfl,
      clip_eq (Ioc_subset_Icc_self (hy _)),(v _).flat_eq (right_mem_Icc.mpr (hy _).1.le),(v _).zero]
  have hz₁ : z 0 = E := by
    apply tendsto_nhds_unique (hz.tendsto_at 0)
    apply (he.comp hφ.tendsto_atTop).congr'
    filter_upwards with n
    rw [clip_eq (left_mem_Icc.mpr hA),(v _).flat_eq (left_mem_Icc.mpr (hy _).1.le)]
    rfl
  have hn (x : ℝ) : 0 ≤ z x := ge_of_tendsto (hz.tendsto_at x)
    (Eventually.of_forall (fun n => ((hbound (φ n)).1 _).1))
  let D := fun (q : ℝ × Plane) => a (clip A q.2.1)*speed q.2.2 + b (clip R q.1) (clip A q.2.1)
  have hD : Continuous D := by
    have h₁ : Continuous (fun q : ℝ × Plane => clip A q.2.1) :=
      (clip_lip A).continuous.comp continuous_snd.fst
    have h₂ : Continuous (fun q : ℝ × Plane => clip R q.1) := (clip_lip R).continuous.comp continuous_fst
    exact ((ha.comp_continuous h₁ (fun _ => clip_mem hA _)).mul (speed_cont.comp continuous_snd.snd)).add
      (hb.comp_continuous (h₂.prodMk h₁) (fun _ => ⟨clip_mem hR _,clip_mem hA _⟩))
  let g := fun n x => (clip A x,f n x)
  let w := fun x => (clip A x,z x)
  have ht : TendstoUniformly g w atTop := by
    rw [Metric.tendstoUniformly_iff] at hz ⊢
    intro ε hε
    filter_upwards [hz ε hε] with n hn x
    exact max_lt (by simpa [w,g] using hε) (hn x)
  have ht' := Confinement.compose_limit (K := Icc 0 A ×ˢ Icc 0 ((1+2*(K:ℝ)^2)^2))
    (isCompact_Icc.prod isCompact_Icc) (fun n x => ⟨clip_mem hA x,(hbound (φ n)).1 _⟩) ht hr' hD
  have hd (x : ℝ) (hx : x ∈ Ioo 0 h) : HasDerivAt z (a x*speed (z x)+b p x) x := by
    obtain ⟨s,hs,hs'⟩ := exists_between hx.2
    have hd : ∀ᶠ n in atTop, ∀ t ∈ Ioo 0 s, HasDerivAt (f n) (D (r (φ n),g n t)) t := by
      filter_upwards [hy'.eventually (eventually_gt_nhds hs')] with n hn t ht
      have h₀ : t ∈ Ioo 0 (y (φ n)) := ⟨ht.1,ht.2.trans hn⟩
      have h₁ : t ∈ Ioo 0 A := ⟨ht.1,h₀.2.trans_le (hy _).2⟩
      have h₂ : f n =ᶠ[𝓝 t] (v (φ n)).flat := by
        filter_upwards [Icc_mem_nhds h₁.1 h₁.2] with x hx
        exact congrArg (v (φ n)).flat (clip_eq hx)
      simpa only [D,g,clip_eq (hr (φ n)),clip_eq (Ioo_subset_Icc_self h₁),h₂.eq_of_nhds] using
        ((v (φ n)).flat_d h₀).congr_of_eventuallyEq h₂
    have hd' := hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo ht'.tendstoUniformlyOn hd
      (fun t _ => hz.tendsto_at t) ⟨hx.1,hs⟩
    have ht : x ∈ Icc 0 A := ⟨hx.1.le,hx.2.le.trans hh'.2⟩
    simpa only [D,w,clip_eq hp',clip_eq ht] using hd'
  exact ⟨⟨z,hc,hn,hz₁,hz₀,hd⟩,φ,hφ,hz⟩

namespace Shadow
variable {c : ℝ → ℝ} {x H : ℝ} (w : Shadow a c h E)

theorem singular (hx : x ∈ Ioo 0 h) (he : w.f x = 0) : c x = 0 := by
  have hm : IsLocalMin w.f x := Eventually.of_forall (fun y => he.trans_le (w.nonneg y))
  have hd := hm.deriv_eq_zero
  rw [(w.law x hx).deriv,he,speed_zero,mul_zero,zero_add] at hd
  exact hd

theorem initial (hx : x ∈ Ioc 0 h) (hc : ∀ y ∈ Ioo 0 x, 0 ≤ a y ∧ 0 ≤ c y) : E ≤ w.f x := by
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope w.f (fun y => a y*speed (w.f y)+c y)
    hx.1 w.cont.continuousOn (fun y hy => w.law y ⟨hy.1,hy.2.trans_le hx.2⟩)
  rw [w.start,sub_zero,eq_div_iff hx.1.ne'] at he
  exact sub_nonneg.mp (he ▸ mul_nonneg (add_nonneg (mul_nonneg (hc _ hu).1 (Real.sqrt_nonneg _)) (hc _ hu).2) hx.1.le)

theorem loss (u : Shadow (-a) c h H) (hx : x ∈ Ioo 0 h) (ha : ∀ y ∈ Ioo x h, 0 ≤ a y) : w.f x ≤ u.f x := by
  let d := fun y => a y*(speed (w.f y)+speed (u.f y))
  have hd (y : ℝ) (hy : y ∈ Ioo x h) : HasDerivAt (w.f-u.f) (d y) y := by
    have hv : y ∈ Ioo 0 h := ⟨hx.1.trans hy.1,hy.2⟩
    exact ((w.law y hv).sub (u.law y hv)).congr_deriv (by unfold d; rw [Pi.neg_apply]; ring)
  obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope (w.f-u.f) d hx.2 (w.cont.sub u.cont).continuousOn hd
  rw [Pi.sub_apply,Pi.sub_apply,w.rest,u.rest,eq_div_iff (sub_pos.mpr hx.2).ne'] at he
  have hv : 0 ≤ d y := mul_nonneg (ha _ hy) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  linarith only [he,mul_nonneg hv (sub_pos.mpr hx.2).le]

end Shadow

structure Signs (a c : ℝ → ℝ) (A : ℝ) : Prop where
  before : ∀ x ∈ Ioc 0 A, 0 ≤ c x → ∀ y ∈ Ioo 0 x, 0 ≤ a y ∧ 0 ≤ c y
  after : ∀ x ∈ Ioo 0 A, c x = 0 → ∀ y ∈ Ioo x A, 0 ≤ a y

theorem Signs.negative {c : ℝ → ℝ} (h : ∀ x ∈ Ioc 0 A, c x < 0) : Signs a c A :=
  ⟨fun _ hx he => ((h _ hx).not_ge he).elim,fun _ hx he => ((h _ (Ioo_subset_Ioc_self hx)).ne he).elim⟩

theorem Signs.realize {c : ℝ → ℝ} {H : ℝ} (s : Signs a c A) (hp : h ∈ Icc 0 A)
    (he : 0 < E) (ht : 0 < H) (u : Shadow (-a) c h E) (v : Shadow a c h H)
    (ha : ∀ x ∈ Icc 0 h, ContinuousAt a x) (hc : ∀ x ∈ Icc 0 h, ContinuousAt c x) :
    ∃ w : Swing a c E H, w.h = h := by
  have hpos : 0 < h := by
    refine hp.1.lt_of_ne ?_
    rintro rfl
    exact he.ne' (u.start.symm.trans u.rest)
  have hturn : c h < 0 := by
    by_contra! hn
    exact ht.not_ge ((v.initial ⟨hpos,le_rfl⟩ (s.before _ ⟨hpos,hp.2⟩ hn)).trans_eq v.rest)
  have hv (x : ℝ) (hx : x ∈ Ico 0 h) : 0 < v.f x := by
    rcases hx.1.eq_or_lt with rfl | hh
    · rwa [v.start]
    refine (v.nonneg x).lt_of_ne ?_
    intro hz
    have h₁ := v.singular ⟨hh,hx.2⟩ hz.symm
    exact ht.not_ge ((v.initial ⟨hh,hx.2.le⟩ (s.before _ ⟨hh,hx.2.le.trans hp.2⟩ h₁.ge)).trans_eq hz.symm)
  have hu (x : ℝ) (hx : x ∈ Ico 0 h) : 0 < u.f x := by
    rcases hx.1.eq_or_lt with rfl | hh
    · rwa [u.start]
    refine (u.nonneg x).lt_of_ne ?_
    intro hz
    have h₁ := u.singular ⟨hh,hx.2⟩ hz.symm
    have h₂ := s.after _ ⟨hh,hx.2.trans_le hp.2⟩ h₁
    exact (hv _ hx).not_ge ((v.loss u ⟨hh,hx.2⟩ (fun _ hy => h₂ _ (Ioo_subset_Ioo_right hp.2 hy))).trans_eq hz.symm)
  exact ⟨⟨h,hpos,ha,hc,hturn,⟨u.f,u.cont.continuousOn,hu,u.rest,u.law⟩,
    ⟨v.f,v.cont.continuousOn,hv,v.rest,v.law⟩,u.start,v.start⟩,rfl⟩

end
end FourCycles.Shooting
