module

public import FourCycles.QuarterContinuation

@[expose] public section

/-!
# The short common fit in turn coordinates

Write the increments of slope and curvature as t⁴a and t²b.
After this substitution the matching equations, divided by t⁷
and t⁸ respectively, are regular at zero. Inverting these
equations also determines the order-nine response gap.
-/

namespace FourCycles.Quarter

open Set Filter
open scoped Topology

noncomputable section

/-- Coefficients of the three readings at rest. The parameter ζ
is the normalized third force derivative. -/
structure Jet where
  n : ℕ
  c : ℝ
  d : ℝ
  dL : ℝ
  r : ℝ
  rL : ℝ
  rLL : ℝ
  rη : ℝ
  sζ : ℝ

namespace Jet

def z : Jet := ⟨1,1/6,-1/360,1/180,1/15120,-1/3780,1/5040,-1/3360,1/96768⟩
def T : Jet := ⟨2,2/3,19/540,-4/45,277/544320,-13/5670,1/378,1/630,-1/30240⟩
def G : Jet := ⟨3,-4/9,2/135,-8/45,257/85050,-358/14175,191/4725,-1/105,1/9072⟩

def shape (j : Jet) (u : Data) := j.d + j.dL*u.2.1 +
  u.1^2 * (j.r+j.rL*u.2.1+j.rLL*u.2.1^2+j.rη*u.2.2)
def value (j : Jet) (u : Data) (v : ℝ) := u.1^j.n * (j.c + u.1^2 * (j.shape u + u.1^4 * v))

/-- An extension to a neighborhood of zero in all three variables.
Equality with the physical model is needed only at positive times. -/
structure Expansion (j : Jet) (f : Data → ℝ) (k : Plane) where
  R : Data → ℝ
  smooth : ContDiffAt ℝ 1 R (0,k)
  near : ∀ᶠ u in 𝓝 (0,k), 0 < u.1 → f u = j.value u (R u)

/-- Expansion of the measured response at one turn. -/
structure Measured {j : Jet} {f : Data → ℝ} {k : Plane}
    (F : j.Expansion f k) (g : ℝ → ℝ) (ζ : ℝ) where
  W : ℝ → ℝ
  smooth : ContDiffAt ℝ 1 W 0
  excess : W 0 = F.R (0,k) + j.sζ * ζ
  near : ∀ᶠ t in 𝓝[>] 0, g t = j.value (t,k) (W t)

def change (k : Plane) (u : Data) : Data :=
  (u.1,k.1+u.1^4*u.2.1,k.2+u.1^2*u.2.2)

theorem change_smooth (k : Plane) : ContDiff ℝ 1 (change k) := by unfold change; fun_prop
@[simp] theorem change_zero (k x : Plane) : change k (0,x) = (0,k) := by simp [change]

variable {j : Jet} {f : Data → ℝ} {g : ℝ → ℝ} {k : Plane} {ζ : ℝ}

namespace Measured
variable {F : j.Expansion f k} (A : Measured F g ζ)

def gap (u : Data) := A.W u.1 - F.R (change k u) - j.dL*u.2.1 - j.rη*u.2.2 -
  u.1^2*u.2.1*(j.rL + j.rLL*(2*k.1 + u.1^4*u.2.1))

theorem at_zero (x : Plane) : A.gap (0,x) = j.sζ*ζ - j.dL*x.1 - j.rη*x.2 := by
  simp [gap,A.excess]

theorem regular (x : Plane) : ContDiffAt ℝ 1 A.gap (0,x) := by
  have hs : ContDiffAt ℝ 1 (fun u : Data => A.W u.1) (0,x) :=
    A.smooth.comp (0,x) contDiffAt_fst
  have ht := F.smooth
  rw [←change_zero k x] at ht
  have hf := ht.comp (0,x) (change_smooth k).contDiffAt
  unfold gap
  exact ((((hs.sub hf).sub (contDiffAt_const.mul contDiffAt_snd.fst)).sub
    (contDiffAt_const.mul contDiffAt_snd.snd)).sub (by fun_prop))

theorem actual {a : ℝ → Plane} (ha : ContinuousAt a 0) :
    ∀ᶠ t in 𝓝[>] 0, g t - f (change k (t,a t)) = t^(j.n+6) * A.gap (t,a t) := by
  have hv : Tendsto (fun t => change k (t,a t)) (𝓝 0) (𝓝 (0,k)) := by
    rw [←change_zero k (a 0)]
    exact (change_smooth k).continuous.continuousAt.tendsto.comp (continuousAt_id.prodMk ha)
  filter_upwards [self_mem_nhdsWithin,A.near,(hv.eventually F.near).filter_mono nhdsWithin_le_nhds]
    with t ht hg hf
  rw [hg,hf ht, pow_add]
  simp only [gap,shape,value,change]
  ring

theorem linear (x h : Plane) : fderiv ℝ A.gap (0,x) (0,h) = -j.dL*h.1 - j.rη*h.2 := by
  let l := fun s : ℝ => x + s • h
  have hs : HasDerivAt l h 0 := by
    simpa [l] using ((hasDerivAt_id' (0:ℝ)).smul_const h).const_add x
  have h₁ : HasDerivAt (fun s => A.gap (0,l s)) (fderiv ℝ A.gap (0,x) (0,h)) 0 :=
    ((A.regular x).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0
      ((hasDerivAt_const 0 (0:ℝ)).prodMk hs) (by simp [l])
  simp only [A.at_zero] at h₁
  have hx : HasDerivAt (fun s => (l s).1) h.1 0 := hs.fst
  have hy : HasDerivAt (fun s => (l s).2) h.2 0 := hs.snd
  have h₂ := (((hx.const_mul j.dL).const_sub (j.sζ*ζ)).sub (hy.const_mul j.rη))
  simpa only [neg_mul] using h₁.unique h₂

end Measured
end Jet

namespace Models

variable {m : Models} {M τ : ℝ → ℝ} {E : ℝ} {v : Response.Traversal M τ E} {k : Plane}

structure Germs (m : Models) (k : Plane) where
  near : ∀ᶠ u in 𝓝 (0,k), 0 < u.1 → u ∈ strict → u ∈ m.domain
  z : Jet.z.Expansion m.z k
  T : Jet.T.Expansion m.T k
  G : Jet.G.Expansion m.G k

structure Tested (q : Germs m k) (v : Response.Traversal M τ E) (ζ : ℝ) where
  z : Jet.Measured q.z v.z ζ
  T : Jet.Measured q.T v.T ζ
  G : Jet.Measured q.G v.G ζ

namespace Tested

variable {q : Germs m k} {ζ : ℝ} (w : Tested q v ζ)

def step (ζ : ℝ) : Plane := (-ζ/2688,-ζ/24)

def readings (u : Data) : Data := (u.1,w.z.gap u,w.T.gap u)

theorem initial : w.readings (0,step ζ) = 0 ∧ w.G.gap (0,step ζ) = -ζ/2835 := by
  rw [readings,w.z.at_zero,w.T.at_zero,w.G.at_zero]
  dsimp only [step,Jet.z,Jet.T,Jet.G]
  constructor
  · ext <;> simp only [Prod.fst_zero,Prod.snd_zero] <;> ring
  · ring

theorem smooth (x : Plane) : ContDiffAt ℝ 1 w.readings (0,x) :=
  contDiffAt_fst.prodMk ((w.z.regular x).prodMk (w.T.regular x))

theorem inverse (x : Plane) : (fderiv ℝ w.readings (0,x)).ker = ⊥ := by
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨t,b⟩ he
  have h₁ := ((w.z.regular x).differentiableAt (by norm_num)).hasFDerivAt
  have h₂ := ((w.T.regular x).differentiableAt (by norm_num)).hasFDerivAt
  have hh := (hasFDerivAt_fst (𝕜 := ℝ) (p := ((0:ℝ),x))).prodMk (h₁.prodMk h₂)
  change fderiv ℝ w.readings (0,x) (t,b) = 0 at he
  change HasFDerivAt w.readings _ _ at hh
  rw [hh.fderiv] at he
  have ht : t = 0 := congrArg Prod.fst he
  subst t
  have hz : fderiv ℝ w.z.gap (0,x) (0,b) = 0 := congrArg (fun u : Data => u.2.1) he
  have hT : fderiv ℝ w.T.gap (0,x) (0,b) = 0 := congrArg (fun u : Data => u.2.2) he
  rw [w.z.linear] at hz
  rw [w.T.linear] at hT
  dsimp only [Jet.z,Jet.T] at hz hT
  have hb : b = 0 := Prod.ext (by change b.1 = 0; linarith) (by change b.2 = 0; linarith)
  rw [hb]
  rfl

theorem parameters : ∃ a : ℝ → Plane, ContDiffAt ℝ 1 a 0 ∧ a 0 = step ζ ∧
    ∀ᶠ t in 𝓝 0, w.z.gap (t,a t) = 0 ∧ w.T.gap (t,a t) = 0 := by
  let x : Data := (0,step ζ)
  let L := fderiv ℝ w.readings x
  have hi : L.ker = ⊥ := w.inverse _
  have hs : L.range = ⊤ :=
    LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hi))
  let e : Data ≃L[ℝ] Data := ContinuousLinearEquiv.ofBijective L hi hs
  have hd := w.smooth (step ζ)
  have hh : HasFDerivAt w.readings (e : Data →L[ℝ] Data) x :=
    (hd.differentiableAt (by norm_num)).hasFDerivAt
  have hn : (1 : WithTop ℕ∞) ≠ 0 := by norm_num
  let f := hd.localInverse hh hn
  have hf := hd.hasStrictFDerivAt' hh hn
  have hz : f 0 = x := by rw [←w.initial.1]; exact hd.localInverse_apply_image hh hn
  have hc : ContDiffAt ℝ 1 f (0,0) := by
    change ContDiffAt ℝ 1 f 0
    rw [←w.initial.1]
    exact hd.to_localInverse hh hn
  let r : ℝ → Data := fun t => (t,0)
  have hr : ContDiff ℝ 1 r := contDiff_id.prodMk contDiff_const
  have hp : ∀ᶠ u in 𝓝 (r 0), w.readings (f u) = u := by
    change ∀ᶠ u in 𝓝 0, w.readings (f u) = u
    rw [←w.initial.1]
    exact hf.eventually_right_inverse
  refine ⟨fun t => (f (r t)).2,(hc.comp (0:ℝ) hr.contDiffAt).snd,congrArg Prod.snd hz,?_⟩
  filter_upwards [(hr.continuous.tendsto 0).eventually hp] with t ht
  have ht' := congrArg Prod.fst ht
  have h₀ : (t,(f (r t)).2) = f (r t) := Prod.ext ht'.symm rfl
  rw [h₀]
  exact ⟨congrArg (fun u : Data => u.2.1) ht,congrArg (fun u : Data => u.2.2) ht⟩

include w in
theorem short {σ : ℝ} (hc : 0 < k.2) (hl : k.1 ≤ 1/4) (hb : k.1 = 1/4 → 0 < ζ)
    (hsgn : 0 < σ * (-ζ/2835)) : Nonempty (Short m v σ) := by
  obtain ⟨a,ha,h₀,hgap⟩ := w.parameters
  let b := fun t => Jet.change k (t,a t)
  have ha' := ha.continuousAt
  have hpair : Tendsto (fun t => (t,a t)) (𝓝 0) (𝓝 (0,step ζ)) := by
    rw [←h₀]
    exact continuousAt_id.prodMk ha'
  have hd : Tendsto b (𝓝 0) (𝓝 (0,k)) := by
    rw [←Jet.change_zero k (step ζ)]
    exact (Jet.change_smooth k).continuous.continuousAt.tendsto.comp hpair
  have hu : ∀ᶠ t in 𝓝 0, 0 < (b t).2.2 := ((continuous_snd.snd.tendsto (0,k)).comp hd).eventually (lt_mem_nhds hc)
  have hv : ∀ᶠ t in 𝓝[>] 0, (b t).2.1 < 1/4 := by
    rcases hl.lt_or_eq with h | h
    · exact (((continuous_snd.fst.tendsto (0,k)).comp hd).eventually (gt_mem_nhds h)).filter_mono nhdsWithin_le_nhds
    have hn : (a 0).1 < 0 := by rw [h₀]; dsimp [step]; linarith [hb h]
    filter_upwards [self_mem_nhdsWithin,(ha'.fst.eventually (gt_mem_nhds hn)).filter_mono
      nhdsWithin_le_nhds] with t ht hs
    exact (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg (pow_pos ht 4) hs)).trans_le hl
  refine ⟨⟨ζ,hsgn,b,?_,?_⟩⟩
  · filter_upwards [self_mem_nhdsWithin,hu.filter_mono nhdsWithin_le_nhds,hv,
      (hd.eventually q.near).filter_mono nhdsWithin_le_nhds,hgap.filter_mono nhdsWithin_le_nhds,
      w.z.actual ha',w.T.actual ha'] with t ht hu hv hq hz he hf
    rw [hz.1,mul_zero] at he
    rw [hz.2,mul_zero] at hf
    exact ⟨⟨hq ht ⟨hv,hu⟩,hv,hu⟩, Prod.ext rfl (Prod.ext (sub_eq_zero.mp he).symm
      (sub_eq_zero.mp hf).symm)⟩
  · have h := (w.G.regular (step ζ)).continuousAt.tendsto.comp hpair
    rw [w.initial.2] at h
    apply (h.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin,w.G.actual ha'] with t ht he
    change w.G.gap (t,a t) = (v.G t - m.G (Jet.change k (t,a t))) / t^9
    rw [he]
    exact (mul_div_cancel_left₀ _ (pow_ne_zero 9 (show 0 < t from ht).ne')).symm

end Tested
end Models

namespace Jet.Expansion

variable {j : Jet} {f : Data → ℝ} {k : Plane} (F : j.Expansion f k)

def D (u v : Data) := j.dL * v.2.1 + u.1^2 *
  ((j.rL + 2*j.rLL*u.2.1)*v.2.1 + j.rη*v.2.2 + u.1^2*fderiv ℝ F.R u v)

theorem differential (v : Data) (hv : v.1 = 0) :
    ∀ᶠ u in 𝓝 (0,k), 0 < u.1 → fderiv ℝ f u v = u.1^(j.n+2) * F.D u v := by
  filter_upwards [F.near.eventually_nhds,F.smooth.eventually (by simp)] with u he hc hu
  have hh : f =ᶠ[𝓝 u] fun w => j.value w (F.R w) := by
    filter_upwards [he,(continuous_fst.tendsto u).eventually (lt_mem_nhds hu)] with w he hw
    exact he hw
  have h₀ := hasFDerivAt_fst (𝕜 := ℝ) (p := u)
  have h₁ := (hasFDerivAt_snd (𝕜 := ℝ) (p := u)).fst
  have h₂ := (hasFDerivAt_snd (𝕜 := ℝ) (p := u)).snd
  have h₃ := (hc.differentiableAt (by norm_num)).hasFDerivAt
  have hr := (((h₁.const_mul j.rL).const_add j.r).add ((h₁.pow 2).const_mul j.rLL)).add (h₂.const_mul j.rη)
  have hs := ((h₁.const_mul j.dL).const_add j.d).add ((h₀.pow 2).mul hr)
  have h := (h₀.pow j.n).mul (((h₀.pow 2).mul (hs.add ((h₀.pow 4).mul h₃))).const_add j.c)
  rw [(h.congr_of_eventuallyEq hh).fderiv]
  simp [hv,D,pow_add]
  ring

include F in
theorem limits : Tendsto (fun t => fderiv ℝ f (t,k) e₁ / t^(j.n+2)) (𝓝[>] 0) (𝓝 j.dL) ∧
    Tendsto (fun t => fderiv ℝ f (t,k) e₂ / t^(j.n+4)) (𝓝[>] 0) (𝓝 j.rη) := by
  have ht : Continuous (fun t : ℝ => (t,k)) := continuous_id.prodMk continuous_const
  have hf (v : Data) : ContinuousAt (fun t => fderiv ℝ F.R (t,k) v) 0 :=
    ((F.smooth.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const).comp_of_eq
      ht.continuousAt rfl
  constructor
  · have hc : ContinuousAt (fun t => F.D (t,k) e₁) 0 := by
      unfold D
      fun_prop
    have hv := hc.tendsto
    rw [show F.D (0,k) e₁ = j.dL by simp [D,e₁]] at hv
    apply (hv.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin,
      ((ht.tendsto 0).eventually (F.differential e₁ rfl)).filter_mono nhdsWithin_le_nhds] with t hp he
    rw [he hp,mul_div_cancel_left₀ _ (pow_ne_zero _ (show 0 < t from hp).ne')]
  · have hc : ContinuousAt (fun t => j.rη + t^2 * fderiv ℝ F.R (t,k) e₂) 0 :=
      continuousAt_const.add ((continuousAt_id.pow 2).mul (hf e₂))
    have hv := hc.tendsto
    simp only [zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero] at hv
    apply (hv.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin,
      ((ht.tendsto 0).eventually (F.differential e₂ rfl)).filter_mono nhdsWithin_le_nhds] with t hp he
    rw [he hp,eq_div_iff (pow_ne_zero _ (show 0 < t from hp).ne')]
    simp only [D,e₂,pow_add]
    ring

end Jet.Expansion

namespace Models.Germs

variable {m : Models} {k : Plane} (q : m.Germs k)

include q

theorem Jlim : Tendsto (fun t => m.J (t,k) / t^9) (𝓝[>] 0) (𝓝 (-(1/56700))) := by
  have h := (q.z.limits.1.mul q.T.limits.2).sub (q.z.limits.2.mul q.T.limits.1)
  norm_num [Jet.z,Jet.T] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  unfold J
  have hn := (show 0 < t from ht).ne'
  field_simp

theorem Jzlim : Tendsto (fun t => m.Jz (t,k) / t^11) (𝓝[>] 0) (𝓝 (-(16/14175))) := by
  have h := (q.G.limits.1.mul q.T.limits.2).sub (q.G.limits.2.mul q.T.limits.1)
  norm_num [Jet.G,Jet.T] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  unfold Jz
  have hn := (show 0 < t from ht).ne'
  field_simp

theorem short : Tendsto (fun t => m.Jz (t,k) / m.J (t,k) / t^2) (𝓝[>] 0) (𝓝 64) := by
  have h := q.Jzlim.div q.Jlim (by norm_num)
  norm_num at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hn := (show 0 < t from ht).ne'
  simp only [Pi.div_apply]
  by_cases hj : m.J (t,k) = 0
  · simp [hj]
  field_simp

end Models.Germs

end
end FourCycles.Quarter
