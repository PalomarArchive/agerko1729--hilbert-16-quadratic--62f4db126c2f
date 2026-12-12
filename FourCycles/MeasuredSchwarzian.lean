module

public import FourCycles.MeasuredVariation

@[expose] public section

/-!
# Analytic parity of the two kinetic responses

At an ordinary turn the fixed-height energy derivatives may be
singular. We multiply the logarithmic derivative by the signed
root and the Schwarzian by its cube. The formulas below extend
both products analytically, on the two sides at once.
-/

namespace FourCycles.Response

open Set Filter Flight
open scoped Topology ContDiff

noncomputable section

namespace Row

variable {Y U V τ : Family} {q : Plane}

def project (τ : Family) (q : Plane) : Plane := (q.1,τ q)

/-- Numerator of the energy derivative at fixed height. -/
def N (Y U : Family) (q : Plane) := DX Y q * D U q - D Y q * DX U q

def L (Y U : Family) (q : Plane) := N Y U q / U q

def H (Y U : Family) (q : Plane) :=
  (DX Y q * N Y (N Y U) q - N Y U q * N Y (DX Y) q) / U q - 3/2 * DX Y q * L Y U q ^ 2

theorem smooth_N (hy : ContDiffAt ℝ ω Y q) (hu : ContDiffAt ℝ ω U q) :
    ContDiffAt ℝ ω (N Y U) q :=
  ((smooth_DX hy).mul (smooth_D hu)).sub ((smooth_D hy).mul (smooth_DX hu))

theorem smooth_L (hy : ContDiffAt ℝ ω Y q) (hu : ContDiffAt ℝ ω U q) (hn : U q ≠ 0) :
    ContDiffAt ℝ ω (L Y U) q := (smooth_N hy hu).div hu hn

theorem smooth_H (hy : ContDiffAt ℝ ω Y q) (hu : ContDiffAt ℝ ω U q) (hn : U q ≠ 0) :
    ContDiffAt ℝ ω (H Y U) q :=
  ((((smooth_DX hy).mul (smooth_N hy (smooth_N hy hu))).sub
    ((smooth_N hy hu).mul (smooth_N hy (smooth_DX hy)))).div hu hn).sub
    ((contDiffAt_const.mul (smooth_DX hy)).mul ((smooth_L hy hu hn).pow 2))

structure Crossing (Y τ : Family) (q : Plane) : Prop where
  pos : ContDiffAt ℝ ω Y (project τ q)
  time : ContDiffAt ℝ ω τ q
  reg : DX Y (project τ q) ≠ 0
  hits : ∀ᶠ w in 𝓝 q, Y (w.1,τ w) = w.2

namespace Crossing
variable (h : Crossing Y τ q)
include h

theorem smooth : ContDiffAt ℝ ω (project τ) q := contDiffAt_fst.prodMk h.time

theorem nearby : ∀ᶠ w in 𝓝 q, Crossing Y τ w := by
  have hc := h.smooth.continuousAt
  filter_upwards [hc.eventually (h.pos.eventually (by simp)),h.time.eventually (by simp),
    hc.eventually ((smooth_DX h.pos).continuousAt.eventually_ne h.reg),h.hits.eventually_nhds]
    with _ ha hb hc hd
  exact ⟨ha,hb,hc,hd⟩

theorem rate (hu : ContDiffAt ℝ ω U (project τ q)) :
    D (U ∘ project τ) q = N Y U (project τ q) / DX Y (project τ q) := by
  have hd := (row_rates h.pos hu h.time h.hits (div_mul_cancel₀ (DX U (project τ q)) h.reg).symm).2
  change D (U ∘ project τ) q =
    D U (project τ q) - DX U (project τ q) / DX Y (project τ q) * D Y (project τ q) at hd
  rw [hd,N]
  field_simp [h.reg]

theorem second (hu : ContDiffAt ℝ ω U (project τ q)) :
    D (D (U ∘ project τ)) q =
      (DX Y (project τ q) * N Y (N Y U) (project τ q) - N Y U (project τ q) * N Y (DX Y) (project τ q)) /
        (DX Y (project τ q))^3 := by
  let A := N Y U ∘ project τ
  let B := DX Y ∘ project τ
  have hh : D (U ∘ project τ) =ᶠ[𝓝 q] A / B := by
    filter_upwards [h.nearby,h.smooth.continuousAt.eventually (hu.eventually (by simp))] with w hw hu
    exact hw.rate hu
  have hA := smooth_N h.pos hu
  have hB := smooth_DX h.pos
  have hx : ContDiffAt ℝ ω A q := hA.comp _ h.smooth
  have hy : ContDiffAt ℝ ω B q := hB.comp _ h.smooth
  have h₀ := (derivative_D hx).div (derivative_D hy) h.reg
  have hv := (derivative_D (smooth_D (hu.comp q h.smooth))).unique
    (h₀.congr_of_eventuallyEq ((continuousAt_id.prodMk continuousAt_const).eventually hh))
  rw [hv,h.rate hA,h.rate hB]
  simp only [A,B,Function.comp_apply]
  field_simp [h.reg]

theorem response {f : Family} (hu : ContDiffAt ℝ ω U (project τ q))
    (hn : U (project τ q) ≠ 0) (he : D f =ᶠ[𝓝 q] U ∘ project τ) :
    A f q = L Y U (project τ q) / DX Y (project τ q) ∧
    S f q = H Y U (project τ q) / DX Y (project τ q)^3 := by
  have h₀ : D f q = U (project τ q) := he.eq_of_nhds
  have h₁ : D (D f) =ᶠ[𝓝 q] D (U ∘ project τ) :=
    he.eventually_nhds.mono fun u he => congrArg (fun d : Plane →L[ℝ] ℝ => d (1,0))
      (show D f =ᶠ[𝓝 u] U ∘ project τ from he).fderiv_eq
  have h₂ : D (D (D f)) q = D (D (U ∘ project τ)) q :=
    congrArg (fun d : Plane →L[ℝ] ℝ => d (1,0)) h₁.fderiv_eq
  have ha : A f q = L Y U (project τ q) / DX Y (project τ q) := by
    rw [A,h₁.eq_of_nhds,h₀,h.rate hu,L]
    ring
  refine ⟨ha,?_⟩
  rw [S,ha,h₂,h₀,h.second hu,H]
  field_simp [h.reg]

end Crossing

variable {E x ε : ℝ} {a b t : ℝ → ℝ}

theorem response (h : Kinetic Y V a b (E,t x)) (hy : Y (E,t x) = x) (hd : DX Y (E,t x) ≠ 0)
    (ht : ContinuousAt t x) (ha : ContDiffAt ℝ ω a x) (hb : ContDiffAt ℝ ω b x)
    (he : ε^2 = 1) (hv : 0 < ε*V (E,t x)) (hu : column Y V a b (E,t x) ≠ 0) :
    A (atRow Y V t) (E,x) = L Y (column Y V a b) (E,t x) / DX Y (E,t x) ∧
    S (atRow Y V t) (E,x) = H Y (column Y V a b) (E,t x) / DX Y (E,t x)^3 := by
  obtain ⟨hc, hh, _⟩ := crossing_smooth h.position hy hd ht
  have hz : project (crossing Y t) (E,x) = (E,t x) := by rw [project,crossing_eq hy]
  have hr : Crossing Y (crossing Y t) (E,x) := ⟨hz.symm ▸ h.position,hc,hz.symm ▸ hd,hh⟩
  have hs := Traversal.smooth_column h (by rwa [hy]) (by rwa [hy])
  have hj := hr.response (U := column Y V a b) (hz.symm ▸ hs) (hz.symm ▸ hu) (h.germ hy hd ht he hv).2
  rwa [hz] at hj

end Row

namespace Traversal.Continuation

variable {M τ : ℝ → ℝ} {E : ℝ} {v : Traversal M τ E} (c : v.Continuation)

def label (v : Traversal M τ E) := column v.Y v.V v.a v.b

def L (w : ℝ) := Row.L v.Y (label v) (E,c.s w) * (-deriv c.s w / 2)
def H (w : ℝ) := Row.H v.Y (label v) (E,c.s w) * (-deriv c.s w / 2)^3

theorem smooth_point : ContDiffAt ℝ ω (fun w => (E,c.s w)) 0 := contDiffAt_const.prodMk c.smooth

theorem smooth_Y : ContDiffAt ℝ ω v.Y (E,c.s 0) := by
  rw [c.start]
  exact (v.ko _ (right_mem_Icc.mpr v.pos.le)).position

theorem smooth_products : ContDiffAt ℝ ω c.L 0 ∧ ContDiffAt ℝ ω c.H 0 := by
  have hh := right_mem_Icc.mpr v.pos.le
  have hd : ContDiffAt ℝ ω (fun w => -deriv c.s w / 2) 0 :=
    ((c.smooth.derivWithin le_top).neg.div_const 2)
  have hf : ContDiffAt ℝ ω (label v) (E,c.s 0) := by rw [c.start]; exact v.smooth_out hh
  have hn : label v (E,c.s 0) ≠ 0 := by rw [c.start]; exact (v.labels hh).1.ne'
  have h₁ := Row.smooth_L c.smooth_Y hf hn
  have h₂ := Row.smooth_H c.smooth_Y hf hn
  exact ⟨(h₁.comp (f := fun w => (E,c.s w)) 0 c.smooth_point).mul hd,
    (h₂.comp (f := fun w => (E,c.s w)) 0 c.smooth_point).mul (hd.pow 3)⟩

theorem position : (fun w => v.Y (E,c.s w)) =ᶠ[𝓝 0] v.offset := by
  apply Turn.extend (c.smooth_Y.comp (0:ℝ) c.smooth_point) (by unfold offset; fun_prop)
  filter_upwards [v.offset_near,c.times] with w hw hs
  change v.Y (E,c.s w) = _
  rw [←hs.1]
  exact v.yo _ (Ioo_subset_Icc_self hw)

/-- The apparent division by the vanishing physical height rate
cancels on multiplying by the signed root. -/
theorem cancel : ∀ᶠ w in 𝓝 0, DX v.Y (E,c.s w) * (-deriv c.s w/2) = w := by
  filter_upwards [c.smooth.eventually (by simp),c.smooth_point.continuousAt.eventually
    (c.smooth_Y.eventually (by simp)),c.position.eventually_nhds] with w hs hy he
  have h := (derivative_DX hy).comp w (hs.differentiableAt (by simp)).hasDerivAt
  have hd := h.unique ((v.offset_deriv w).congr_of_eventuallyEq he)
  linarith only [hd]

theorem row {x w ε : ℝ} {s : ℝ → ℝ} (hx : x ∈ Ico 0 v.h)
    (hs : Kinetic v.Y v.V v.a v.b (E,s x)) (hy : v.Y (E,s x) = x) (ht : ContinuousAt s x)
    (he : ε^2 = 1) (hv : 0 < ε*v.V (E,s x)) (hd : DX v.Y (E,s x) ≠ 0)
    (hu : label v (E,s x) ≠ 0) (hw : c.s w = s x)
    (hc : DX v.Y (E,c.s w) * (-deriv c.s w/2) = w) :
    w * A (atRow v.Y v.V s) (E,x) = c.L w ∧ w^3 * S (atRow v.Y v.V s) (E,x) = c.H w := by
  have hh := Ico_subset_Icc_self hx
  have hr := Row.response hs hy hd ht (v.ca _ hh) (v.cb _ hh) he hv hu
  rw [hw] at hc
  have h₀ : -deriv c.s w / 2 = w / DX v.Y (E,s x) := by
    rw [eq_div_iff hd,mul_comm]; exact hc
  rw [hr.1,hr.2,L,H,hw,h₀,label]
  constructor <;> ring

def weight (w : ℝ) := (c.q.p w^2-c.q.p (-w)^2) / Real.sqrt (c.q.u w*c.q.u (-w))
def first (w : ℝ) := w * (c.L w+c.L (-w)) * c.weight w
def second (w : ℝ) := w * (c.H w+c.H (-w)) * c.weight w^2

theorem weight_regular : ContDiffAt ℝ ω c.weight 0 := by
  have hu : 0 < c.q.u 0 * c.q.u (-0) := by rw [neg_zero]; exact mul_pos c.q.u_pos c.q.u_pos
  exact ((c.q.speed.pow 2).sub ((Profile.reflected c.q.speed).pow 2)).div
    ((c.q.label.mul (Profile.reflected c.q.label)).sqrt hu.ne') (Real.sqrt_pos.mpr hu).ne'

theorem smooth_first : ContDiffAt ℝ ω c.first 0 :=
  (contDiffAt_id.mul (c.smooth_products.1.add (Profile.reflected c.smooth_products.1))).mul c.weight_regular

theorem smooth_second : ContDiffAt ℝ ω c.second 0 :=
  (contDiffAt_id.mul (c.smooth_products.2.add (Profile.reflected c.smooth_products.2))).mul
    (c.weight_regular.pow 2)

theorem weight_odd (w : ℝ) : c.weight (-w) = - c.weight w := by
  rw [weight,weight,neg_neg,mul_comm (c.q.u (-w))]
  ring

theorem parity (w : ℝ) : c.first (-w) = c.first w ∧ c.second (-w) = -c.second w := by
  simp only [first,second,c.weight_odd,neg_neg]
  constructor <;> ring

private theorem scale_eq {f g : Family} {a b : ℝ → ℝ} {x : Plane} (h : Branches f g a b x) :
    scale f g x = (speed f x ^ 2 - speed g x ^ 2) / Real.sqrt (D f x * D g x) := by
  have hm := Real.sqrt_pos.mpr (mul_pos h.df h.dg)
  have hn := Real.exp_pos (remaining f g x / 2)
  have hh : (Real.exp (remaining f g x / 2)*Real.sqrt (D f x * D g x))^2 = (D f x)^2 := by
    rw [mul_pow,pow_two (Real.exp _),←Real.exp_add,add_halves,h.exponential,
      Real.sq_sqrt (mul_pos h.df h.dg).le]
    field_simp [h.dg.ne']
  have he : Real.exp (remaining f g x / 2)*Real.sqrt (D f x * D g x) = D f x := by
    nlinarith only [hh,mul_pos hn hm,h.df]
  rw [scale,h.delta,div_eq_div_iff h.df.ne' hm.ne']
  linear_combination (speed f x^2-speed g x^2)*he

theorem actual_responses : ∀ᶠ t in 𝓝[>] 0,
    v.T t = c.first (v.root t) ∧ v.G t = c.second (v.root t) := by
  have hc : ∀ᶠ w in 𝓝 0, DX v.Y (E,c.s (-w)) * (-deriv c.s (-w)/2) = -w := by
    have h : Tendsto (fun w : ℝ => -w) (𝓝 0) (𝓝 0) := by simpa using continuous_neg.tendsto (0:ℝ)
    exact h.eventually c.cancel
  have hr := v.root_lim.mono_right nhdsWithin_le_nhds
  filter_upwards [Ioo_mem_nhdsGT v.duration_pos,c.q.actual,v.root_lim.eventually c.times,
    hr.eventually c.cancel,hr.eventually hc] with t ht ha hs hu hv
  let x := v.X t
  let w := v.root t
  have hx : x ∈ Ico 0 v.h := v.X_regular (Ioo_subset_Ioc_self ht)
  have hh := Ico_subset_Icc_self hx
  rw [(v.root_eq (Ioo_subset_Ioc_self ht)).2] at hs
  have hp := c.row hx (v.ko _ hh) (v.yo _ hh) (v.co _ hh) (ε := 1) (by norm_num)
    (by simpa using (v.vo _ hx).1) (v.vo _ hx).2 (v.labels hh).1.ne' hs.1.symm hu
  have hn := c.row hx (v.kr _ hh) (v.yr _ hh) (v.cr _ hh) (ε := -1) (by norm_num)
    (by simpa using (v.vr _ hx).1) (v.vr _ hx).2 (v.labels hh).2.ne' hs.2.symm hv
  have he : scale v.f v.g (E,x) = w^2 * c.weight w := by
    rw [scale_eq (v.branches hx),(v.left hx).2,(v.right hx).2,ha.2.2.2.2.1,ha.2.2.2.2.2]
    change (v.p t^2 - v.n t^2) / _ = _
    rw [ha.2.2.1,ha.2.2.2.1,weight]
    ring
  change (A v.f (E,x)-A v.g (E,x))*scale v.f v.g (E,x) = c.first w ∧
    (S v.f (E,x)-S v.g (E,x))*scale v.f v.g (E,x)^2 = c.second w
  rw [he,first,second,←hp.1,←hn.1,←hp.2,←hn.2]
  unfold f g
  constructor <;> ring

include c in
theorem signed_root : ∃ r : ℝ → ℝ, r 0 = 0 ∧ ContDiffAt ℝ ω r 0 ∧
    (∀ᶠ t in 𝓝 0, r (-t) = -r t) ∧ r =ᶠ[𝓝[>] 0] v.root := by
  let F := c.q.smooth_d.analyticAt.hasStrictDerivAt
  have hn := c.q.d_pos.ne'
  have he : c.q.d 0 = 0 := by simp [Profile.d,c.q.u_pos.ne']
  let r := F.localInverse c.q.d _ 0 hn
  have hc : ContDiffAt ℝ ω r 0 := by
    rw [←he]
    exact (c.q.smooth_d.analyticAt.analyticAt_localInverse hn).contDiffAt
  have hl : ∀ᶠ w in 𝓝 0, r (c.q.d w) = w := F.eventually_left_inverse hn
  have hr : ∀ᶠ w in 𝓝 0, c.q.d (r w) = w := by rw [←he]; exact F.eventually_right_inverse hn
  have h₀ : r 0 = 0 := by simpa only [he] using hl.self_of_nhds
  refine ⟨r,h₀,hc,?_,?_⟩
  · have ht : Tendsto (fun t => -r t) (𝓝 0) (𝓝 0) := by
      simpa only [h₀,neg_zero] using hc.continuousAt.tendsto.neg
    filter_upwards [ht.eventually hl,hr] with w h₁ h₂
    rwa [c.q.odd_d,h₂] at h₁
  · filter_upwards [c.q.actual,(v.root_lim.mono_right nhdsWithin_le_nhds).eventually hl] with t ha hr
    exact (congrArg r ha.2.1).trans hr

end Traversal.Continuation
namespace Traversal

variable {M τ : ℝ → ℝ} {E : ℝ} (v : Traversal M τ E)

/-- Analytic functions in a signed duration. -/
structure AnalyticResponses where
  V : ℝ → ℝ
  X : ℝ → ℝ
  z : ℝ → ℝ
  T : ℝ → ℝ
  G : ℝ → ℝ
  speed : ContDiffAt ℝ ω V 0
  position : ContDiffAt ℝ ω X 0
  ratio : ContDiffAt ℝ ω z 0
  first : ContDiffAt ℝ ω T 0
  second : ContDiffAt ℝ ω G 0
  start : X 0 = v.h ∧ T 0 = 0
  parity : ∀ᶠ t in 𝓝 0, V (-t) = -V t ∧ X (-t) = X t ∧ z (-t) = -z t ∧ T (-t) = T t ∧ G (-t) = -G t
  actual : ∀ᶠ t in 𝓝[>] 0, V t = v.p t + v.n t ∧ X t = v.X t ∧ z t = v.z t ∧ T t = v.T t ∧ G t = v.G t

theorem analyticResponses (c : v.Continuation) : Nonempty v.AnalyticResponses := by
  obtain ⟨r,h₀,hc,hp,ha⟩ := c.signed_root
  have comp {f : ℝ → ℝ} (hf : ContDiffAt ℝ ω f 0) : ContDiffAt ℝ ω (f ∘ r) 0 :=
    (h₀.symm ▸ hf).comp 0 hc
  let V := fun w : ℝ => w * (c.q.p w + c.q.p (-w))
  have hV : ContDiffAt ℝ ω V 0 := contDiffAt_id.mul (c.q.speed.add (Profile.reflected c.q.speed))
  refine ⟨⟨V ∘ r,v.offset ∘ r,c.q.r ∘ r,c.first ∘ r,c.second ∘ r,comp hV,
    comp (by unfold offset;fun_prop),comp c.q.smooth_r,comp c.smooth_first,comp c.smooth_second,?_,?_,?_⟩⟩
  · simp [h₀,Continuation.first,v.offset_zero]
  · filter_upwards [hp] with t ht
    simp only [Function.comp_apply,ht,c.q.odd_r,(c.parity _).1,(c.parity _).2,and_true]
    simp only [V,offset,neg_neg]
    constructor <;> ring
  · filter_upwards [ha,c.q.actual,c.actual_responses,Ioc_mem_nhdsGT v.duration_pos] with t hr hz hT ht
    simp only [Function.comp_apply,hr]
    refine ⟨?_,(v.root_eq ht).2,hz.1.symm,hT.1.symm,hT.2.symm⟩
    rw [hz.2.2.1,hz.2.2.2.1]
    exact mul_add _ _ _

end Traversal

end
end FourCycles.Response
