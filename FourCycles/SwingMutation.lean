module

public import FourCycles.SwingTrial

@[expose] public section

/-!
# First variation with respect to the undivided force

Energy and force parameters have a common moving section term.
Eliminating it gives a determinant, regular through a simple turn.
-/

open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace FourCycles.Shooting
open Response
variable {a b : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {E H c : ℝ}

def turnAt (a b : ℝ → ℝ) (E : ℝ) := sInf {h | ∃ H, ∃ s : Swing a b E H, s.h = h}

theorem Swing.turnAt (z : Swing a b E H) : Shooting.turnAt a b E = z.h := by
  have he : {h | ∃ H, ∃ s : Swing a b E H, s.h = h} = {z.h} := by
    ext x
    constructor
    · rintro ⟨u,v,rfl⟩
      exact le_antisymm (z.size v le_rfl) (v.size z le_rfl)
    rintro rfl
    exact ⟨H,z,rfl⟩
  rw [Shooting.turnAt,he,csInf_singleton]

def heightMap (a : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (q : Plane) := turnAt a (f q.1) q.2

def varOutput (a : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (c E : ℝ) := deriv (fun s => output a (f s) E) c

def φ (f : ℝ → ℝ → ℝ) (c x : ℝ) := -deriv (fun s => f s x) c

theorem φ_eq {x : ℝ} (h : ContDiffAt ℝ ω (Function.uncurry f) (c,x)) :
    φ f c x = -D (Function.uncurry f) (c,x) :=
  congrArg Neg.neg (derivative_D h).deriv

theorem φ_smooth {x : ℝ} (h : ContDiffAt ℝ ω (Function.uncurry f) (c,x)) :
    ContDiffAt ℝ ω (φ f c) x := by
  have hp : ContDiffAt ℝ ω (fun x => (c,x)) x := by fun_prop
  apply ((smooth_D h).neg.comp x hp).congr_of_eventuallyEq
  filter_upwards [hp.continuousAt.eventually (h.eventually (by simp))] with y hy
  exact φ_eq hy

namespace Run
variable {v : Voyage a (f c) E H} (w : Run a f (c,E) v)

def freeze : Run a (fun _ => f c) (0,E) v where
  z q := w.z ((c,q.1.2),q.2)
  launch := by
    have hp : ContinuousAt (fun q : Plane => (c,q.2)) (0,E) := by fun_prop
    exact hp.tendsto.eventually w.launch
  ref := w.ref
  smooth t ht := by
    have hp : ContDiffAt ℝ ω (fun q : Plane × ℝ => ((c,q.1.2),q.2)) ((0,E),t) := by fun_prop
    exact (w.smooth t ht).comp ((0,E),t) hp
  ode t ht := by
    have hp : ContinuousAt (fun q : Plane × ℝ => ((c,q.1.2),q.2)) ((0,E),t) := by fun_prop
    exact hp.tendsto.eventually (w.ode t ht)

theorem Events.height_agrees (u : w.Events) (h : Smooth a f c v.h) :
    heightMap a f =ᶠ[𝓝 (c,E)] u.h := by
  filter_upwards [u.swing h] with q hq
  obtain ⟨z,hz⟩ := hq
  exact z.turnAt.trans hz

end Run

theorem Swing.height_smooth (s : Swing a (f c) E H) (h : Smooth a f c s.h) :
    ContDiffAt ℝ ω (heightMap a f) (c,E) := by
  obtain ⟨v,hv⟩ := s.voyage
  change v.h = s.h at hv
  have hs : Smooth a f c v.h := hv.symm ▸ h
  obtain ⟨w⟩ := Voyage.run (p := (c,E)) (b := f) v hs
  obtain ⟨u⟩ := w.events
  exact u.smoothH.congr_of_eventuallyEq (u.height_agrees w hs)

namespace Force
abbrev Phase := Plane × ℝ

def δ (d : Plane) (u : Phase → ℝ) (q : Phase) := fderiv ℝ u q (d,0)

variable {u g : Phase → ℝ} {q : Phase} (d : Plane)

theorem smooth (h : ContDiffAt ℝ ω u q) : ContDiffAt ℝ ω (δ d u) q :=
  (h.fderiv_right le_top).clm_apply contDiffAt_const

theorem time (h : ContDiffAt ℝ ω u q) :
    HasDerivAt (fun t => u (q.1,t)) (fderiv ℝ u q (0,1)) q.2 :=
  (h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt q.2
    ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' q.2))

theorem mixed (h : ContDiffAt ℝ ω u q)
    (hg : ∀ᶠ r in 𝓝 q, HasDerivAt (fun t => u (r.1,t)) (g r) r.2) :
    HasDerivAt (fun t => δ d u (q.1,t)) (δ d g q) q.2 := by
  have he : g =ᶠ[𝓝 q] fun r => fderiv ℝ u r (0,1) := by
    filter_upwards [hg,h.eventually (by simp)] with r hr hh
    exact hr.unique (time hh)
  have hd := ((h.fderiv_right (m := ω) le_top).differentiableAt (by simp)).hasFDerivAt
  have hf (v w : Phase) : fderiv ℝ (fun r => fderiv ℝ u r v) q w = fderiv ℝ (fderiv ℝ u) q w v := by
    rw [(hd.clm_apply (hasFDerivAt_const (𝕜 := ℝ) v q)).fderiv]
    simp
  have hx : δ d g q = fderiv ℝ (δ d u) q (0,1) := by
    unfold δ
    rw [he.fderiv_eq,hf,hf,(h.isSymmSndFDerivAt le_top).eq]
  rw [hx]
  exact time (smooth d h)

theorem split (L : Plane →L[ℝ] ℝ) (x y : ℝ) : L (x,y) = x*L (1,0)+y*L (0,1) := by
  rw [show (x,y) = x • ((1,0):Plane)+y • ((0,1):Plane) by ext <;> simp,map_add,map_smul,map_smul]
  rfl

/-- Evaluation at a moving section. -/
theorem event {p : Plane} {τ : Plane → ℝ} {b : ℝ}
    (hu : ContDiffAt ℝ ω u (p,τ p)) (ht : ContDiffAt ℝ ω τ p)
    (hb : HasDerivAt (fun t => u (p,t)) b (τ p)) :
    fderiv ℝ (fun r => u (r,τ r)) p d = δ d u (p,τ p)+fderiv ℝ τ p d*b := by
  have he := ((hu.differentiableAt (by simp)).hasFDerivAt.comp p
    ((hasFDerivAt_id p).prodMk (ht.differentiableAt (by simp)).hasFDerivAt)).fderiv
  change fderiv ℝ (fun r => u (r,τ r)) p = _ at he
  rw [he]
  change fderiv ℝ u (p,τ p) (d,fderiv ℝ τ p d) = _
  rw [show (d,fderiv ℝ τ p d) = (d,0)+ fderiv ℝ τ p d • ((0,1) : Phase) by ext <;> simp,
    map_add,map_smul,(time hu).unique hb]
  rfl

end Force

namespace Run
open Force
variable {v : Voyage a (f c) E H} (w : Run a f (c,E) v)

def acc (q : Phase) := f q.1.1 (w.x q)-a (w.x q)*w.n q

def det (d : Plane) (q : Phase) := w.n q*δ d w.n q - w.acc q*δ d w.x q

def J (q : Plane) := w.det (1,0) ((c,q.1),q.2)
def K (q : Plane) := w.det (0,1) ((c,q.1),q.2)
def W (q : Plane) := w.J q/w.K q

structure Regular (q : Phase) : Prop where
  smooth : ContDiffAt ℝ ω w.z q
  drag : ContDiffAt ℝ ω a (w.x q)
  force : ContDiffAt ℝ ω (Function.uncurry f) (q.1.1,w.x q)
  law : ∀ᶠ r in 𝓝 q, HasDerivAt (fun t => w.x (r.1,t)) (w.n r) r.2 ∧
    HasDerivAt (fun t => w.n (r.1,t)) (w.acc r) r.2

theorem regular {x t : ℝ} (hs : Smooth a f c v.h) (hx : x ∈ Icc 0 v.h)
    (ht : t ∈ Icc 0 v.T) (hy : w.x ((c,E),t) = x) : w.Regular ((c,E),t) := by
  refine ⟨w.smooth _ ht,by rw [hy];exact (hs _ hx).1,by rw [hy];exact (hs _ hx).2,?_⟩
  filter_upwards [w.ode _ ht] with q h
  exact ⟨h.fst,h.snd⟩

namespace Regular
variable {w} {q : Phase} (r : w.Regular q)
include r

theorem near : ∀ᶠ p in 𝓝 q, w.Regular p := by
  have hc : ContinuousAt w.x q := r.smooth.fst.continuousAt
  have hp : ContinuousAt (fun p : Phase => (p.1.1,w.x p)) q := continuousAt_fst.fst.prodMk hc
  filter_upwards [r.smooth.eventually (by simp),hc.eventually (r.drag.eventually (by simp)),
    hp.eventually (r.force.eventually (by simp)),r.law.eventually_nhds] with p h h₁ h₂ h₃
  exact ⟨h,h₁,h₂,h₃⟩

theorem acc_smooth : ContDiffAt ℝ ω w.acc q := by
  have hp : ContDiffAt ℝ ω (fun p : Phase => (p.1.1,w.x p)) q := contDiffAt_fst.fst.prodMk r.smooth.fst
  exact (r.force.comp q hp).sub
    ((r.drag.comp q r.smooth.fst).mul r.smooth.snd)

theorem det_smooth (d : Plane) : ContDiffAt ℝ ω (w.det d) q :=
  (r.smooth.snd.mul (Force.smooth d r.smooth.snd)).sub (r.acc_smooth.mul (Force.smooth d r.smooth.fst))

theorem acc_dir (d : Plane) :
    δ d w.acc q = -d.1*φ f q.1.1 (w.x q) +
      (DX (Function.uncurry f) (q.1.1,w.x q) - deriv a (w.x q)*w.n q)*δ d w.x q - a (w.x q)*δ d w.n q := by
  have hy : DifferentiableAt ℝ w.x q := r.smooth.fst.differentiableAt (by simp)
  have hn : DifferentiableAt ℝ w.n q := r.smooth.snd.differentiableAt (by simp)
  have hs : HasFDerivAt (fun p : Phase => p.1.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ Plane ℝ)) q :=
    (hasFDerivAt_fst (𝕜 := ℝ)).comp q hasFDerivAt_fst
  have hf := (r.force.differentiableAt (by simp)).hasFDerivAt.comp q (hs.prodMk hy.hasFDerivAt)
  have ha := (r.drag.differentiableAt (by simp)).hasFDerivAt.comp q hy.hasFDerivAt
  have he := (hf.sub (ha.mul hn.hasFDerivAt)).fderiv
  change fderiv ℝ w.acc q = _ at he
  rw [φ_eq r.force]
  unfold δ
  rw [he]
  change fderiv ℝ (Function.uncurry f) (q.1.1,w.x q) (d.1,fderiv ℝ w.x q (d,0)) -
    (a (w.x q)*fderiv ℝ w.n q (d,0) + w.n q*fderiv ℝ a (w.x q) (fderiv ℝ w.x q (d,0))) = _
  rw [Force.split,fderiv_eq_deriv_mul]
  unfold D DX Flight.variation Flight.rate
  ring

theorem det_rate (d : Plane) : HasDerivAt (fun t => w.det d (q.1,t))
    (-a (w.x q)*w.det d q - w.n q*d.1*φ f q.1.1 (w.x q)) q.2 := by
  obtain ⟨hy,hn⟩ := r.law.self_of_nhds
  have ha := (r.drag.differentiableAt (by simp)).hasDerivAt.comp q.2 hy
  have hf := (derivative_DX r.force).comp q.2 hy
  have hc := hf.sub (ha.mul hn)
  have hd := mixed (u := w.x) d r.smooth.fst (r.law.mono fun _ h => h.1)
  have he := mixed (u := w.n) d r.smooth.snd (r.law.mono fun _ h => h.2)
  rw [r.acc_dir] at he
  refine ((hn.mul he).sub (hc.mul hd)).congr_deriv ?_
  simp only [Function.comp_apply,Pi.sub_apply,Pi.mul_apply,Prod.mk.eta,Function.uncurry_apply_pair,det,acc]
  ring

end Regular

variable {w} {q : Plane}

theorem column_eq (r : w.Regular ((c,q.1),q.2)) :
    column w.freeze.y w.freeze.V a (f c) q = w.K q := by
  have ha : HasDerivAt (fun u : ℝ => ((c,u),q.2)) (((0,1),0):Phase) q.1 :=
    ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)).prodMk (hasDerivAt_const _ _)
  have hp : ContDiffAt ℝ ω (fun x : Plane => ((c,x.1),x.2)) q := by fun_prop
  have hy : ContDiffAt ℝ ω w.freeze.y q := r.smooth.fst.comp (f := fun x : Plane => ((c,x.1),x.2)) q hp
  have hv : ContDiffAt ℝ ω (energy w.freeze.V) q := ((r.smooth.snd.comp q hp).pow 2).div_const 2
  have he := (r.smooth.fst.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq q.1 ha rfl
  have hu := (r.smooth.snd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq q.1 ha rfl
  have hx : D w.freeze.y q = δ (0,1) w.x ((c,q.1),q.2) := (derivative_D hy).unique he
  have hn : D (energy w.freeze.V) q = w.n ((c,q.1),q.2)*δ (0,1) w.n ((c,q.1),q.2) := by
    rw [(derivative_D hv).unique ((hu.pow 2).div_const 2)]
    unfold δ n
    dsimp
    ring
  rw [column,hx,hn]
  rfl

theorem smooth_W (r : w.Regular ((c,q.1),q.2)) (hn : w.K q ≠ 0) : ContDiffAt ℝ ω w.W q := by
  have hp : ContDiffAt ℝ ω (fun x : Plane => ((c,x.1),x.2)) q := by fun_prop
  exact ((r.det_smooth (1,0)).comp q hp).div ((r.det_smooth (0,1)).comp q hp) hn

theorem W_rate (r : w.Regular ((c,q.1),q.2)) (hn : w.K q ≠ 0) :
    DX w.W q = -φ f c (w.freeze.y q)/w.K q * DX w.freeze.y q := by
  have hy : ContDiffAt ℝ ω w.freeze.y q := r.smooth.fst.comp (f := fun x : Plane => ((c,x.1),x.2)) q
    (show ContDiffAt ℝ ω (fun x : Plane => ((c,x.1),x.2)) q by fun_prop)
  have he : DX w.freeze.y q = w.n ((c,q.1),q.2) := (derivative_DX hy).unique r.law.self_of_nhds.1
  rw [he,(derivative_DX (smooth_W r hn)).unique ((r.det_rate (1,0)).div (r.det_rate (0,1)) hn)]
  change ((-a (w.freeze.y q)*w.J q-w.n ((c,q.1),q.2)*1*φ f c (w.freeze.y q))*w.K q-
    w.J q*(-a (w.freeze.y q)*w.K q-w.n ((c,q.1),q.2)*0*φ f c (w.freeze.y q)))/w.K q^2 = _
  field_simp
  ring

/-- Section energy derivative in any coefficient and launch direction. -/
theorem at_event {t m : Plane → ℝ} (r : w.Regular (q,t q))
    (ht : ContDiffAt ℝ ω t q) (hy : ∀ᶠ p in 𝓝 q, w.x (p,t p) = 0)
    (hm : m =ᶠ[𝓝 q] fun p => w.n (p,t p)^2/2) (d : Plane) :
    fderiv ℝ m q d = w.det d (q,t q) := by
  obtain ⟨hx,hv⟩ := r.law.self_of_nhds
  have h₁ := event (u := w.x) d r.smooth.fst ht hx
  have h₂ := event (u := w.n) d r.smooth.snd ht hv
  have hy' : (fun p => w.x (p,t p)) =ᶠ[𝓝 q] fun _ => (0:ℝ) := hy
  rw [hy'.fderiv_eq,fderiv_const_apply,ContinuousLinearMap.zero_apply] at h₁
  have hc : ContDiffAt ℝ ω (fun p => w.n (p,t p)) q :=
    r.smooth.snd.comp (f := fun p => (p,t p)) q (contDiffAt_id.prodMk ht)
  have he := (((hc.differentiableAt (by simp)).hasFDerivAt.pow 2).mul_const (1/2:ℝ)).fderiv
  have hi : (fun p => w.n (p,t p)^2/2) = fun p => w.n (p,t p)^2*(1/2) := by ext p;ring
  rw [hm.fderiv_eq,hi,he]
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul,h₂]
  unfold det
  linear_combination -w.acc (q,t q)*h₁

theorem at_turn (u : w.Events) (hs : Smooth a f c v.h) (d : Plane) :
    -f c v.h * fderiv ℝ (heightMap a f) (c,E) d = w.det d ((c,E),v.c) := by
  have ht := Ioo_subset_Icc_self v.middle
  have hr := w.regular hs (right_mem_Icc.mpr v.height.le) ht
    (show w.x ((c,E),v.c) = v.h from congrArg Prod.fst (w.ref _ ht))
  have hv := u.turn.self_of_nhds
  have hy : w.x ((c,E),v.c) = v.h := congrArg Prod.fst (w.ref _ ht)
  have he := event (u := w.x) d (u.center.symm ▸ hr.smooth.fst) u.hc
    (u.center.symm ▸ hr.law.self_of_nhds.1)
  change fderiv ℝ u.h (c,E) d = _ at he
  rw [hv,mul_zero,add_zero,u.center] at he
  rw [u.center] at hv
  rw [(u.height_agrees w hs).fderiv_eq,he,det,acc,hv,hy]
  ring

theorem near_event {t m : Plane → ℝ} (r : w.Regular (q,t q))
    (ht : ContDiffAt ℝ ω t q) (hy : ∀ᶠ p in 𝓝 q, w.x (p,t p) = 0)
    (hm : m =ᶠ[𝓝 q] fun p => w.n (p,t p)^2/2) :
    ∀ᶠ p in 𝓝 q, ∀ d, fderiv ℝ m p d = w.det d (p,t p) := by
  have hc : ContinuousAt (fun p => (p,t p)) q := continuousAt_id.prodMk ht.continuousAt
  filter_upwards [hc.eventually r.near,ht.eventually (by simp),hy.eventually_nhds,hm.eventually_nhds]
    with p hp h₁ h₂ h₃ d
  exact at_event hp h₁ h₂ h₃ d

theorem near_start (hs : Smooth a f c v.h) :
    ∀ᶠ y in 𝓝 E, w.freeze.y (y,0)=0 ∧ w.J (y,0)=0 ∧ w.K (y,0)=1 := by
  have hy : ∀ᶠ p in 𝓝 (c,E), w.x (p,0) = 0 := w.launch.mono fun _ h => congrArg Prod.fst h
  have hm : Prod.snd =ᶠ[𝓝 (c,E)] fun p => w.n (p,0)^2/2 := by
    filter_upwards [w.launch,continuousAt_snd.eventually_const_lt v.positive.1] with p hp h
    rw [n,hp,speed_sq h.le]
    ring
  have hreg := w.regular hs (left_mem_Icc.mpr v.height.le) (left_mem_Icc.mpr v.length.le) hy.self_of_nhds
  have h := near_event (t := fun _ => 0) hreg contDiffAt_const hy hm
  have hi : ContinuousAt (fun y => (c,y)) E := continuousAt_const.prodMk continuousAt_id
  filter_upwards [hi.eventually hy,hi.eventually h] with y h₁ h₂
  rw [hasFDerivAt_snd.fderiv] at h₂
  exact ⟨h₁,(h₂ (1,0)).symm,(h₂ (0,1)).symm⟩

theorem near_done (u : w.Events) (hs : Smooth a f c v.h) :
    ∀ᶠ y in 𝓝 E, w.freeze.y (y,u.R (c,y))=0 ∧ w.J (y,u.R (c,y))=varOutput a f c y ∧
      w.K (y,u.R (c,y))=deriv (output a (f c)) y := by
  have ht : u.R (c,E) ∈ Icc 0 v.T := by rw [u.finish]; exact right_mem_Icc.mpr v.length.le
  have hreg := w.regular hs (left_mem_Icc.mpr v.height.le) ht u.stop.self_of_nhds
  have h := near_event hreg u.hr u.stop (u.agrees hs)
  have hm : ContDiffAt ℝ ω (M a f) (c,E) :=
    ((u.smoothV.pow 2).div_const 2).congr_of_eventuallyEq (u.agrees hs)
  have hi : ContinuousAt (fun y => (c,y)) E := continuousAt_const.prodMk continuousAt_id
  filter_upwards [hi.eventually u.stop,hi.eventually h,hi.eventually (hm.eventually (by simp))]
    with y h₁ h₂ h₃
  exact ⟨h₁,(h₂ (1,0)).symm.trans (derivative_D h₃).deriv.symm,
    (h₂ (0,1)).symm.trans (derivative_DX h₃).deriv.symm⟩

end Run
end FourCycles.Shooting
end
