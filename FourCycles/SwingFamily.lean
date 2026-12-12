module

public import FourCycles.SwingMotion
public import FourCycles.ParabolicCut

@[expose] public section

/-!
# Analyticity of the energy map for transverse swings

The restoring force may depend on a real parameter. A simple
turn persists by the implicit function theorem. Compactness
excludes other stationary points between launch and landing.
-/

open Filter Set
open scoped Topology ContDiff
namespace FourCycles.Shooting
noncomputable section
variable {a : ℝ → ℝ} {b : ℝ → ℝ → ℝ} {p : Plane} {H T : ℝ}

def output (a b : ℝ → ℝ) (E : ℝ) : ℝ :=
  sInf {u | Nonempty (Swing a b E u)}

theorem Swing.output {A B : ℝ → ℝ} {E : ℝ} (v : Swing A B E H) :
    Shooting.output A B E = H := by
  have he : {u | Nonempty (Swing A B E u)} = {H} := by
    ext w
    constructor
    · rintro ⟨z⟩; exact z.unique v
    rintro rfl; exact ⟨v⟩
  rw [Shooting.output,he,csInf_singleton]

def M (a : ℝ → ℝ) (b : ℝ → ℝ → ℝ) (q : Plane) := output a (b q.1) q.2

def Smooth (a : ℝ → ℝ) (b : ℝ → ℝ → ℝ) (r h : ℝ) : Prop :=
  ∀ x ∈ Icc 0 h, ContDiffAt ℝ ω a x ∧ ContDiffAt ℝ ω (Function.uncurry b) (r,x)

theorem Smooth.of_le {r h k : ℝ} (u : Smooth a b r h) (hk : k ≤ h) : Smooth a b r k :=
  fun _ hx => u _ (Icc_subset_Icc_right hk hx)

theorem range_near {r : Plane → ℝ} {U : Plane → ℝ → Prop} (hr : ContinuousAt r p) (hp : 0 < r p)
    (h : ∀ t ∈ Icc 0 (r p), ∀ᶠ w in 𝓝 (p,t), U w.1 w.2) :
    ∀ᶠ q in 𝓝 p, ∀ t ∈ Icc 0 (r q), U q t := by
  have hh : ∀ᶠ q in 𝓝 p, ∀ t ∈ Icc (0:ℝ) 1, U q (t*r q) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have he : ContinuousAt (fun w : Plane × ℝ => (w.1,w.2*r w.1)) (p,t) :=
      continuousAt_fst.prodMk (continuousAt_snd.mul (hr.comp continuousAt_fst))
    exact he.tendsto.eventually (h _ ⟨mul_nonneg ht.1 hp.le,mul_le_of_le_one_left hp.le ht.2⟩)
  filter_upwards [hh,hr.eventually_const_lt hp] with q hq hy t ht
  simpa only [div_mul_cancel₀ _ hy.ne'] using hq (t/r q) ⟨div_nonneg ht.1 hy.le,(div_le_one hy).mpr ht.2⟩

theorem Smooth.near {r : Plane → ℝ} (h : Smooth a b p.1 (r p)) (hr : ContinuousAt r p) (hp : 0 < r p) :
    ∀ᶠ q in 𝓝 p, Smooth a b q.1 (r q) := by
  apply range_near hr hp
  intro t ht
  have hu : ContinuousAt (fun w : Plane × ℝ => (w.1.1,w.2)) (p,t) := by fun_prop
  exact (continuousAt_snd.tendsto.eventually ((h _ ht).1.eventually (by simp))).and
    (hu.tendsto.eventually ((h _ ht).2.eventually (by simp)))

def flux (a : ℝ → ℝ) (b : ℝ → ℝ → ℝ) (q : ℝ × Plane) := field a (b q.1) q.2

theorem Smooth.analytic {r h : ℝ} (hs : Smooth a b r h) {z : Plane} (hz : z.1 ∈ Icc 0 h) :
    AnalyticAt ℝ (flux a b) (r,z) := by
  obtain ⟨ha,hb⟩ := hs _ hz
  have hd : ContDiffAt ℝ ω (flux a b) (r,z) := contDiffAt_snd.snd.prodMk
    ((hb.comp (r,z) (contDiffAt_fst.prodMk contDiffAt_snd.fst)).sub
      ((ha.comp (r,z) contDiffAt_snd.fst).mul contDiffAt_snd.snd))
  exact hd.analyticAt

structure Run (a : ℝ → ℝ) (b : ℝ → ℝ → ℝ) (p : Plane) (v : Voyage a (b p.1) p.2 H) where
  z : Plane × ℝ → Plane
  launch : ∀ᶠ q in 𝓝 p, z (q,0) = (0,speed q.2)
  ref : ∀ t ∈ Icc 0 v.T, z (p,t) = v.z t
  smooth : ∀ t ∈ Icc 0 v.T, ContDiffAt ℝ ω z (p,t)
  ode : ∀ t ∈ Icc 0 v.T, ∀ᶠ w in 𝓝 (p,t), HasDerivAt (fun t => z (w.1,t)) (field a (b w.1.1) (z w)) w.2

theorem Voyage.run (v : Voyage a (b p.1) p.2 H) (hs : Smooth a b p.1 v.h) : Nonempty (Run a b p v) := by
  have hd (t : ℝ) (ht : t ∈ Icc 0 v.T) : GermFlow.Solution (flux a b) p.1 v.z t :=
    ⟨v.ode _ ht,hs.analytic (v.region ht)⟩
  obtain ⟨f,U,hU,δ,hδ,he,hf⟩ := GermFlow.analytic_along p.1 v.length.le hd
  let init := fun q : Plane => (q.1,((0:ℝ),speed q.2))
  have hi : init p = (p.1,v.z 0) := by rw [v.launch]
  have hg : ContDiffAt ℝ ω init p := contDiffAt_fst.prodMk (contDiffAt_const.prodMk
    ((contDiffAt_const.mul contDiffAt_snd).sqrt (mul_pos zero_lt_two v.positive.1).ne'))
  rw [←hi] at hU he
  let g := fun w : Plane × ℝ => f (init w.1,w.2)
  have hv := hg.continuousAt.preimage_mem_nhds hU
  have ht' : Icc 0 v.T ⊆ Ioo (-δ) (v.T+δ) :=
    fun _ ht => ⟨(neg_neg_of_pos hδ).trans_le ht.1,ht.2.trans_lt (lt_add_of_pos_right _ hδ)⟩
  refine ⟨⟨g,?_,he,?_,?_⟩⟩
  · filter_upwards [hv] with q hq
    exact (hf _ hq).1
  · intro t ht
    exact (((hf _ (mem_of_mem_nhds hU)).2 _ (ht' ht)).1.contDiffAt (n := ω)).comp (p,t)
      ((hg.comp (p,t) contDiffAt_fst).prodMk contDiffAt_snd)
  intro t ht
  filter_upwards [prod_mem_nhds hv (isOpen_Ioo.mem_nhds (ht' ht))] with w hw
  exact ((hf _ hw.1).2 _ hw.2).2.1

namespace Run
variable {v : Voyage a (b p.1) p.2 H} (w : Run a b p v)

def x (q : Plane × ℝ) := (w.z q).1
def n (q : Plane × ℝ) := (w.z q).2

structure Events where
  C : Plane → ℝ
  R : Plane → ℝ
  center : C p = v.c
  finish : R p = v.T
  hc : ContDiffAt ℝ ω C p
  hr : ContDiffAt ℝ ω R p
  turn : ∀ᶠ q in 𝓝 p, w.n (q,C q) = 0
  stop : ∀ᶠ q in 𝓝 p, w.x (q,R q) = 0
  onlyZero : ∀ᶠ q in 𝓝 p, ∀ t ∈ Icc 0 (R q), w.n (q,t) = 0 → t = C q

theorem events : Nonempty w.Events := by
  have h₁ := Ioo_subset_Icc_self v.middle
  have h₂ := right_mem_Icc.mpr v.length.le
  have hz : w.n (p,v.c) = 0 := by rw [n,w.ref _ h₁,v.peak]
  have hs : w.x (p,v.T) = 0 := by rw [x,w.ref _ h₂,v.back]
  have hu := ((w.ode _ h₁).self_of_nhds).snd
  have hv := ((w.ode _ h₂).self_of_nhds).fst
  change HasDerivAt (fun t => w.n (p,t)) (b p.1 (w.x (p,v.c))-a (w.x (p,v.c))*w.n (p,v.c)) v.c at hu
  change HasDerivAt (fun t => w.x (p,t)) (w.n (p,v.T)) v.T at hv
  rw [hz,mul_zero,sub_zero,x,w.ref _ h₁] at hu
  rw [n,w.ref _ h₂,v.back] at hv
  obtain ⟨C,hC,hc,hz',he⟩ := Quarter.Parabolic.implicit_cut (by simp) (w.smooth _ h₁).snd hz hu v.turn.ne
  obtain ⟨R,hR,hr,hs',_⟩ := Quarter.Parabolic.implicit_cut (by simp) (w.smooth _ h₂).fst hs hv
    (neg_ne_zero.mpr (speed_pos v.positive.2).ne')
  refine ⟨⟨C,R,hC,hR,hc,hr,hz',hs',?_⟩⟩
  apply range_near hr.continuousAt (v.length.trans_eq hR.symm)
  intro t ht
  rw [hR] at ht
  rcases eq_or_ne t v.c with rfl | h
  · exact he.mono fun q hq hv => (hq hv).symm
  have hn : w.n (p,t) ≠ 0 := by
    rw [n,w.ref _ ht]
    exact (lt_or_gt_of_ne h).elim (fun hl => (v.pos _ ⟨ht.1,hl⟩).ne') (fun hl => (v.neg _ ⟨hl,ht.2⟩).ne)
  exact ((w.smooth _ ht).snd.continuousAt.eventually_ne hn).mono (fun _ h hv => (h hv).elim)

end Run

namespace Run.Events
variable {v : Voyage a (b p.1) p.2 H} {w : Run a b p v} (u : w.Events)

def h (q : Plane) := w.x (q,u.C q)
def ν (q : Plane) := w.n (q,u.R q)
def endE (q : Plane) := u.ν q^2/2

theorem refH : u.h p = v.h := by rw [h,u.center,x,w.ref _ (Ioo_subset_Icc_self v.middle)]; rfl
theorem refV : u.ν p = -speed H := by rw [ν,u.finish,n,w.ref _ (right_mem_Icc.mpr v.length.le),v.back]

theorem smoothH : ContDiffAt ℝ ω u.h p :=
  ((w.smooth _ (u.center.symm ▸ Ioo_subset_Icc_self v.middle)).fst.comp p (contDiffAt_id.prodMk u.hc))

theorem smoothV : ContDiffAt ℝ ω u.ν p :=
  ((w.smooth _ (u.finish.symm ▸ right_mem_Icc.mpr v.length.le)).snd.comp p (contDiffAt_id.prodMk u.hr))

theorem voyage (hs : Smooth a b p.1 v.h) :
    ∀ᶠ q in 𝓝 p, ∃ j : Voyage a (b q.1) q.2 (u.endE q), j.h = u.h q := by
  have hc : 0 < u.C p := u.center.symm ▸ v.middle.1
  have hr : u.C p < u.R p := by rw [u.center,u.finish]; exact v.middle.2
  have hn : u.ν p < 0 := u.refV.trans_lt (neg_neg_of_pos (speed_pos v.positive.2))
  have hw : b p.1 (u.h p) < 0 := by rw [u.refH]; exact v.turn
  have hb : ContinuousAt (fun q => b q.1 (u.h q)) p := by
    have hf := (hs _ (right_mem_Icc.mpr v.height.le)).2.continuousAt
    rw [←u.refH] at hf
    exact hf.comp (f := fun q : Plane => (q.1,u.h q)) (continuousAt_fst.prodMk u.smoothH.continuousAt)
  have hh : ∀ᶠ q in 𝓝 p, ∀ t ∈ Icc 0 (u.R q),
      HasDerivAt (fun t => w.z (q,t)) (field a (b q.1) (w.z (q,t))) t := by
    apply range_near u.hr.continuousAt (hc.trans hr)
    intro t ht
    exact w.ode t (u.finish ▸ ht)
  filter_upwards [w.launch,u.turn,u.stop,u.onlyZero,u.hc.continuousAt.eventually_const_lt hc,
    u.hc.continuousAt.eventually_lt u.hr.continuousAt hr, u.smoothV.continuousAt.eventually_lt continuousAt_const hn,
    hb.eventually_lt continuousAt_const hw,hh,continuousAt_snd.eventually_const_lt v.positive.1] with q hl hc hz ho hk hr hn hb hd hp
  let f := fun t => w.n (q,t)
  have hf : ContinuousOn f (Icc 0 (u.R q)) := fun t ht => (hd _ ht).continuousAt.snd.continuousWithinAt
  have hp' : 0 < f 0 := by dsimp [f,n]; rw [hl]; exact speed_pos hp
  have he : speed (u.endE q) = -u.ν q := by
    rw [endE,speed,mul_div_cancel₀ _ two_ne_zero,Real.sqrt_sq_eq_abs,abs_of_neg hn]
  refine ⟨⟨fun t => w.z (q,t),u.C q,u.R q,⟨hk,hr⟩,⟨hp,div_pos (sq_pos_of_ne_zero hn.ne) zero_lt_two⟩,
    hd,hl,Prod.ext hz (by rw [he,neg_neg]; rfl),hc,?_,?_,hb⟩,rfl⟩
  · intro t ht
    change 0 < f t
    by_contra! hm
    obtain ⟨s,hs,he⟩ := intermediate_value_Icc' ht.1 (hf.mono (Icc_subset_Icc_right (ht.2.trans hr).le)) ⟨hm,hp'.le⟩
    exact (hs.2.trans_lt ht.2).ne (ho _ ⟨hs.1,hs.2.trans (ht.2.trans hr).le⟩ he)
  · intro t ht
    change f t < 0
    by_contra! hm
    obtain ⟨s,hs,he⟩ := intermediate_value_Icc' ht.2 (hf.mono (Icc_subset_Icc_left (hk.trans ht.1).le)) ⟨hn.le,hm⟩
    exact (ht.1.trans_le hs.1).ne' (ho _ ⟨(hk.trans ht.1).le.trans hs.1,hs.2⟩ he)

theorem swing (hs : Smooth a b p.1 v.h) :
    ∀ᶠ q in 𝓝 p, ∃ j : Swing a (b q.1) q.2 (u.endE q), j.h = u.h q := by
  have hr : Smooth a b p.1 (u.h p) := u.refH.symm ▸ hs
  filter_upwards [u.voyage hs,hr.near u.smoothH.continuousAt (v.height.trans_eq u.refH.symm)] with q h hq
  obtain ⟨w,hw⟩ := h
  rw [←hw] at hq
  exact ⟨w.swing (fun _ hx => (hq _ hx).1.continuousAt)
    (fun _ hx => (hq _ hx).2.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)),hw⟩

theorem agrees (hs : Smooth a b p.1 v.h) : M a b =ᶠ[𝓝 p] u.endE := by
  filter_upwards [u.swing hs] with q hq
  exact hq.choose.output

end Run.Events

theorem Swing.smooth (w : Swing a (b p.1) p.2 H) (hs : Smooth a b p.1 w.h) :
    ContDiffAt ℝ ω (M a b) p ∧ ∀ᶠ q in 𝓝 p, Nonempty (Swing a (b q.1) q.2 (M a b q)) := by
  obtain ⟨v,hv⟩ := w.voyage
  change v.h = w.h at hv
  have hc : Smooth a b p.1 v.h := hv.symm ▸ hs
  obtain ⟨g⟩ := v.run hc
  obtain ⟨h⟩ := g.events
  refine ⟨((h.smoothV.pow 2).div_const 2).congr_of_eventuallyEq (h.agrees hc),?_⟩
  filter_upwards [h.agrees hc,h.swing hc] with q hq hu
  rw [hq]
  exact ⟨hu.choose⟩

theorem Smooth.const {A B : ℝ → ℝ} {r h : ℝ} (ha : ∀ x ∈ Icc 0 h, ContDiffAt ℝ ω A x)
    (hb : ∀ x ∈ Icc 0 h, ContDiffAt ℝ ω B x) : Smooth A (fun _ => B) r h :=
  fun x hx => ⟨ha x hx,(hb x hx).comp (r,x) contDiffAt_snd⟩

namespace Swing
variable {A B : ℝ → ℝ} {E : ℝ} (w : Swing A B E H)
  (ha : ∀ x ∈ Icc 0 w.h, ContDiffAt ℝ ω A x) (hb : ∀ x ∈ Icc 0 w.h, ContDiffAt ℝ ω B x)
include w ha hb

theorem regular : ContDiffAt ℝ ω (Shooting.output A B) E ∧
    ∀ᶠ u in 𝓝 E, Nonempty (Swing A B u (Shooting.output A B u)) := by
  have hs := w.smooth (p := (0,E)) (Smooth.const ha hb)
  have hg : ContDiffAt ℝ ω (fun y : ℝ => ((0:ℝ),y)) E := by fun_prop
  exact ⟨hs.1.comp _ hg,hg.continuousAt.tendsto.eventually hs.2⟩

theorem slope : 0 < deriv (Shooting.output A B) E := by
  obtain ⟨hf,he⟩ := w.regular ha hb
  let f := Shooting.output A B
  let g := Shooting.output (-A) B
  have h₀ : f E = H := w.output
  have hg : ContDiffAt ℝ ω g (f E) := by
    rw [h₀]
    exact (w.flip.regular (fun _ hx => (ha _ hx).neg) hb).1
  have hc : g ∘ f =ᶠ[𝓝 E] id := by
    filter_upwards [he] with t ht
    obtain ⟨v⟩ := ht
    exact v.flip.output
  have hd := ((hg.differentiableAt (by simp)).hasDerivAt.comp E (hf.differentiableAt (by simp)).hasDerivAt)
  have hn : deriv g (f E)*deriv f E = 1 := (hd.congr_of_eventuallyEq hc.symm).unique (hasDerivAt_id E)
  have hu : deriv f E ≠ 0 := by intro he; rw [he,mul_zero] at hn; exact zero_ne_one hn
  apply lt_of_le_of_ne _ hu.symm
  by_contra! h
  have ho := eventually_nhdsWithin_sign_eq_of_deriv_neg (f := fun x => f x-f E)
    (by rw [deriv_sub_const]; exact h) (sub_self _)
  obtain ⟨s,hs,⟨v⟩,hv⟩ := (Filter.Eventually.and (self_mem_nhdsWithin : ∀ᶠ s in 𝓝[>] E, E < s)
    ((he.and ho).filter_mono nhdsWithin_le_nhds)).exists
  have hh := v.order w hs.le
  rw [sign_neg (sub_neg.mpr hs),sign_eq_neg_one_iff,sub_neg,h₀] at hv
  exact hv.not_ge hh

end Swing
end
end FourCycles.Shooting
