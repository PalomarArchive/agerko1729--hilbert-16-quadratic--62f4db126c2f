module

public import FourCycles.RadialCompact

@[expose] public section

/-!
# Moving a return in a closed band of orbits

The inner radius has displacement of known sign at a surviving return.
The sign persists until the last such return by local continuation,
separation and compactness. At the terminal parameter there must then
be two weakly opposed multipliers. This allows an endpoint test based
on either strict multiplier sign.
-/

open Set Filter
open scoped Topology
noncomputable section
namespace FourCycles.DoubleParams

def SelfHit (f : Field) (a : Plane) (x : ℝ) : Prop :=
  f.FirstHit (markRay a) (launch a x) (launch a x)

def motionGap (f : ℝ → Field) (a w : Plane) := rayReturn (f w.1) a w.2-w.2

structure Deformation (p : DoubleParams) (a : Plane) where
  f : ℝ → Field
  zero : f 0=p.field
  mark : ∀ t, p.field.eval a=0 → (f t).eval a=0
  hor : ∀ t, (f t).T (1,0)=0
  loop : ∀ {t x}, p.field.eval a=0 → 0<a.2 → 0<x → SelfHit (f t) a x →
    ∃ L : Loop (f t), launch a x ∈ range L.z ∧ Surrounds (range L.z) a
  reg : ∀ {t x}, p.field.eval a=0 → Confinement.HasRay (f t) a x →
    AnalyticAt ℝ (motionGap f a) (t,x) ∧ ∀ᶠ y in 𝓝 (t,x), Confinement.HasRay (f y.1) a y.2
  inc : ∀ {t x}, p.field.eval a=0 → 0<a.2 → 0<x → SelfHit (f t) a x →
    0 < deriv (fun v => motionGap f a (v,x)) t
  trapped : ∀ (B : Band p a) {t x}, t ≠ 0 → x ∈ Icc B.l.r B.h.r →
    SelfHit (f t) a x → x ∈ Ioo B.l.r B.h.r
  limit : ∀ (B : Band p a) {u v : ℝ} {x : ℕ → Plane} {y : Plane}, Tendsto x atTop (𝓝 y) →
    (∀ n, x n ∈ Icc u v ×ˢ Icc B.l.r B.h.r) → (∀ n, (x n).1 ≠ 0) →
    (∀ n, SelfHit (f (x n).1) a (x n).2) → SelfHit (f y.1) a y.2

variable (p : DoubleParams) (a : Plane)

def twistMotion : Deformation p a where
  f := fun t => (p.twist t).field
  zero := by rw [twist_zero]; rfl
  mark := fun t => (p.twist_stationary t a).mpr
  hor := fun t => (p.twist t).hor_T
  loop := by
    intro t x he ha hx hh
    obtain ⟨L,h₁,h₂,_⟩ := Perko.Chart.hit_loop ((p.twist_stationary t a).mpr he) ha hx hh
    exact ⟨L,h₁,h₂⟩
  reg := fun he h => twist_regular_ray he h
  inc := fun he ha hx h => twist_increases he ha hx h
  trapped := by
    intro B t x ht hx hh
    obtain ⟨L,h₁,h₂,_⟩ := Perko.Chart.hit_loop ((p.twist_stationary t a).mpr B.stationary)
      B.positive (B.l.pos.trans_le hx.1) hh
    exact (B.trapped_of_ne ht hx L h₂ h₁).1
  limit := fun B _ _ _ _ hxy hx hn hh => B.limiting_twist_hit hxy hx hn hh

def radialMotion : Deformation p a where
  f := p.expand a
  zero := expand_zero _ _
  mark := fun t => (p.expand_stationary a t).mpr
  hor := p.expand_hor a
  loop := by
    intro t x he ha hx hh
    obtain ⟨L,h₁,h₂,_⟩ := expand_hit ((p.expand_stationary a t).mpr he) ha hx hh
    exact ⟨L,h₁,h₂⟩
  reg := fun he h => expansion_regular_ray he h
  inc := fun he ha hx h => expansion_increases he ha hx h
  trapped := by
    intro B t x ht hx hh
    obtain ⟨L,h₁,h₂,_⟩ := expand_hit ((p.expand_stationary a t).mpr B.stationary)
      B.positive (B.l.pos.trans_le hx.1) hh
    exact (B.expand_trapped_of_ne ht hx L h₂ h₁).1
  limit := fun B _ _ _ _ hxy hx hn hh => B.limiting_expansion_hit hxy hx hn hh

namespace Deformation
variable {p a} (w : Deformation p a) {s t x b : ℝ}

def test (s b : ℝ) : Prop :=
  (∀ t ∈ Ico 0 b, ∀ x > 0, SelfHit (w.f (s*t)) a x → deriv (rayReturn (w.f (s*t)) a) x = 1 →
    s*iteratedDeriv 2 (rayReturn (w.f (s*t)) a) x < 0) ∧
  (∀ x > 0, ∀ y > 0, SelfHit (w.f (s*b)) a x → SelfHit (w.f (s*b)) a y →
    0 < (deriv (rayReturn (w.f (s*b)) a) x-1)*(deriv (rayReturn (w.f (s*b)) a) y-1))

def D (s t x : ℝ) := s*motionGap w.f a (s*t,x)

theorem disk (he : p.field.eval a=0) (ha : 0<a.2) (hx : 0<x) (hh : SelfHit (w.f t) a x) :
    ∀ y ∈ Ioc 0 x, Confinement.HasRay (w.f t) a y := by
  obtain ⟨L,h₁,h₂⟩ := w.loop he ha hx hh
  have hM : (w.f t).PeriodicOrbit (range L.z) := ⟨L.z,L.ode,L.moves,⟨L.T,L.pos,L.per⟩,rfl⟩
  exact Confinement.disk_return hM h₂ (w.mark _ he) (w.hor t) hx h₁

theorem value (hx : 0<x) (hh : SelfHit (w.f (s*t)) a x) : w.D s t x = 0 := by
  simp only [D,motionGap,rayReturn_eq hx hh,sub_self,mul_zero]

theorem hit (hs : s ≠ 0) (h : Confinement.HasRay (w.f (s*t)) a x) (hz : w.D s t x = 0) :
    SelfHit (w.f (s*t)) a x := by
  have hh := h.hit
  have he : rayReturn (w.f (s*t)) a x=x := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hs)
  rwa [he] at hh

theorem partial_deriv (he : p.field.eval a = 0) (h : Confinement.HasRay (w.f t) a x) :
    fderiv ℝ (motionGap w.f a) (t,x) (0,1) = deriv (rayReturn (w.f t) a) x - 1 := by
  have hd := (w.reg he h).1.differentiableAt.hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))
  exact hd.deriv.symm.trans (Moving.gap_derivs (h.regular (w.mark _ he)).1).1

theorem derivs (he : p.field.eval a = 0)
    (h : Confinement.HasRay (w.f (s*t)) a x) :
    let D := w.D s t
    let P := rayReturn (w.f (s*t)) a
    AnalyticAt ℝ D x ∧ deriv D x = s*(deriv P x-1) ∧ deriv (deriv D) x = s*iteratedDeriv 2 P x := by
  let P := rayReturn (w.f (s*t)) a
  let D := w.D s t
  have hp : AnalyticAt ℝ P x := (h.regular (w.mark _ he)).1
  have ha : AnalyticAt ℝ (P-id) x := hp.sub analyticAt_id
  have hd : deriv D =ᶠ[𝓝 x] fun y => s*deriv (P-id) y := by
    filter_upwards [ha.eventually_analyticAt] with y hy
    exact (hy.differentiableAt.hasDerivAt.const_mul s).deriv
  exact ⟨analyticAt_const.mul ha,hd.eq_of_nhds.trans (congrArg (s*·) (Moving.gap_derivs hp).1),
    hd.deriv_eq.trans ((ha.deriv.differentiableAt.hasDerivAt.const_mul s).deriv.trans
      (congrArg (s*·) (Moving.gap_derivs hp).2))⟩


variable (B : Band p a)

include B in
theorem grow (hs : s ≠ 0) (hx : 0 < x) (hh : SelfHit (w.f (s*t)) a x) :
    ∀ᶠ v in 𝓝[>] t, 0 < w.D s v x := by
  have hmul : HasDerivAt (fun v => s*v) s t := by simpa using (hasDerivAt_id t).const_mul s
  have hpar := w.inc B.stationary B.positive hx hh
  have hpos : 0 < deriv (fun v => w.D s v x) t := by
    have hv := (differentiableAt_of_deriv_ne_zero hpar.ne').hasDerivAt
    have hu := ((hv.comp t hmul).const_mul s).deriv
    refine lt_of_lt_of_eq ?_ hu.symm
    rw [mul_left_comm,←pow_two]
    exact mul_pos hpar (sq_pos_of_ne_zero hs)
  have pos := eventually_nhdsWithin_sign_eq_of_deriv_pos hpos (w.value hx hh)
  filter_upwards [self_mem_nhdsWithin,pos.filter_mono nhdsWithin_le_nhds] with v hv h
  exact sign_eq_one_iff.mp (h.trans (sign_pos (sub_pos.mpr hv)))

theorem continuous (he : p.field.eval a = 0) (h : Confinement.HasRay (w.f (s*t)) a x) :
    ContinuousAt (fun v => w.D s v x) t :=
  ((w.reg he h).1.continuousAt.comp (f := fun v => (s*v,x)) (by fun_prop)).const_mul s

def surviving (s t x : ℝ) : Prop :=
  x ∈ Ioc B.l.r B.h.r ∧ SelfHit (w.f (s*t)) a x ∧
    0 ≤ s*(deriv (rayReturn (w.f (s*t)) a) x-1) ∧ 0 ≤ w.D s t B.l.r

theorem terminal (hs : s ≠ 0) (hc : w.test s b) (h : w.surviving B s b x) : False := by
  obtain ⟨hx,hh,hd,hgap⟩ := h
  have hp := B.l.pos.trans hx.1
  have hz := w.value hp hh
  have reg (y : ℝ) (hy : y ∈ Icc B.l.r x) :=
    w.disk B.stationary B.positive hp hh y ⟨B.l.pos.trans_le hy.1,hy.2⟩
  obtain ⟨y,hy,hf,hder⟩ := Moving.find_upcross (f := -(w.D s b)) hx.1
    (fun y hy => (w.derivs B.stationary (reg y hy)).1.neg) (neg_nonpos.mpr hgap) (neg_nonneg.mpr hz.le)
  have hhit := w.hit hs (reg y hy) (neg_eq_zero.mp hf)
  have he := w.derivs B.stationary (reg y hy)
  rw [he.1.differentiableAt.hasDerivAt.neg.deriv,he.2.1,neg_nonneg] at hder
  have hpos := hc.2 x hp y (B.l.pos.trans_le hy.1) hh hhit
  linarith only [mul_pos (sq_pos_of_ne_zero hs) hpos,mul_nonpos_of_nonneg_of_nonpos hd hder]

/-- Only returns that survive in some closed band need to be excluded. -/
def terminalTest (s b : ℝ) : Prop :=
  (∀ t ∈ Ico 0 b, ∀ x > 0, SelfHit (w.f (s*t)) a x → deriv (rayReturn (w.f (s*t)) a) x = 1 →
    s*iteratedDeriv 2 (rayReturn (w.f (s*t)) a) x < 0) ∧
  ∀ C : Band p a, ∀ y, ¬w.surviving C s b y

theorem of_test (hs : s ≠ 0) (hc : w.test s b) : w.terminalTest s b :=
  ⟨hc.1,fun C _ h => w.terminal C hs hc h⟩

theorem next_terminal (hs : s ≠ 0) (hc : w.terminalTest s b) (ht : t ∈ Icc 0 b) (hk : w.surviving B s t x) :
    ∃ v ∈ Ioo t b, ∃ y, w.surviving B s v y := by
  have hb := ht.2.lt_of_ne (fun h => hc.2 B x (h ▸ hk))
  obtain ⟨hx,hh,hd,hgap⟩ := hk
  let D := w.D s
  have hp := B.l.pos.trans hx.1
  have hzero : D t x = 0 := w.value hp hh
  have disk := w.disk B.stationary B.positive hp hh
  have h := disk x ⟨hp,le_rfl⟩
  have hlow := disk B.l.r ⟨B.l.pos,hx.1.le⟩
  have h₂ := hc.1 t ⟨ht.1,hb⟩ x hp hh
  have hl : ∀ᶠ v in 𝓝[>] t, 0 < D v B.l.r := by
    rcases hgap.eq_or_lt with hg | hg
    · exact w.grow B hs B.l.pos (w.hit hs hlow hg.symm)
    exact ((w.continuous B.stationary hlow).eventually_mem (Ioi_mem_nhds hg)).filter_mono nhdsWithin_le_nhds
  obtain ⟨ha,h₁,hdd⟩ := w.derivs B.stationary h
  have hneg : ∀ᶠ y in 𝓝[<] x, D t y < 0 := by
    apply Moving.left_negative ha hzero (h₁.symm ▸ hd)
    rw [h₁,hdd]
    exact fun h' => h₂ (sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hs))
  have hpair : ContinuousAt (fun w : Plane => (s*w.1,w.2)) (t,x) := by fun_prop
  have hw := hpair.eventually (w.reg B.stationary h).2
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp hw
  obtain ⟨l,r,hxr,hr⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  have hi : ∀ᶠ y in 𝓝[<] x, y ∈ Ioo (max B.l.r l) x := Ioo_mem_nhdsLT (max_lt hx.1 hxr.1)
  obtain ⟨q,hq,hqx⟩ := (hi.and hneg).exists
  have reg (v : ℝ) (hv : v ∈ U) (y : ℝ) (hy : y ∈ Icc q x) :
      Confinement.HasRay (w.f (s*v)) a y :=
    hUV (a := (v,y)) ⟨hv,hr ⟨((le_max_right _ _).trans_lt hq.1).trans_le hy.1,hy.2.trans_lt hxr.2⟩⟩

  have cq := w.continuous B.stationary (reg t (mem_of_mem_nhds hU) q ⟨le_rfl,hq.2.le⟩)
  have ex : ∀ᶠ v in 𝓝[>] t, v ∈ Ioo t b ∧ v ∈ U ∧ D v q < 0 ∧ 0 < D v x ∧ 0 < D v B.l.r := by
    filter_upwards [Ioo_mem_nhdsGT hb,nhdsWithin_le_nhds hU,
      (cq.eventually_mem (Iio_mem_nhds hqx)).filter_mono nhdsWithin_le_nhds,w.grow B hs hp hh,hl]
      with v hv hu h₁ h₂ h₃
    exact ⟨hv,hu,h₁,h₂,h₃⟩
  obtain ⟨v,hv,hu,hl,hh,hb⟩ := ex.exists
  obtain ⟨y,hy,heq,hder⟩ := Moving.find_upcross hq.2 (fun y hy => (w.derivs B.stationary (reg v hu y hy)).1)
    hl.le hh.le
  exact ⟨v,hv,y,⟨((le_max_left _ _).trans_lt hq.1).trans_le hy.1,hy.2.trans hx.2⟩,
    w.hit hs (reg v hu y hy) heq,(w.derivs B.stationary (reg v hu y hy)).2.1 ▸ hder,hb.le⟩

theorem next (hs : s ≠ 0) (hc : w.test s b) (ht : t ∈ Icc 0 b) (hk : w.surviving B s t x) :
    ∃ v ∈ Ioo t b, ∃ y, w.surviving B s v y :=
  w.next_terminal B hs (w.of_test hs hc) ht hk

def returns (s u v : ℝ) : Set Plane :=
  {y ∈ Icc u v ×ˢ Icc B.l.r B.h.r | SelfHit (w.f y.1) a y.2 ∧
    0 ≤ s*fderiv ℝ (motionGap w.f a) y (0,1) ∧ 0 ≤ s*motionGap w.f a (y.1,B.l.r)}

theorem compact {s u v : ℝ} (h : 0 ∉ Icc u v) : IsCompact (w.returns B s u v) := by
  have hc : IsCompact (Icc u v ×ˢ Icc B.l.r B.h.r) := isCompact_Icc.prod isCompact_Icc
  refine hc.of_isClosed_subset ?_ (fun _ h => h.1)
  apply IsSeqClosed.isClosed
  intro x y hx hxy
  have hy := hc.isClosed.mem_of_tendsto hxy (Eventually.of_forall fun n => (hx n).1)
  have hr := w.limit B hxy (fun n => (hx n).1)
    (fun n he => h (he ▸ (hx n).1.1)) (fun n => (hx n).2.1)
  have hp := B.l.pos.trans_le hy.2.1
  have hs := w.disk B.stationary B.positive hp hr
  have hd : AnalyticAt ℝ (motionGap w.f a) y := (w.reg B.stationary (hs y.2 ⟨hp,le_rfl⟩)).1
  have hd' : ContinuousAt (fun z => fderiv ℝ (motionGap w.f a) z (0,1)) y :=
    hd.fderiv.continuousAt.clm_apply continuousAt_const
  have hl : ContinuousAt (fun z : Plane => motionGap w.f a (z.1,B.l.r)) y :=
    (w.reg B.stationary (hs B.l.r ⟨B.l.pos,hy.2.1⟩)).1.continuousAt.comp
      (f := fun z : Plane => (z.1,B.l.r)) (by fun_prop)
  exact ⟨hy,hr,ge_of_tendsto ((hd'.const_mul s).tendsto.comp hxy) (Eventually.of_forall fun n => (hx n).2.2.1),
    ge_of_tendsto ((hl.const_mul s).tendsto.comp hxy) (Eventually.of_forall fun n => (hx n).2.2.2)⟩

theorem no_middle_terminal (hs : s ≠ 0) (hb : 0 ≤ b) (hc : w.terminalTest s b)
    (hx : x ∈ Ioo B.l.r B.h.r) (hfix : rayReturn p.field a x = x) : False := by
  let M := B.outer
  let N := B.inner
  have hM : p.field.PeriodicOrbit (range M.z) := ⟨M.z,M.ode,M.moves,⟨M.T,M.pos,M.per⟩,rfl⟩
  have hN : p.field.PeriodicOrbit (range N.z) := ⟨N.z,N.ode,N.moves,⟨N.T,N.pos,N.per⟩,rfl⟩
  have he := B.stationary
  have hr := Confinement.disk_return hM B.outside he p.chart.hor_T B.h.pos B.h.hit
  have hh := Confinement.periodic_fixed hM B.outside he p.chart.hor_T B.h.pos B.h.hit
  have hl := Confinement.periodic_fixed hN B.inside he p.chart.hor_T B.l.pos B.l.hit
  have hzer : w.f (s*0) = p.field := by rw [mul_zero,w.zero]
  have reg (y : ℝ) (hy : y ∈ Icc x B.h.r) : Confinement.HasRay (w.f (s*0)) a y := by
    rw [hzer]; exact hr y ⟨(B.l.pos.trans hx.1).trans_le hy.1,hy.2⟩
  have hval (y : ℝ) (h : rayReturn p.field a y = y) : w.D s 0 y = 0 := by
    unfold D motionGap
    rw [hzer,h,sub_self,mul_zero]
  obtain ⟨y,hy,hf,hd⟩ := Moving.find_upcross hx.2 (fun u hu => (w.derivs he (reg u hu)).1)
    (hval x hfix).le (hval _ hh).ge
  have hok : w.surviving B s 0 y := ⟨⟨hx.1.trans_le hy.1,hy.2⟩,w.hit hs (reg y hy) hf,
    (w.derivs he (reg y hy)).2.1 ▸ hd,(hval _ hl).ge⟩
  obtain ⟨v,hv,r,hmem⟩ := w.next_terminal B hs hc ⟨le_rfl,hb⟩ hok
  let l := min (s*v) (s*b)
  let u := max (s*v) (s*b)
  have hspec (t : ℝ) : s*t ∈ Icc l u ↔ t ∈ Icc v b := by
    unfold l u
    rcases lt_or_gt_of_ne hs with hn | hp
    · have hl := mul_le_mul_of_nonpos_left hv.2.le hn.le
      rw [min_eq_right hl,max_eq_left hl]
      simp only [mem_Icc,mul_le_mul_left_of_neg hn,and_comm]
    have hl := mul_le_mul_of_nonneg_left hv.2.le hp.le
    rw [min_eq_left hl,max_eq_right hl]
    simp only [mem_Icc,mul_le_mul_iff_right₀ hp]
  have hn : 0 ∉ Icc l u := by
    intro h
    exact hv.1.not_ge ((hspec 0).mp (by rwa [mul_zero])).1
  have contain (t y : ℝ) (ht : t ∈ Icc v b) (hy : w.surviving B s t y) :
      (s*t,y) ∈ w.returns B s l u := by
    refine ⟨⟨(hspec _).mpr ht,Ioc_subset_Icc_self hy.1⟩,hy.2.1,?_,hy.2.2.2⟩
    have hp := B.l.pos.trans hy.1.1
    rw [w.partial_deriv he (w.disk he B.positive hp hy.2.1 y ⟨hp,le_rfl⟩)]
    exact hy.2.2.1
  obtain ⟨⟨q,z⟩,hh,hmax⟩ := (w.compact B (s := s) hn).exists_isMaxOn
    ⟨(s*v,r),contain v r ⟨le_rfl,hv.2.le⟩ hmem⟩ (continuous_fst.div_const s).continuousOn
  let t := q/s
  have hst : s*t = q := mul_div_cancel₀ _ hs
  have ht : t ∈ Icc v b := (hspec _).mp (hst.symm ▸ hh.1.1)
  have hp : 0 < t := hv.1.trans_le ht.1
  have hq : q ≠ 0 := hst ▸ mul_ne_zero hs hp.ne'
  have hz := B.l.pos.trans_le hh.1.2.1
  have hgood : w.surviving B s t z := by
    unfold surviving D
    rw [hst]
    obtain ⟨⟨_,hz'⟩,hh,hd,hgap⟩ := hh
    rw [w.partial_deriv he (w.disk he B.positive hz hh z ⟨hz,le_rfl⟩)] at hd
    exact ⟨Ioo_subset_Ioc_self (w.trapped B hq hz' hh),hh,hd,hgap⟩
  obtain ⟨d,hw,y,hy⟩ := w.next_terminal B hs hc ⟨hp.le,ht.2⟩ hgood
  have hle : s*d/s ≤ t := hmax (contain d y ⟨ht.1.trans hw.1.le,hw.2.le⟩ hy)
  rw [mul_div_cancel_left₀ _ hs] at hle
  exact hw.1.not_ge hle

theorem no_middle (hs : s ≠ 0) (hb : 0 ≤ b) (hc : w.test s b)
    (hx : x ∈ Ioo B.l.r B.h.r) (hfix : rayReturn p.field a x = x) : False :=
  w.no_middle_terminal B hs hb (w.of_test hs hc) hx hfix

theorem count_terminal (ha : 0 < a.2) (hs' : s ≠ 0) (hb : 0 ≤ b) (hc : w.terminalTest s b) :
    (p.field.nest a).encard ≤ 2 := by
  apply (ENat.lt_add_one_iff (by simp : (2:ℕ∞) ≠ ⊤)).mp
  by_contra! hn
  obtain ⟨Γ,hinj,hmem⟩ := Retention.enumerate (n := 3) (S := p.field.nest a) (by norm_num at hn ⊢; exact hn)
  have he := (hmem 0).2.1
  have hloop (i : Fin 3) : ∃ L : Loop p.field, range L.z = Γ i := by
    obtain ⟨z,hz,hm,⟨T,hT,hp⟩,e⟩ := (hmem i).1.1
    exact ⟨⟨z,hz,hm,T,hT,hp⟩,e⟩
  choose L hL using hloop
  have hs (i : Fin 3) : Surrounds (range (L i).z) a := by rw [hL]; exact (hmem i).2.2
  let r (i : Fin 3) := Classical.choice (NestAnnulus.radius (L i) p.chart.hor_T he (hs i))
  have hz (i : Fin 3) : launch a (r i).r ∈ Γ i := (hL i) ▸ (r i).hit
  have hd {i j : Fin 3} (hne : i ≠ j) : (r i).r ≠ (r j).r := by
    intro e
    exact hne (hinj ((hmem i).1.1.eq_of_mem (hmem j).1.1 (hz i) (e.symm ▸ hz j)))
  have bad {i j k : Fin 3} (hij : (r i).r < (r j).r) (hjk : (r j).r < (r k).r) : False := by
    let B : Band p a := ⟨L i,L k,hs i,hs k,r i,r k,hij.trans hjk,he,ha⟩
    exact w.no_middle_terminal B hs' hb hc ⟨hij,hjk⟩
      (Confinement.periodic_fixed (hmem j).1.1 (hmem j).2.2 he p.chart.hor_T (r j).pos (hz j))
  rcases lt_or_gt_of_ne (hd (by decide : (0:Fin 3) ≠ 1)) with h₁ | h₁ <;>
    rcases lt_or_gt_of_ne (hd (by decide : (1:Fin 3) ≠ 2)) with h₂ | h₂ <;>
    rcases lt_or_gt_of_ne (hd (by decide : (0:Fin 3) ≠ 2)) with h₃ | h₃ <;>
    first | exact bad h₁ h₂ | exact bad h₂ h₁ | exact bad h₁ h₃ | exact bad h₃ h₁ |
      exact bad h₂ h₃ | exact bad h₃ h₂

theorem count (ha : 0 < a.2) (hs' : s ≠ 0) (hb : 0 ≤ b) (hc : w.test s b) :
    (p.field.nest a).encard ≤ 2 :=
  w.count_terminal ha hs' hb (w.of_test hs' hc)


end Deformation

end FourCycles.DoubleParams
