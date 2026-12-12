module

public import FourCycles.CubicRateJet

@[expose] public section

/-!
# Force tests for reflected excursions

Above height K the right slope has a single peak. Its positive
curvature test is needed only on the decreasing part of that
profile where its slope exceeds two ninths.
-/

noncomputable section
namespace FourCycles.Cubic.Reflected

open Set Filter Response.Order ModelFlight
open scoped Topology

variable {r γ K d t z T x y : ℝ} {p q : Profile r} {m : Datum t z T}

/-- The left-hand force tests in Theorem 4.11. -/
structure Left (p : Wave r) (γ : ℝ) : Prop where
  lower : 2/9 ≤ γ
  upper : γ < 1/4
  high : ∀ x ∈ Ioc 0 (p.U 0), γ < p.S x
  smooth : ∀ x ∈ Ioc 0 (p.U 0), ContDiffAt ℝ 2 p.S x
  falls : ∀ x ∈ Ioc 0 (p.U 0), deriv p.S x < 0
  concave : ∀ x ∈ Ioc 0 (p.U 0), iteratedDeriv 2 (power ∘ p.S) x < 0

/-- No condition on the number of components of the right slope
above two ninths in the low strip [0,K]. -/
structure Right (q : Wave r) (γ K d : ℝ) : Prop where
  low : 0 < K
  start : K ≤ d
  force : ∀ x ∈ Ioo 0 (q.U 0), 0 < q.W x
  ceiling : ∀ x ∈ Ioc 0 (q.U 0), x ≤ K → q.S x ≤ γ
  smooth : ∀ x ∈ Ioc 0 (q.U 0), ContDiffAt ℝ 2 q.S x
  rises : StrictMonoOn q.S (Icc K (min d (q.U 0)))
  falls : ∀ x ∈ Ioc d (q.U 0), deriv q.S x < 0
  convex : ∀ x ∈ Ioc d (q.U 0), 2/9 < q.S x → 0 < iteratedDeriv 2 (power ∘ q.S) x

theorem Left.anti (h : Left p.toWave γ) : StrictAntiOn p.S (Ioc 0 (p.U 0)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
  · exact fun _ hx => (h.smooth _ hx).continuousAt.continuousWithinAt
  rw [interior_Ioc]
  exact fun _ hx => h.falls _ (Ioo_subset_Ioc_self hx)

theorem Left.input (h : Left p.toWave γ) (ht : t ∈ Ioo 0 r) : γ < p.input t := by
  rw [p.value _ ht]; exact h.high _ (Ioo_subset_Ioc_self (p.toWave.Umem ht))

theorem Left.mono (h : Left p.toWave γ) : StrictMonoOn p.input (Ioo 0 r) := by
  intro s hs t ht hu
  rw [p.value _ hs,p.value _ ht]
  exact h.anti (Ioo_subset_Ioc_self (p.toWave.Umem ht)) (Ioo_subset_Ioc_self (p.toWave.Umem hs))
    (p.toWave.falling (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht) hu)

theorem Left.barrier (h : Left p.toWave γ) : p.toVarying.Barrier :=
  (p.toVarying.upward_of_mono h.mono.monotoneOn).barrier _

theorem Left.above (h : Left p.toWave γ) (ht : t ∈ Ioc 0 r) : zStar t < p.z t :=
  (Ordinary.Neutral.varying r).toCurve.strict_forward p.toCurve le_rfl ht (by simp)
    (fun _ hs => h.lower.trans_lt (h.input ⟨hs.1,hs.2.trans_le ht.2⟩))

theorem Right.anti (h : Right q.toWave γ K d) : StrictAntiOn q.S (Icc d (q.U 0)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · exact fun _ hx => (h.smooth _ ⟨(h.low.trans_le h.start).trans_le hx.1,hx.2⟩).continuousAt.continuousWithinAt
  rw [interior_Icc]
  exact fun _ hx => h.falls _ (Ioo_subset_Ioc_self hx)

theorem Right.low_input (h : Right q.toWave γ K d) (ht : t ∈ Ioo 0 r) (hk : q.U t ≤ K) :
    q.input t ≤ γ := by
  rw [q.value _ ht]; exact h.ceiling _ (Ioo_subset_Ioc_self (q.toWave.Umem ht)) hk

theorem Right.descends (h : Right q.toWave γ K d) (hx : x ∈ Ioo 0 r) (hy : y ∈ Ioo 0 r)
    (hxy : x < y) (hs : q.input y ≤ q.input x) : q.U y < d := by
  rw [q.value _ hx,q.value _ hy] at hs
  have hu := q.toWave.falling (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) hxy
  by_contra! hn
  exact hs.not_gt (h.anti ⟨hn,(q.toWave.Umem hy).2.le⟩ ⟨hn.trans hu.le,(q.toWave.Umem hx).2.le⟩ hu)

theorem Right.later (h : Right q.toWave γ K d) (hx : x ∈ Ioo 0 r) (hy : y ∈ Ioo 0 r)
    (hxy : x < y) (hd : q.U x ≤ d) : q.input y ≤ γ ∨ q.input y < q.input x := by
  rcases le_or_gt (q.U y) K with hk|hk
  · exact Or.inl (h.low_input hy hk)
  right
  have hu := q.toWave.falling (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) hxy
  have hh := le_min hd (q.toWave.Umem hx).2.le
  rw [q.value _ hx,q.value _ hy]
  exact h.rises ⟨hk.le,hu.le.trans hh⟩ ⟨hk.le.trans hu.le,hh⟩ hu

theorem Right.last (h : Right q.toWave γ K d) (e : Left p.toWave γ) (he : p.z r ≤ q.z r)
    (ht : t ∈ Ioo 0 r) (hd : q.U t ≤ d) (hi : q.input t ≤ p.input t) :
    ¬ q.toCurve.Below p.toCurve t := by
  intro hn
  apply he.not_gt (q.toCurve.strict_forward p.toCurve ht.1.le ⟨ht.2,le_rfl⟩ (fun _ => hn) ?_)
  intro s hs
  have hs' : s ∈ Ioo 0 r := ⟨ht.1.trans hs.1,hs.2⟩
  rcases h.later ht hs' hs.1 hd with hl|hl
  · exact hl.trans_lt (e.input hs')
  exact (hl.trans_le hi).trans (e.mono ht hs' hs.1)

/-- A nondecreasing reference and terminal order below the descending
part of the comparison input. This also accommodates a constant input. -/
structure ReferenceOrder (p q : Profile r) (γ d : ℝ) : Prop where
  lower : 2/9 ≤ γ
  input : ∀ {t}, t ∈ Ioo 0 r → γ ≤ p.input t
  mono : MonotoneOn p.input (Ioo 0 r)
  above : ∀ {t}, t ∈ Ioc 0 r → zStar t < p.z t
  last : ∀ {t}, t ∈ Ioo 0 r → q.U t ≤ d → q.input t ≤ p.input t →
    ¬ q.toCurve.Below p.toCurve t

theorem Right.reference (h : Right q.toWave γ K d) (e : Left p.toWave γ) (he : p.z r ≤ q.z r) :
    ReferenceOrder p q γ d :=
  ⟨e.lower,fun ht => (e.input ht).le,e.mono.monotoneOn,fun ht => e.above ht,fun ht => h.last e he ht⟩

theorem Right.turn (h : Right q.toWave γ K d) (e : Left p.toWave γ) (hr : 0 < r)
    (hz : p.z r ≤ q.z r) (hT : p.T r ≤ q.T r) : d < q.U 0 := by
  by_contra! hn
  have hu : p.toCurve.Upward q.toCurve := by
    intro s t hs hst ht hi
    have hs' : s ∈ Ioo 0 r := ⟨hs,hst.trans ht⟩
    have ht' : t ∈ Ioo 0 r := ⟨hs.trans hst,ht⟩
    rcases h.later hs' ht' hst ((q.toWave.Umem hs').2.le.trans hn) with hl|hl
    · exact hl.trans (e.input ht').le
    exact ((hl.trans hi).trans (e.mono hs' ht' hst)).le
  have hv := p.toCurve.before_switch q.toCurve hu ⟨hr,le_rfl⟩ hz
  have ha : ∃ t ∈ Ioo 0 r, p.input t ≠ q.input t := by
    have hh : ∀ᶠ t in 𝓝[<] r, q.U t < K :=
      (q.toWave.U_lim hr).mono_right nhdsWithin_le_nhds |>.eventually (eventually_lt_nhds h.low)
    obtain ⟨t,ht,hh⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT hr) hh).exists
    exact ⟨t,ht,((h.low_input ht hh.le).trans_lt (e.input ht)).ne'⟩
  obtain ⟨t,ht,he⟩ := p.toCurve.distinct q.toCurve le_rfl le_rfl ha
  exact hT.not_gt ((e.barrier.compare p.toVarying q.toVarying ⟨hr,le_rfl⟩
    (fun _ ht => hv _ (Ioo_subset_Ioc_self ht))).2 ⟨t,ht,(hv _ (Ioo_subset_Ioc_self ht)).lt_of_ne he⟩)


namespace Regular
variable (a : 0 < m.c.coeff.a₁) (b : m.poly.defect < 0)

include a in
theorem shape (hx : 0 ≤ x) : 0 < m.poly.shape x := by
  rcases hx.eq_or_lt with rfl|hx
  · exact m.regular_shape a
  exact m.poly.shape_pos hx

include a b in
theorem high (hx : 0 ≤ x) : 2/9 < deriv m.poly.W x := by
  have hp := m.poly.scale_pos b.ne (shape a hx)
  rw [(m.poly.reflected_slope b (shape a hx)).deriv,Velocity.modelSlope]
  linarith only [Real.rpow_pos_of_pos hp (-(3/2 : ℝ))]

include a b in
theorem anti : AntitoneOn (deriv m.poly.W) (Ici 0) := by
  intro x hx y hy hxy
  apply (power_le (high a b hx) (high a b hy)).mp
  rw [m.poly.reflected_power b (shape a hx),m.poly.reflected_power b (shape a hy)]
  gcongr
  exact m.poly.l_nonneg

include a b in
theorem smooth (hx : 0 ≤ x) : ContDiffAt ℝ 2 (deriv m.poly.W) x := by
  have hc : Continuous m.poly.shape := by unfold Polynomial.shape; fun_prop
  have he : deriv m.poly.W =ᶠ[𝓝 x] Velocity.modelSlope 1 m.poly.l m.poly.j :=
    (hc.continuousAt.eventually_const_lt (shape a hx)).mono (fun _ hy => (m.poly.reflected_slope b hy).deriv)
  apply ContDiffAt.congr_of_eventuallyEq _ he
  have hu : ContDiffAt ℝ 2 (fun y => m.poly.l*y+m.poly.j) x := by fun_prop
  exact contDiffAt_const.add (contDiffAt_const.mul (hu.rpow_const_of_ne (m.poly.scale_pos b.ne (shape a hx)).ne'))
end Regular

private theorem concavity {F : ℝ → ℝ} {l u : ℝ} (hf : ∀ x ∈ Icc l u, DifferentiableAt ℝ F x)
    (hd : AntitoneOn (deriv F) (Icc l u)) : ConcaveOn ℝ (Icc l u) F :=
  (hd.mono interior_subset).concaveOn_of_deriv (convex_Icc _ _)
    (fun _ hx => (hf _ hx).continuousAt.continuousWithinAt)
    (fun _ hx => (hf _ (interior_subset hx)).differentiableWithinAt)

namespace Scaled
variable {v : Wave r} (C : Wave.Cut (r := r))

theorem germ (hx : x ∈ Ico 0 (C.h v)) : deriv (C.force v) =ᶠ[𝓝 x] v.S ∘ C.x v := by
  have hi : C.x v x ∈ Ioo 0 (v.U 0) :=
    ⟨(C.inside (Ico_subset_Icc_self hx)).1,((C.mono v) hx.2).trans_eq (C.stop v)⟩
  filter_upwards [(C.xd v x).continuousAt.eventually (isOpen_Ioo.mem_nhds hi)] with y hy
  have hd := ((v.slope _ (Ioo_subset_Ioc_self hy)).comp y (C.xd v y)).const_mul C.ν
  change deriv (fun u => C.ν*(v.W ∘ C.x v) u) y = v.S (C.x v y)
  rw [hd.deriv]
  field_simp [C.pos.ne']

theorem smooth (hx : x ∈ Ico 0 (C.h v)) (hs : ContDiffAt ℝ 2 v.S (C.x v x)) :
    ContDiffAt ℝ 2 (deriv (C.force v)) x :=
  (hs.comp x (by unfold Wave.Cut.x; fun_prop)).congr_of_eventuallyEq (germ C hx)

theorem curvature (hx : x ∈ Ico 0 (C.h v)) (hs : ContDiffAt ℝ 2 v.S (C.x v x))
    (hh : 2/9 < v.S (C.x v x)) :
    iteratedDeriv 2 (power ∘ deriv (C.force v)) x =
      iteratedDeriv 2 (power ∘ v.S) (C.x v x)*(1/C.ν)^2 := by
  have he : power ∘ deriv (C.force v) =ᶠ[𝓝 x] (power ∘ v.S) ∘ C.x v :=
    (germ C hx).mono (fun _ hy => congrArg power hy)
  have hf : ContDiffAt ℝ 2 (power ∘ v.S) (C.x v x) :=
    (hs.sub contDiffAt_const).rpow_const_of_ne (sub_pos.mpr hh).ne'
  have hg : ContDiffAt ℝ 2 (C.x v) x := by unfold Wave.Cut.x; fun_prop
  have hd : deriv (C.x v) = fun _ => 1/C.ν := funext (fun y => (C.xd v y).deriv)
  have hd₂ : iteratedDeriv 2 (C.x v) x = 0 := by
    rw [iteratedDeriv_succ (n := 1),iteratedDeriv_one,hd,deriv_const]
  rw [he.iteratedDeriv_eq 2,iteratedDeriv_comp_two hf hg,(C.xd v x).deriv,hd₂]
  ring

theorem align (ht : t ∈ Ioo 0 r) (hz : p.z t = m.wave.z t) (hw : p.toWave.J t = m.wave.J t) :
    ∃ C : Wave.Cut (r := r), C.b = t ∧ (C.flight p.toWave).Match m.flight ∧ m.poly.W 0 = C.force p.toWave 0 := by
  let v := p.toWave
  let w := m.wave
  let hb := Ioo_subset_Ioc_self ht
  let ν := w.speed t/v.speed t
  have hv := v.speed_pos hb
  have hh := w.speed_pos ⟨ht.1,le_rfl⟩
  have hν : 0 < ν := div_pos hh hv
  have hu : w.speed t = ν*v.speed t := (div_mul_cancel₀ _ hv.ne').symm
  let C : Wave.Cut (r := r) := ⟨t,ht,ν,hν⟩
  have he : (C.flight v).Match m.flight := by
    obtain ⟨hp,hn⟩ := (v.take hb).match_speed w ⟨ht.1,le_rfl⟩ hz.symm hu
    constructor
    · rw [Wave.Cut.p_start,m.speeds.1]
      exact hp.symm.trans m.endpoints.1
    · rw [Wave.Cut.n_start,m.speeds.2]
      exact hn.symm.trans m.endpoints.2
  have hW : m.poly.W 0 = C.force v 0 := by
    rw [Wave.J,Wave.J,w.zero] at hw
    change v.W (v.U t)/v.speed t = m.poly.W 0/w.speed t at hw
    rw [div_eq_div_iff hv.ne' hh.ne',hu] at hw
    rw [Wave.Cut.force,Wave.Cut.start]
    change m.poly.W 0 = ν*v.W (v.U t)
    apply mul_right_cancel₀ hv.ne'
    linarith only [hw]
  exact ⟨C,rfl,he,hW⟩
end Scaled

theorem Left.test (e : Left p.toWave γ) (ht : t ∈ Ioo 0 r)
    (a : 0 < m.c.coeff.a₁) (b : m.poly.defect < 0) (hz : p.z t = m.wave.z t)
    (hw : p.toWave.J t = m.wave.J t) : Nonempty (Test 1 (p.S (p.U t)) (m.wave.S 0)) := by
  let v := p.toWave
  obtain ⟨C,hb,hs,hW⟩ := Scaled.align ht hz hw
  let H := min m.flight.h (C.h v)
  have hp : 0 < H := lt_min m.flight.h_pos (C.hpos v)
  have hf (x : ℝ) (hx : 0 ≤ x) := (m.poly.W_deriv (Regular.shape a hx)).differentiableAt
  have hg (x : ℝ) (hx : x ∈ Icc 0 H) := C.fd (Icc_subset_Icc_right (min_le_right _ _) hx)
  have hl (x : ℝ) (hx : x ∈ Ico 0 H) : 2/9 < deriv (C.force v) x ∧
      ContDiffAt ℝ 2 (deriv (C.force v)) x ∧ iteratedDeriv 2 (power ∘ deriv (C.force v)) x < 0 := by
    have hy : x ∈ Ico 0 (C.h v) := ⟨hx.1,hx.2.trans_le (min_le_right _ _)⟩
    have hu := C.inside (Ico_subset_Icc_self hy)
    have hh := e.lower.trans_lt (e.high _ hu)
    refine ⟨(C.fd (Ico_subset_Icc_self hy)).deriv.symm ▸ hh,Scaled.smooth C hy (e.smooth _ hu),?_⟩
    rw [Scaled.curvature C hy (e.smooth _ hu) hh]
    exact mul_neg_of_neg_of_pos (e.concave _ hu) (sq_pos_of_pos (one_div_pos.mpr C.pos))
  have hm (x : ℝ) (hx : 0 ≤ x) := m.poly.reflected_curvature b (Regular.shape a hx)
  have h₀ : deriv (C.force v) 0 = p.S (p.U t) := by
    rw [(hg 0 ⟨le_rfl,hp.le⟩).deriv,Wave.Cut.start,hb]
  refine ⟨⟨m.poly.W,C.force v,m.flight,C.flight v,hs.symm,?_,hW,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · rw [m.duration,Wave.Cut.duration,hb]
  · rw [h₀,one_mul]; rfl
  · obtain ⟨x,hx,hy⟩ := exists_between hp
    exact different_of_curvatures ⟨hx,hy⟩ ((hl x ⟨hx.le,hy⟩).2.2.trans_eq (hm x hx.le).symm).ne'
  · exact fun x hx => ((hf x hx.1).sub (hg x hx).differentiableAt).continuousAt.continuousWithinAt
  · exact fun x hx => hf x hx.1.le
  · exact fun x hx => (hg x (Ioo_subset_Icc_self hx)).differentiableAt
  · exact fun x hx => m.force x ⟨hx.1,hx.2.le.trans (min_le_left _ _)⟩
  intro hn
  let w := Shape.of_derivatives (h := H) (m := 0) le_rfl
    (fun x hx => (le_antisymm hx.2 hx.1).symm ▸ hn)
    ((Regular.anti a b).mono (fun _ h => h.1)) (fun x hx => (hl x hx).1)
    (fun x hx _ => ⟨Regular.smooth a b hx.1,(hl x hx).2.1⟩)
    (fun x hx _ => ⟨(hm x hx.1.le).ge,(hl x (Ioo_subset_Ico_self hx)).2.2.le⟩)
  exact ⟨w,concavity (fun x hx => hf x hx.1) ((Regular.anti a b).mono (fun _ h => h.1))⟩

private theorem ratio_eq {v : Wave r} (ht : t ∈ Ioo 0 r) : v.σ t = v.J t/(1-v.z t^2) := by
  have hz := v.zmem _ (Ioo_subset_Ioc_self ht)
  rw [eq_div_iff (show 1-v.z t^2 ≠ 0 by nlinarith [hz.1,hz.2])]
  have he := (v.zk ht).unique (v.zd _ ht)
  unfold Wave.k at he
  apply mul_left_cancel₀ hz.1.ne'
  linarith only [he]

theorem joint (ht : t ∈ Ioo 0 r) (a : 0 < m.c.coeff.a₁) (hz : q.z t = m.wave.z t)
    (hw : q.toWave.J t = m.wave.J t) :
    Tendsto m.wave.toCurve.a (𝓝[<] t) (𝓝 (q.toCurve.a t)) := by
  have hg := m.wave.zmem t ⟨ht.1,le_rfl⟩
  have hs := Wave.end_lim ht.1 m.wave.zc
  have hh : 1-m.wave.z t^2 ≠ 0 := by nlinarith [hg.1,hg.2]
  rw [Curve.a,ratio_eq ht,hz,hw]
  have hu := ((m.wave.J_lim ht.1 (Ordinary.Model.Wc a)).div ((hs.pow 2).const_sub 1) hh).neg
  apply (hu.sub ((jd hg.1).continuousAt.tendsto.comp hs)).congr'
  filter_upwards [Ioo_mem_nhdsLT ht.1] with x hx
  rw [Curve.a,ratio_eq hx]; rfl

theorem ReferenceOrder.companion (e : ReferenceOrder p q γ d)
    (ht : t ∈ Ioo 0 r) (a : 0 < m.c.coeff.a₁) (hz : q.z t = m.wave.z t)
    (hw : q.toWave.J t = m.wave.J t) (hd : q.U t ≤ d) (hi : q.input t ≤ γ) :
    ¬ ∀ x ∈ Ioo 0 t, m.wave.input x ≤ γ := by
  intro hn
  apply e.last ht hd (hi.trans (e.input ht))
  have hf : ∀ x ∈ Ioo 0 t, m.wave.toCurve.Below (p.take (Ioo_subset_Ioc_self ht)).toCurve x := by
    intro x hx
    apply Curve.forward _ _ le_rfl hx (by simp)
    intro y hy
    exact (hn y ⟨hy.1,hy.2.trans_lt hx.2⟩).trans (e.input ⟨hy.1,(hy.2.trans_lt hx.2).trans ht.2⟩)
  have H : ∀ᶠ x in 𝓝[<] t, m.wave.z x ≤ p.z x ∧ m.wave.toCurve.a x ≤ p.toCurve.a x :=
    Filter.Eventually.mono (Ioo_mem_nhdsLT ht.1) hf
  constructor
  · rw [hz]
    exact le_of_tendsto_of_tendsto (Wave.end_lim ht.1 m.wave.zc)
      (p.zd _ ht).continuousAt.continuousWithinAt (H.mono fun _ hy => hy.1)
  exact le_of_tendsto_of_tendsto (joint ht a hz hw) (p.toCurve.ad ht).continuousAt.continuousWithinAt
    (H.mono fun _ hy => hy.2)

theorem Right.companion (h : Right q.toWave γ K d) (e : Left p.toWave γ) (he : p.z r ≤ q.z r)
    (ht : t ∈ Ioo 0 r) (a : 0 < m.c.coeff.a₁) (hz : q.z t = m.wave.z t)
    (hw : q.toWave.J t = m.wave.J t) (hd : q.U t ≤ d) (hi : q.input t ≤ γ) :
    ¬ ∀ x ∈ Ioo 0 t, m.wave.input x ≤ γ :=
  (h.reference e he).companion ht a hz hw hd hi


private theorem different {A B : ℝ → ℝ} {H : ℝ} (hp : 0 < H)
    (ha : ContinuousAt (deriv A) 0) (hb : ContinuousAt (deriv B) 0)
    (hh : ∃ x ∈ Ico 0 H, deriv A x ≠ deriv B x) : ∃ x ∈ Ioo 0 H, A x ≠ B x := by
  by_contra! hn
  have hu : ∀ x ∈ Ioo 0 H, deriv A x = deriv B x := by
    intro x hx
    have he : A =ᶠ[𝓝 x] B := Filter.Eventually.mono (isOpen_Ioo.mem_nhds hx) hn
    exact he.deriv_eq
  obtain ⟨x,⟨hx,hy⟩,hk⟩ := hh
  rcases hx.eq_or_lt with rfl|hx
  · have he : deriv A =ᶠ[𝓝[>] 0] deriv B := Filter.Eventually.mono (Ioo_mem_nhdsGT hp) hu
    exact hk (tendsto_nhds_unique (ha.continuousWithinAt.congr' he) hb.continuousWithinAt)
  exact hk (hu _ ⟨hx,hy⟩)

theorem Right.reference_test (h : Right q.toWave γ K d) (e : ReferenceOrder p q γ d)
    (ht : t ∈ Ioo 0 r) (a : 0 < m.c.coeff.a₁) (b : m.poly.defect < 0)
    (hz : q.z t = m.wave.z t) (hw : q.toWave.J t = m.wave.J t) :
    Nonempty (Test (-1) (q.S (q.U t)) (m.wave.S 0)) := by
  let v := q.toWave
  obtain ⟨C,hb,hs,hW⟩ := Scaled.align ht hz hw
  let H := min (C.h v) m.flight.h
  let l := max 0 (C.ν*(min d (q.U 0)-q.U t))
  have hl : 0 ≤ l := le_max_left _ _
  have hx₀ : C.x v 0 = q.U t := by rw [Wave.Cut.start,hb]
  have hl' : C.x v l = max (q.U t) (min d (q.U 0)) := by
    rw [show l = max 0 (C.ν*(min d (q.U 0)-q.U t)) from rfl,(C.mono v).monotone.map_max,hx₀]
    congr 1
    rw [Wave.Cut.x,mul_div_cancel_left₀ _ C.pos.ne',hb]; ring
  have hlh : l ≤ C.h v := by
    apply (C.mono v).le_iff_le.mp
    rw [hl',Wave.Cut.stop]
    exact max_le (v.Umem ht).2.le (min_le_right _ _)
  have hxl {x : ℝ} (hx : l < x) (hy : x ≤ C.h v) : d < C.x v x := by
    have h₁ := (C.mono v) hx
    rw [hl'] at h₁
    have h₂ := ((C.mono v).monotone hy).trans_eq (C.stop v)
    exact (min_lt_iff.mp ((le_max_right _ _).trans_lt h₁)).resolve_right h₂.not_gt
  have hp : 0 < H := lt_min (C.hpos v) m.flight.h_pos
  have hf (x : ℝ) (hx : 0 ≤ x) := (m.poly.W_deriv (Regular.shape a hx)).differentiableAt
  have hg (x : ℝ) (hx : x ∈ Icc 0 H) := C.fd (Icc_subset_Icc_right (min_le_left _ _) hx)
  have hh (x : ℝ) (hx : x ∈ Ico 0 H) : ContDiffAt ℝ 2 (deriv (C.force v)) x :=
    Scaled.smooth C ⟨hx.1,hx.2.trans_le (min_le_left _ _)⟩
      (h.smooth _ (C.inside ⟨hx.1,hx.2.le.trans (min_le_left _ _)⟩))
  have hcur (x : ℝ) (hx : x ∈ Ioo l H) (hi : 2/9 < deriv (C.force v) x) :
      0 < iteratedDeriv 2 (power ∘ deriv (C.force v)) x := by
    have hy : x ∈ Ico 0 (C.h v) := ⟨hl.trans hx.1.le,hx.2.trans_le (min_le_left _ _)⟩
    have hu := C.inside (Ico_subset_Icc_self hy)
    rw [(C.fd (Ico_subset_Icc_self hy)).deriv] at hi
    rw [Scaled.curvature C hy (h.smooth _ hu) hi]
    exact mul_pos (h.convex _ ⟨hxl hx.1 hy.2.le,hu.2⟩ hi) (sq_pos_of_pos (one_div_pos.mpr C.pos))
  have hm (x : ℝ) (hx : 0 ≤ x) := m.poly.reflected_curvature b (Regular.shape a hx)
  have h₀ : deriv (C.force v) 0 = q.S (q.U t) := by rw [(hg 0 ⟨le_rfl,hp.le⟩).deriv,hx₀]
  have hK (h' : deriv m.poly.W 0 ≤ deriv (C.force v) 0) : K ≤ q.U t := by
    by_contra! hn
    have hi := h.low_input ht hn.le
    rw [h₀,← q.value _ ht] at h'
    apply e.companion ht a hz hw (hn.le.trans h.start) hi
    intro x hx
    rw [m.wave.value _ hx]
    exact ((Regular.anti a b) (show (0:ℝ) ≤ 0 from le_rfl) (m.wave.Umem hx).1.le (m.wave.Umem hx).1.le).trans (h'.trans hi)
  have hinit (h' : deriv m.poly.W 0 ≤ deriv (C.force v) 0) (x : ℝ) (hx : x ∈ Ioc 0 l) :
      deriv m.poly.W x < deriv (C.force v) x := by
    have h₁ := (C.mono v) hx.1
    have h₂ := (C.mono v).monotone hx.2
    rw [hx₀] at h₁
    rw [hl',le_max_iff] at h₂
    have hh' := h₂.resolve_left h₁.not_ge
    have hi := h.rises ⟨hK h',h₁.le.trans hh'⟩ ⟨(hK h').trans h₁.le,hh'⟩ h₁
    rw [h₀] at h'
    rw [(C.fd ⟨hx.1.le,hx.2.trans hlh⟩).deriv]
    exact (((Regular.anti a b) (show (0:ℝ) ≤ 0 from le_rfl) hx.1.le hx.1.le).trans h').trans_lt hi
  have hdec : AntitoneOn (deriv (C.force v)) (Icc l (C.h v)) := by
    intro x hx y hy hxy
    rcases hxy.eq_or_lt with rfl|hxy
    · exact le_rfl
    have hd : d ≤ q.U 0 := (hxl (hx.1.trans_lt hxy) hy.2).le.trans
      ((C.mono v).monotone hy.2 |>.trans_eq (C.stop v))
    have hle : d ≤ C.x v l := by rw [hl',min_eq_left hd]; exact le_max_right _ _
    have hi : ∀ z ∈ Icc l (C.h v), C.x v z ∈ Icc d (q.U 0) := fun z hz =>
      ⟨hle.trans ((C.mono v).monotone hz.1),((C.mono v).monotone hz.2).trans_eq (C.stop v)⟩
    rw [(C.fd ⟨hl.trans hx.1,hx.2⟩).deriv,(C.fd ⟨hl.trans hy.1,hy.2⟩).deriv]
    exact (h.anti (hi x hx) (hi y hy) ((C.mono v) hxy)).le
  refine ⟨⟨C.force v,m.poly.W,C.flight v,m.flight,hs,?_,hW.symm,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · rw [m.duration,Wave.Cut.duration,hb]
  · rw [h₀,neg_one_mul,neg_sub]; rfl
  · have hh' := different hp (hh 0 ⟨le_rfl,hp⟩).continuousAt (Regular.smooth a b le_rfl).continuousAt
    rcases le_or_gt (deriv m.poly.W 0) (deriv (C.force v) 0) with hn|hn
    · rcases hl.eq_or_lt with he'|hlp
      · obtain ⟨x,hx,hy⟩ := exists_between hp
        by_cases hu : deriv (C.force v) x = deriv m.poly.W x
        · have hq := hcur x ⟨he'.symm.trans_lt hx,hy⟩ ((Regular.high a b hx.le).trans_eq hu.symm)
          exact different_of_curvatures ⟨hx,hy⟩ ((hm x hx.le).trans_lt hq).ne'
        exact hh' ⟨x,⟨hx.le,hy⟩,hu⟩
      obtain ⟨x,hx,hy⟩ := exists_between (lt_min hp hlp)
      exact hh' ⟨x,⟨hx.le,hy.trans_le (min_le_left _ _)⟩,
        (hinit hn _ ⟨hx,hy.le.trans (min_le_right _ _)⟩).ne'⟩
    exact hh' ⟨0,⟨le_rfl,hp⟩,hn.ne⟩
  · exact fun x hx => ((hg x hx).differentiableAt.sub (hf x hx.1)).continuousAt.continuousWithinAt
  · exact fun x hx => (hg x (Ioo_subset_Icc_self hx)).differentiableAt
  · exact fun x hx => hf x hx.1.le
  · exact fun x hx => mul_pos C.pos (h.force _ (C.inner ⟨hx.1,hx.2.trans_le (min_le_left _ _)⟩))
  intro hn
  have hi : ∀ x ∈ Icc 0 l, deriv m.poly.W x ≤ deriv (C.force v) x := by
    rintro x ⟨hx,hy⟩
    rcases hx.eq_or_lt with rfl|hx
    · exact hn
    exact (hinit hn x ⟨hx,hy⟩).le
  let w := Shape.of_derivatives (h := H) hl hi
    (hdec.mono (fun _ hx => ⟨hx.1,hx.2.le.trans (min_le_left _ _)⟩))
    (fun _ hx => Regular.high a b (hl.trans hx.1))
    (fun _ hx _ => ⟨hh _ ⟨hl.trans hx.1,hx.2⟩,Regular.smooth a b (hl.trans hx.1)⟩)
    (fun _ hx hh => ⟨(hcur _ hx hh).le,(hm _ (hl.trans hx.1.le)).le⟩)
  exact ⟨w,concavity (fun x hx => (C.fd ⟨hl.trans hx.1,hx.2⟩).differentiableAt) hdec⟩

theorem Right.test (h : Right q.toWave γ K d) (e : Left p.toWave γ) (he : p.z r ≤ q.z r)
    (ht : t ∈ Ioo 0 r) (a : 0 < m.c.coeff.a₁) (b : m.poly.defect < 0)
    (hz : q.z t = m.wave.z t) (hw : q.toWave.J t = m.wave.J t) :
    Nonempty (Test (-1) (q.S (q.U t)) (m.wave.S 0)) :=
  h.reference_test (h.reference e he) ht a b hz hw

end FourCycles.Cubic.Reflected
