module

public import FourCycles.RotationCompact
public import FourCycles.ContinuedNest

@[expose] public section

/-!
# The two-cycle bound from neutral curvature

A quadratic clockwise rotation increases the return displacement.
A nonattracting zero moves to a smaller launch, even at a strict
quadratic maximum. In the closed band between two existing orbits
all such returns form a compact family away from parameter zero.
This replaces the piecewise damping amplification in the small
negative-index case of §7.3. Reversing the parameter and the
displacement treats a source with the opposite curvature.
-/

open Set Filter
open scoped Topology
noncomputable section
namespace FourCycles.DoubleParams

variable {p : DoubleParams} {a : Plane} {t x : ℝ}

theorem Moving.gap_derivs {P : ℝ → ℝ} (h : AnalyticAt ℝ P x) :
    deriv (P-id) x = deriv P x - 1 ∧ deriv (deriv (P-id)) x = iteratedDeriv 2 P x := by
  have he : deriv (P-id) =ᶠ[𝓝 x] fun y => deriv P y - 1 := by
    filter_upwards [h.eventually_analyticAt] with y hy
    exact (hy.differentiableAt.hasDerivAt.sub (hasDerivAt_id _)).deriv
  refine ⟨he.eq_of_nhds,?_⟩
  rw [he.deriv_eq,(h.deriv.differentiableAt.hasDerivAt.sub_const 1).deriv,
    iteratedDeriv_succ (n := 1),iteratedDeriv_one]

theorem twist_deriv (he : p.field.eval a = 0) (h : Confinement.HasRay (p.twist t).field a x) :
    fderiv ℝ (p.twistGap a) (t,x) (0,1) = deriv (rayReturn (p.twist t).field a) x - 1 := by
  have hd := (twist_regular_ray he h).1.differentiableAt.hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))
  exact hd.deriv.symm.trans (Moving.gap_derivs (h.regular ((p.twist_stationary t a).mpr he)).1).1

theorem Moving.left_negative {f : ℝ → ℝ} (hf : AnalyticAt ℝ f x) (hz : f x = 0)
    (hd : 0 ≤ deriv f x) (hdd : deriv f x = 0 → deriv (deriv f) x < 0) :
    ∀ᶠ s in 𝓝[<] x, f s < 0 := by
  have h : ∀ᶠ y in 𝓝 x, y < x → 0 < deriv f y := by
    rcases hd.eq_or_lt with hn | hn
    · filter_upwards [eventually_nhdsWithin_sign_eq_of_deriv_neg (hdd hn.symm) hn.symm]
        with y hy hxy
      exact sign_eq_one_iff.mp (hy.trans (sign_pos (sub_pos.mpr hxy)))
    filter_upwards [hf.deriv.continuousAt.eventually_mem (Ioi_mem_nhds hn)] with y hy _
    exact hy
  obtain ⟨l,r,hx,hr⟩ := mem_nhds_iff_exists_Ioo_subset.mp (h.and hf.eventually_analyticAt)
  filter_upwards [Ioo_mem_nhdsLT hx.1] with s hs
  have sub : Icc s x ⊆ Ioo l r := fun _ hy => ⟨hs.1.trans_le hy.1,hy.2.trans_lt hx.2⟩
  have mono : StrictMonoOn f (Icc s x) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun y hy => (hr (sub hy)).2.continuousAt.continuousWithinAt)
    rw [interior_Icc]
    exact fun y hy => (hr (sub (Ioo_subset_Icc_self hy))).1 hy.2
  exact (mono (left_mem_Icc.mpr hs.2.le) (right_mem_Icc.mpr hs.2.le) hs.2).trans_eq hz

theorem Moving.find_upcross {f : ℝ → ℝ} {u v : ℝ} (huv : u < v)
    (ha : ∀ r ∈ Icc u v, AnalyticAt ℝ f r) (hu : f u ≤ 0) (hv : 0 ≤ f v) :
    ∃ r ∈ Icc u v, f r = 0 ∧ 0 ≤ deriv f r := by
  by_contra! h
  have hd (y : ℝ) (hy : y ∈ Icc u v) := (ha y hy).differentiableAt.hasDerivAt.neg
  have hz (y : ℝ) (hy : y ∈ Icc u v) (he : -f y = 0) : 0 < deriv (-f) y := by
    rw [(hd y hy).deriv]
    exact neg_pos.mpr (h y hy (neg_eq_zero.mp he))
  have hh := Excursion.upcross huv (fun y hy => (hd y hy).differentiableAt) hz (neg_nonneg.mpr hu)
  exact hv.not_gt (neg_pos.mp hh)

/-- The terminal parameter admits only attracting orbits. At all
earlier parameters neutral returns have strictly negative curvature. -/
def twistCriterion (p : DoubleParams) (a : Plane) (b : ℝ) : Prop :=
  ∀ t ∈ Icc 0 b, ∀ x > 0, (p.twist t).field.FirstHit (markRay a) (launch a x) (launch a x) →
    1 ≤ deriv (rayReturn (p.twist t).field a) x → t < b ∧
      (deriv (rayReturn (p.twist t).field a) x = 1 → iteratedDeriv 2 (rayReturn (p.twist t).field a) x < 0)

/-- Signed criterion, allowing either direction of the rotation. -/
def signedCriterion (p : DoubleParams) (a : Plane) (s b : ℝ) : Prop :=
  ∀ t ∈ Icc 0 b, ∀ x > 0, (p.twist (s*t)).field.FirstHit (markRay a) (launch a x) (launch a x) →
    0 ≤ s*(deriv (rayReturn (p.twist (s*t)).field a) x-1) → t < b ∧
      (deriv (rayReturn (p.twist (s*t)).field a) x = 1 →
        s*iteratedDeriv 2 (rayReturn (p.twist (s*t)).field a) x < 0)

private def signedGap (p : DoubleParams) (a : Plane) (s t x : ℝ) := s*p.twistGap a (s*t,x)

variable {s : ℝ}

private theorem signed_derivs (he : p.field.eval a = 0)
    (h : Confinement.HasRay (p.twist (s*t)).field a x) :
    let D := signedGap p a s t
    let P := rayReturn (p.twist (s*t)).field a
    AnalyticAt ℝ D x ∧ deriv D x = s*(deriv P x-1) ∧ deriv (deriv D) x = s*iteratedDeriv 2 P x := by
  let P := rayReturn (p.twist (s*t)).field a
  let D := signedGap p a s t
  have hp : AnalyticAt ℝ P x := (h.regular ((p.twist_stationary _ _).mpr he)).1
  have ha : AnalyticAt ℝ (P-id) x := hp.sub analyticAt_id
  have hd : deriv D =ᶠ[𝓝 x] fun y => s*deriv (P-id) y := by
    filter_upwards [ha.eventually_analyticAt] with y hy
    exact (hy.differentiableAt.hasDerivAt.const_mul s).deriv
  exact ⟨analyticAt_const.mul ha,hd.eq_of_nhds.trans (congrArg (s*·) (Moving.gap_derivs hp).1),
    hd.deriv_eq.trans ((ha.deriv.differentiableAt.hasDerivAt.const_mul s).deriv.trans
      (congrArg (s*·) (Moving.gap_derivs hp).2))⟩

namespace Band
variable (B : Band p a) {b : ℝ}

private def ok (s t x : ℝ) : Prop :=
  x ∈ Ioc B.l.r B.h.r ∧ (p.twist (s*t)).field.FirstHit (markRay a) (launch a x) (launch a x) ∧
    0 ≤ s*(deriv (rayReturn (p.twist (s*t)).field a) x-1)

private theorem ok_of_zero (hs : s ≠ 0) (hx : x ∈ Ioc B.l.r B.h.r)
    (h : Confinement.HasRay (p.twist (s*t)).field a x)
    (hf : signedGap p a s t x = 0) (hd : 0 ≤ deriv (signedGap p a s t) x) : B.ok s t x := by
  have he := sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_left hs)
  refine ⟨hx,?_,(signed_derivs B.stationary h).2.1 ▸ hd⟩
  have hh := h.hit
  rwa [he] at hh

private theorem moves_left (hs : s ≠ 0) (hc : p.signedCriterion a s b)
    (ht : t ∈ Icc 0 b) (hk : B.ok s t x) :
    ∃ v ∈ Ioo t b, ∃ y < x, B.ok s v y := by
  obtain ⟨hx,hh,hd⟩ := hk
  let D := signedGap p a s
  have hp := B.l.pos.trans hx.1
  have hzero : D t x = 0 := by simp [D,signedGap,twistGap,rayReturn_eq hp hh]
  have h := twist_ray_of_hit B.stationary B.positive hp hh
  obtain ⟨hb,h₂⟩ := hc t ht x hp hh hd
  obtain ⟨ha,h₁,hdd⟩ := signed_derivs B.stationary h
  have hneg : ∀ᶠ y in 𝓝[<] x, D t y < 0 := by
    apply Moving.left_negative ha hzero (h₁.symm ▸ hd)
    rw [h₁,hdd]
    exact fun h' => h₂ (sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hs))
  have hmul : HasDerivAt (fun v => s*v) s t := by simpa using (hasDerivAt_id t).const_mul s
  have hpair : ContinuousAt (fun w : Plane => (s*w.1,w.2)) (t,x) := by fun_prop
  have hw := hpair.eventually (twist_regular_ray B.stationary h).2
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp hw
  obtain ⟨l,r,hxr,hr⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  have hi : ∀ᶠ y in 𝓝[<] x, y ∈ Ioo (max B.l.r l) x := Ioo_mem_nhdsLT (max_lt hx.1 hxr.1)
  obtain ⟨q,hq,hqx⟩ := (hi.and hneg).exists
  have reg (v : ℝ) (hv : v ∈ U) (y : ℝ) (hy : y ∈ Icc q x) :
      Confinement.HasRay (p.twist (s*v)).field a y :=
    hUV (a := (v,y)) ⟨hv,hr ⟨((le_max_right _ _).trans_lt hq.1).trans_le hy.1,hy.2.trans_lt hxr.2⟩⟩
  have cq : ContinuousAt (fun v => D v q) t :=
    ((twist_regular_ray B.stationary (reg t (mem_of_mem_nhds hU) q ⟨le_rfl,hq.2.le⟩)).1.continuousAt.comp
      (f := fun v => (s*v,q)) (hmul.continuousAt.prodMk continuousAt_const)).const_mul s
  have hpar := twist_increases B.stationary B.positive hp hh
  have hpos : 0 < deriv (fun v => D v x) t := by
    have hv := (differentiableAt_of_deriv_ne_zero hpar.ne').hasDerivAt
    have hu := ((hv.comp t hmul).const_mul s).deriv
    refine lt_of_lt_of_eq ?_ hu.symm
    rw [mul_left_comm,←pow_two]
    exact mul_pos hpar (sq_pos_of_ne_zero hs)
  have pos := eventually_nhdsWithin_sign_eq_of_deriv_pos hpos hzero
  have ex : ∀ᶠ v in 𝓝[>] t, v ∈ Ioo t b ∧ v ∈ U ∧ D v q < 0 ∧ 0 < D v x := by
    filter_upwards [Ioo_mem_nhdsGT hb,nhdsWithin_le_nhds hU,
      (cq.eventually_mem (Iio_mem_nhds hqx)).filter_mono nhdsWithin_le_nhds,
      pos.filter_mono nhdsWithin_le_nhds] with v hv hu h₁ h₂
    rw [sign_pos (sub_pos.mpr hv.1),sign_eq_one_iff] at h₂
    exact ⟨hv,hu,h₁,h₂⟩
  obtain ⟨v,hv,hu,hl,hh⟩ := ex.exists
  obtain ⟨y,hy,heq,hder⟩ := Moving.find_upcross hq.2 (fun y hy => (signed_derivs B.stationary (reg v hu y hy)).1)
    hl.le hh.le
  have hy' := hy.2.lt_of_ne (fun e => hh.ne' (e ▸ heq))
  exact ⟨v,hv,y,hy',B.ok_of_zero hs
    ⟨((le_max_left _ _).trans_lt hq.1).trans_le hy.1,hy.2.trans hx.2⟩ (reg v hu y hy) heq hder⟩

private theorem no_middle_signed (hs : s ≠ 0) (hb : 0 ≤ b) (hc : p.signedCriterion a s b)
    (hx : x ∈ Ioo B.l.r B.h.r) (hfix : rayReturn p.field a x = x) : False := by
  let M := B.outer
  have hM : p.field.PeriodicOrbit (range M.z) := ⟨M.z,M.ode,M.moves,⟨M.T,M.pos,M.per⟩,rfl⟩
  have he := B.stationary
  have hr := Confinement.disk_return hM B.outside he p.chart.hor_T B.h.pos B.h.hit
  have hh := Confinement.periodic_fixed hM B.outside he p.chart.hor_T B.h.pos B.h.hit
  have hzer : (p.twist (s*0)).field = p.field := by rw [mul_zero,twist_zero]; rfl
  have reg (y : ℝ) (hy : y ∈ Icc x B.h.r) : Confinement.HasRay (p.twist (s*0)).field a y := by
    rw [hzer]; exact hr y ⟨(B.l.pos.trans hx.1).trans_le hy.1,hy.2⟩
  have hval (y : ℝ) (h : rayReturn p.field a y = y) : signedGap p a s 0 y = 0 := by
    unfold signedGap twistGap
    rw [hzer,h,sub_self,mul_zero]
  obtain ⟨y,hy,hf,hd⟩ := Moving.find_upcross hx.2 (fun u hu => (signed_derivs he (reg u hu)).1)
    (hval x hfix).le (hval _ hh).ge
  have hok := B.ok_of_zero hs ⟨hx.1.trans_le hy.1,hy.2⟩ (reg y hy) hf hd
  obtain ⟨v,hv,r,_,hmem⟩ := B.moves_left hs hc ⟨le_rfl,hb⟩ hok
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
  have contain (t y : ℝ) (ht : t ∈ Icc v b) (hy : B.ok s t y) :
      (s*t,y) ∈ B.signedReturns s l u := by
    refine ⟨⟨(hspec _).mpr ht,Ioc_subset_Icc_self hy.1⟩,hy.2.1,?_⟩
    rw [twist_deriv he (twist_ray_of_hit he B.positive (B.l.pos.trans hy.1.1) hy.2.1)]
    exact hy.2.2
  obtain ⟨⟨q,z⟩,hgez,hmax⟩ := (B.compact_signed (s := s) hn).exists_isMaxOn
    ⟨(s*v,r),contain v r ⟨le_rfl,hv.2.le⟩ hmem⟩ (continuous_fst.div_const s).continuousOn
  let t := q/s
  have hst : s*t = q := mul_div_cancel₀ _ hs
  have ht : t ∈ Icc v b := (hspec _).mp (hst.symm ▸ hgez.1.1)
  have hp : 0 < t := hv.1.trans_le ht.1
  have hq : q ≠ 0 := hst ▸ mul_ne_zero hs hp.ne'
  have hz := B.l.pos.trans_le hgez.1.2.1
  have hgood : B.ok s t z := by
    unfold ok
    rw [hst]
    obtain ⟨⟨_,hz'⟩,hh,hd⟩ := hgez
    rw [twist_deriv he (twist_ray_of_hit he B.positive hz hh)] at hd
    obtain ⟨L,h₀,hm,_⟩ := Perko.Chart.hit_loop ((p.twist_stationary q a).mpr he) B.positive hz hh
    exact ⟨Ioo_subset_Ioc_self (B.trapped_of_ne hq hz' L hm h₀).1,hh,hd⟩
  obtain ⟨w,hw,y,_,hy⟩ := B.moves_left hs hc ⟨hp.le,ht.2⟩ hgood
  have hle : s*w/s ≤ t := hmax (contain w y ⟨ht.1.trans hw.1.le,hw.2.le⟩ hy)
  rw [mul_div_cancel_left₀ _ hs] at hle
  exact hw.1.not_ge hle

end Band

theorem signed_two {b : ℝ} (ha : 0 < a.2) (hs' : s ≠ 0) (hb : 0 ≤ b) (hc : p.signedCriterion a s b) :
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
    exact B.no_middle_signed hs' hb hc ⟨hij,hjk⟩
      (Confinement.periodic_fixed (hmem j).1.1 (hmem j).2.2 he p.chart.hor_T (r j).pos (hz j))
  rcases lt_or_gt_of_ne (hd (by decide : (0:Fin 3) ≠ 1)) with h₁ | h₁ <;>
    rcases lt_or_gt_of_ne (hd (by decide : (1:Fin 3) ≠ 2)) with h₂ | h₂ <;>
    rcases lt_or_gt_of_ne (hd (by decide : (0:Fin 3) ≠ 2)) with h₃ | h₃ <;>
    first | exact bad h₁ h₂ | exact bad h₂ h₁ | exact bad h₁ h₃ | exact bad h₃ h₁ |
      exact bad h₂ h₃ | exact bad h₃ h₂

theorem twist_two {b : ℝ} (ha : 0 < a.2) (hb : b ∈ Icc 0 1) (hc : p.twistCriterion a b) :
    (p.field.nest a).encard ≤ 2 := by
  apply signed_two ha (s := 1) one_ne_zero hb.1
  simpa only [signedCriterion,one_mul,sub_nonneg,twistCriterion] using hc

theorem primary_of_neutral (H : PrimaryNeutral) : PrimaryBound := by
  intro p a hp hq hQ hl hm _ _ _ _ _
  by_cases he : p.field.eval a = 0
  · exact twist_two (zero_lt_one.trans (hp.1.trans hm)) (Ico_subset_Icc_self (p.reach_bound hp hm.le))
      (fun t ht x hx hh hn => twist_hit H hp hq hQ hl he hm hx ht hh hn)
  have hs : p.field.nest a = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun _ h => he h.2.1)
  simp [hs]

theorem perko_of_neutral (H : PrimaryNeutral) : Perko.PerkoBound :=
  Perko.perko_bound_of_primary (primary_of_neutral H)


end FourCycles.DoubleParams
