module

public import FourCycles.Blowup
public import FourCycles.NestAnnulus
public import FourCycles.MarkPersistence

@[expose] public section

/-! # Returns on the entire punctured disk of a marked orbit -/

namespace FourCycles.Confinement
open Set Filter Rotation
open scoped Topology
noncomputable section
variable {F : Field} {m : Plane}

theorem speed_eq_scale (hm : F.eval m = 0) (u : Plane) {r : ℝ} (hr : r ≠ 0) :
    Rotation.speed (F.about m) (r • u) = Rotation.speed (zoom F m r) u := by
  have hw (a b : Plane) : wedge (r • a) (r • b) = r^2 * wedge a b := by simp [wedge]; ring
  have hs (a : Plane) : square (r • a) = r^2 * square a := by simp [square]; ring
  unfold Rotation.speed
  rw [Field.eval_about,zoom_eval,hm,zero_add,hw,hs,← mul_neg, mul_left_comm 2]
  exact mul_div_mul_left _ _ (pow_ne_zero _ hr)

theorem puncture_speed {K : Set Plane} (hc : IsCompact K) (hm : m ∈ F.good)
    (h : Turns (F.about m) (K \ {0})) (hx : (K \ {0}).Nonempty) :
    ∃ c > (0:ℝ), ∀ z ∈ K \ {0}, c ≤ |Rotation.speed (F.about m) z| := by
  obtain ⟨B,hB⟩ := hc.isBounded.subset_closedBall (0:Plane)
  let D := Icc 0 B ×ˢ Metric.sphere (0 : Plane) 1 ∩ (fun v : ℝ × Plane => v.1 • v.2) ⁻¹' K
  have hD : IsCompact D := (isCompact_Icc.prod (isCompact_sphere 0 1)).inter_right
    (hc.isClosed.preimage (continuous_fst.smul continuous_snd))
  let s (w : ℝ × Plane) := |Rotation.speed (zoom F m w.1) w.2|
  have lift (z : Plane) (hz : z ∈ K \ {0}) :
      ∃ w ∈ D, s w = |Rotation.speed (F.about m) z| := by
    have hn : z ≠ 0 := hz.2
    obtain ⟨u,hu,he⟩ := normalized_vector z hn
    have hb : ‖z‖ ≤ B := by simpa using hB hz.1
    refine ⟨(‖z‖,u),⟨⟨⟨norm_nonneg _,hb⟩,hu⟩,?_⟩,?_⟩
    · change ‖z‖ • u ∈ K
      rw [← he]
      exact hz.1
    · have h' := speed_eq_scale hm.1 u (norm_ne_zero_iff.mpr hn)
      rw [← he] at h'
      exact congrArg abs h'.symm
  obtain ⟨z,hz⟩ := hx
  obtain ⟨w,hw,_⟩ := lift z hz
  have hu (v : ℝ × Plane) (hv : v ∈ D) : v.2 ≠ 0 := by
    intro he
    have hd := hv.1.2
    simp [he] at hd
  have hs : ContinuousOn s D := by
    have ht : Continuous (fun v : ℝ × Plane => -wedge v.2 ((zoom F m v.1).eval v.2)) := by
      unfold zoom dilatePoly Field.eval Poly.eval wedge
      fun_prop
    exact (ht.continuousOn.div (by unfold square; fun_prop)
      (fun v hv => (mul_pos (by norm_num) (square_pos (hu v hv))).ne')).abs
  obtain ⟨v,hv,hmin⟩ := hD.exists_isMinOn ⟨w,hw⟩ hs
  have hn : 0 < s v := by
    unfold s
    by_cases h0 : v.1 = 0
    · rw [h0,Rotation.speed,zoom_zero]
      have hne := right_ne_zero_of_mul (good_rotation hm (hu v hv)).ne'
      exact abs_pos.mpr (div_ne_zero (neg_ne_zero.mpr hne)
        (mul_ne_zero (by norm_num) (square_pos (hu v hv)).ne'))
    · rw [← speed_eq_scale hm.1 v.2 h0]
      have hne := smul_ne_zero h0 (hu v hv)
      exact abs_pos.mpr (div_ne_zero (neg_ne_zero.mpr (h _ ⟨hv.2,hne⟩))
        (mul_ne_zero (by norm_num) (square_pos hne).ne'))
  refine ⟨s v,hn,fun x hx => ?_⟩
  obtain ⟨u,hu,he⟩ := lift x hx
  rw [← he]
  exact hmin hu

theorem puncture_hit {K : Set Plane} (hc : IsCompact K) (hi : (F.about m).Traps K)
    (hm : m ∈ F.good) (h : Turns (F.about m) (K \ {0})) {x : Plane} (hx : x ∈ K) (hx' : x ∈ ray) :
    ∃ y ∈ K ∩ ray, (F.about m).FirstHit ray x y := by
  have hx0 : x ∈ K \ {0} := ⟨hx,fun he => hx'.1.ne' (congrArg Prod.fst he)⟩
  obtain ⟨c,hc',hcb⟩ := puncture_speed hc hm h ⟨x,hx0⟩
  let T := 1+Real.pi/c
  have hT : 0 < T := by unfold T; positivity
  obtain ⟨z,hz,hd⟩ := (F.about m).long_arc hc hi hx T
  have hk (t : ℝ) (ht : t ∈ Icc 0 T) : z t ∈ K \ {0} := by
    refine ⟨hi hd (hz.symm ▸ hx) t ht,fun hn => ?_⟩
    have hh : (F.about m).ArcODE (fun _ => 0) 0 t := by
      intro u hu
      simpa [hm.1] using hasDerivAt_const u (0:Plane)
    have he := Field.segment_unique_left (fun v hv => hd v ⟨hv.1,hv.2.trans ht.2⟩)
      hh hn (left_mem_Icc.mpr ht.1)
    exact hx0.2 (hz.symm.trans he)
  obtain ⟨v,hv,hvr⟩ := h.crosses hc' hcb hd hk
  have hder : HasDerivAt (fun t => (z t).2) ((F.about m).eval x).2 0 := by
    rw [← hz]; exact (hd 0 ⟨le_rfl,hT.le⟩).snd
  have he : ∀ᶠ t in 𝓝[≠] (0:ℝ), (z t).2 ≠ 0 := hder.eventually_ne (h.transverse hx0 hx')
  obtain ⟨d,hd',hnear⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp he)
  have hlow : ∀ t, 0 < t → z t ∈ ray → d ≤ t := by
    intro t ht hr
    by_contra! hh
    have hdist : dist t 0 < d := by simpa [Real.dist_eq,abs_of_pos ht] using hh
    exact hnear hdist ht.ne' hr.2
  have hcont : ContinuousOn z (Icc d T) :=
    fun t ht => (hd t ⟨hd'.le.trans ht.1,ht.2⟩).continuousAt.continuousWithinAt
  have hcp : IsCompact (Icc d T ∩ z ⁻¹' closedRay) :=
    isCompact_Icc.of_isClosed_subset
      (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_closedRay) inter_subset_left
  obtain ⟨u,⟨hu,hur⟩,hmin⟩ :=
    hcp.exists_isLeast ⟨v,⟨hlow v hv.1 hvr,hv.2⟩,hvr.1.le,hvr.2⟩
  have hu' := hd'.trans_le hu.1
  have hk' := hk u ⟨hu'.le,hu.2⟩
  refine ⟨z u,⟨hk'.1,mem_ray hur (h.ne hk')⟩,u,hu',z,hz,rfl,
    fun t ht => hd t ⟨ht.1,ht.2.trans hu.2⟩,?_⟩
  intro t ht hh
  exact ht.2.not_ge (hmin ⟨⟨hlow t ht.1 hh,ht.2.le.trans hu.2⟩,hh.1.le,hh.2⟩)

structure HasRay (F : Field) (m : Plane) (x : ℝ) : Prop where
  pos : 0 < x
  pos' : 0 < rayReturn F m x
  start : (F.eval (launch m x)).2 ≠ 0
  stop : (F.eval (launch m (rayReturn F m x))).2 ≠ 0
  hit : F.FirstHit (markRay m) (launch m x) (launch m (rayReturn F m x))

theorem HasRay.regular {x : ℝ} (h : HasRay F m x) (he : F.eval m = 0) :
    AnalyticAt ℝ (rayReturn F m) x ∧
    ∀ᶠ y in 𝓝 x, 0 < rayReturn F m y ∧
      F.FirstHit (markRay m) (launch m y) (launch m (rayReturn F m y)) :=
  rayReturn_regular he h.pos h.pos' h.start h.stop h.hit

theorem disk_return {Γ : Orbit} (hp : F.PeriodicOrbit Γ) (hs : Surrounds Γ m)
    (he : F.eval m = 0) (ht : F.T (1,0) = 0) {b : ℝ} (hb : 0 < b)
    (hm : launch m b ∈ Γ) : ∀ x ∈ Ioc 0 b, HasRay F m x := by
  obtain ⟨z,hz,hmo,⟨T,hT,hper⟩,rfl⟩ := hp
  let L : Loop F := ⟨z,hz,hmo,T,hT,hper⟩
  let B := Perko.Chart.frame
  obtain ⟨v⟩ := NestAnnulus.radius L ht he hs
  have heq := NestAnnulus.unique_hit L ht he hs v.pos hb v.hit hm
  let K := (fun z => z - m) '' B.chords L
  have hc : IsCompact K := (B.chords_compact L).image (continuous_id.sub continuous_const)
  have hk {z : Plane} : z ∈ K ↔ m + z ∈ B.chords L := by
    constructor
    · rintro ⟨p, hp, rfl⟩
      simpa using hp
    · exact fun h => ⟨m + z, h, by simp⟩
  have htrap : (F.about m).Traps K := by
    intro z a b hz h t ht'
    exact hk.mpr ((B.arc_chords_iff ht L (Field.about_arc hz) ht').mpr (hk.mp h))
  have hturn : Turns (F.about m) (K \ {0}) := by
    intro p hp
    have hne : m+p ≠ m := by simpa using hp.2
    have hh := right_ne_zero_of_mul (B.chords_angular ht L hs he (hk.mp hp.1) hne).ne'
    simpa only [Field.eval_about,add_sub_cancel_left] using hh
  have hg := enclosed_good (L := L) hs he
  have hn {x : ℝ} (hx : 0 < x) (hmem : (x,(0:ℝ)) ∈ K) :
      (F.eval (launch m x)).2 ≠ 0 := by
    have hno : (x,(0:ℝ)) ≠ 0 := fun h => hx.ne' (congrArg Prod.fst h)
    simpa only [Field.eval_about,launch] using hturn.transverse ⟨hmem,hno⟩ ⟨hx,rfl⟩
  intro x hx
  have hin : (x,(0:ℝ)) ∈ K := hk.mpr ((v.interval x hx.1.le).mpr (heq.symm ▸ hx.2))
  obtain ⟨⟨y,w⟩,⟨hy,hy',hw⟩,hh⟩ := puncture_hit hc htrap hg hturn hin ⟨hx.1,rfl⟩
  change w = 0 at hw
  subst w
  have hret := Field.about_hit hh
  have hr := rayReturn_eq hy' hret
  refine ⟨hx.1,hr.symm ▸ hy',hn hx.1 hin,?_,?_⟩
  · rw [hr]; exact hn hy' hy
  · rw [hr]; exact hret

theorem periodic_inside {Γ : Orbit} (hp : F.PeriodicOrbit Γ) (hg : m ∈ F.good)
    (ht : F.T (1,0) = 0) {x : ℝ} (hx : launch m x ∈ Γ) : Surrounds Γ m := by
  let B := Perko.Chart.frame
  obtain ⟨z,hz,hmo,⟨T,hT,hper⟩,he⟩ := hp
  let L : Loop F := ⟨z,hz,hmo,T,hT,hper⟩
  obtain ⟨a,ha,hs⟩ := L.encloses
  have heq : a = m := by
    by_contra hn
    have hi := good_opposite (enclosed_good hs ha) hg hn
    have hp' : F.PeriodicOrbit (range L.z) := ⟨z,hz,hmo,⟨T,hT,hper⟩,rfl⟩
    have h := rotation_aligned hp' hs ha B ht (he.symm ▸ hx)
    have hrot : F.rotation (launch m x) B.v = F.Y.dx m := by
      rw [← B.slope_eq ht,show B.y (launch m x) = B.y m by simp [B],B.slope_eq ht]
      simp [B,Perko.Chart.frame,Field.rotation,Poly.tangent]
    rw [hrot] at h
    exact hi.not_ge h.le
  exact he ▸ heq ▸ hs

theorem periodic_fixed {Γ : Orbit} (hp : F.PeriodicOrbit Γ) (hs : Surrounds Γ m)
    (he : F.eval m = 0) (ht : F.T (1,0) = 0) {b : ℝ} (hb : 0 < b) (hm : launch m b ∈ Γ) :
    rayReturn F m b = b := by
  have h := disk_return hp hs he ht hb hm b ⟨hb,le_rfl⟩
  have hh := h.hit.mem_orbit hp hm
  obtain ⟨z,hz,hmo,⟨T,hT,hper⟩,rfl⟩ := hp
  exact NestAnnulus.unique_hit ⟨z,hz,hmo,T,hT,hper⟩ ht he hs h.pos' hb hh hm

theorem HasRay.orbit {x : ℝ} (h : HasRay F m x) (he : F.eval m = 0)
    (hf : rayReturn F m x = x) :
    ∃ Γ, Γ ∩ markRay m = {launch m x} ∧ ReturnAt F Γ (rayReturn F m) x := by
  obtain ⟨hc,hh⟩ := h.regular he
  have hhit := h.hit
  rw [hf] at hhit
  obtain ⟨Γ,hΓ,hi⟩ := hhit.periodic ⟨x,h.pos,rfl⟩
  have hm : launch m x ∈ Γ ∩ markRay m := by rw [hi]; exact mem_singleton _
  have hr : x ∈ Ioo 0 (x+1) := ⟨h.pos,lt_add_one x⟩
  refine ⟨Γ,hi,hΓ,hf,hc.contDiffAt,launch m,0,x+1,hr,hm.1,
    ((launch_analytic m).of_le le_top).contDiffOn,(launch_injective m).injOn,?_,?_⟩
  · rw [(launch_deriv m x).deriv]
    simpa [wedge] using h.start
  · have hval : rayReturn F m x ∈ Ioo 0 (x+1) := by rw [hf]; exact hr
    filter_upwards [hh,hc.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hval)] with y hy hret
    obtain ⟨T,hT,z,h₀,h₁,hode,hno⟩ := hy.2
    exact ⟨hret,T,hT,z,h₀,h₁,hode,fun t ht he => hno t ht (image_mono Ioo_subset_Ioi_self he)⟩


end
end FourCycles.Confinement
