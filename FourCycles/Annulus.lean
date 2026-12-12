module

public import FourCycles.AnalyticRay
public import FourCycles.ReturnMultiplier

@[expose] public section

/-!
# A common return between nested cycles

Use a horizontal ray through the marked equilibrium. The return is defined
by the first-hit relation itself. Analyticity is a statement on open
neighborhoods of every point of the launch interval, including its ends.
-/

open Filter Set
open scoped Topology ContDiff

namespace FourCycles

noncomputable section

def launch (m : Plane) (r : ℝ) := m + (r, (0 : ℝ))

def markRay (m : Plane) := launch m '' Ioi 0

/-- Geometric data of a compact annulus sufficient for constructing
the common first return. -/
structure Annulus (F : Field) (m : Plane) where
  a : ℝ
  b : ℝ
  K : Set Plane
  pos : 0 < a
  ab : a < b
  compact : IsCompact K
  traps : F.Traps K
  turns : ∀ z ∈ K, wedge (z - m) (F.eval z) ≠ 0
  segment : ∀ x ∈ Icc a b, launch m x ∈ K
  left : ∃ Γ, F.PeriodicOrbit Γ ∧ Γ ∩ markRay m = {launch m a}
  right : ∃ Γ, F.PeriodicOrbit Γ ∧ Γ ∩ markRay m = {launch m b}

theorem markRay_iff {m z : Plane} : z ∈ markRay m ↔ z - m ∈ Rotation.ray := by
  constructor
  · rintro ⟨r, hr, rfl⟩
    rw [launch, add_sub_cancel_left]
    exact ⟨hr, rfl⟩
  · rintro ⟨hp, he⟩
    refine ⟨(z - m).1, hp, ?_⟩
    unfold launch
    rw [← he]
    change m + (z - m) = z
    abel

theorem launch_injective (m : Plane) : Function.Injective (launch m) := by
  intro x y h
  exact congrArg Prod.fst (add_left_cancel h)

def offset (p : Poly) (m : Plane) : Poly := {p with x := p.dx m, y := p.dy m, c := p.eval m}

/-- Translation of the field so the marked point is the origin. -/
def Field.about (F : Field) (m : Plane) : Field := ⟨offset F.X m, offset F.Y m⟩

@[simp] theorem Field.eval_about (F : Field) (m z : Plane) :
    (F.about m).eval z = F.eval (m + z) := by
  ext <;> dsimp [Field.about, Field.eval, offset, Poly.eval, Poly.dx, Poly.dy] <;> ring

theorem Field.about_arc {F : Field} {m : Plane} {z : ℝ → Plane} {a b : ℝ}
    (hz : (F.about m).ArcODE z a b) : F.ArcODE (fun t => m + z t) a b := by
  intro t ht
  simpa only [Field.eval_about] using (hz t ht).const_add m

theorem Field.about_hit {F : Field} {m x y : Plane}
    (h : (F.about m).FirstHit Rotation.ray x y) :
    F.FirstHit (markRay m) (m + x) (m + y) := by
  obtain ⟨T, hT, z, h₀, h₁, hz, hn⟩ := h
  refine ⟨T, hT, fun t => m + z t, congrArg (m + ·) h₀, congrArg (m + ·) h₁, about_arc hz, ?_⟩
  intro t ht
  rw [markRay_iff, add_sub_cancel_left]
  exact hn t ht

namespace Annulus

variable {F : Field} {m : Plane} (A : Annulus F m)

theorem first_hit (x : ℝ) (hx : x ∈ Icc A.a A.b) :
    ∃ y > 0, launch m y ∈ A.K ∧ F.FirstHit (markRay m) (launch m x) (launch m y) := by
  let K := (fun z => z - m) '' A.K
  have hc : IsCompact K := A.compact.image (continuous_id.sub continuous_const)
  have hk {z : Plane} : z ∈ K ↔ m + z ∈ A.K := by
    constructor
    · rintro ⟨p, hp, rfl⟩
      simpa using hp
    · exact fun h => ⟨m + z, h, by simp⟩
  have htrap : (F.about m).Traps K := by
    intro z a b hz h t ht
    exact hk.mpr (A.traps (Field.about_arc hz) (hk.mp h) t ht)
  have hturn : Rotation.Turns (F.about m) K := by
    intro z hz
    simpa only [Field.eval_about, add_sub_cancel_left] using A.turns (m + z) (hk.mp hz)
  have hin : (x, (0 : ℝ)) ∈ K := hk.mpr (A.segment x hx)
  obtain ⟨⟨y, w⟩, ⟨hy, hpos, he⟩, hret⟩ :=
    hturn.first_hit hc htrap hin ⟨A.pos.trans_le hx.1, rfl⟩
  change w = 0 at he
  subst w
  exact ⟨y, hpos, hk.mp hy, Field.about_hit hret⟩

end Annulus

theorem launch_deriv (m : Plane) (x : ℝ) : HasDerivAt (launch m) (1, 0) x :=
  ((hasDerivAt_id x).prodMk (hasDerivAt_const x 0)).const_add m

theorem launch_analytic (m : Plane) : ContDiff ℝ ω (launch m) := by
  unfold launch
  fun_prop


open Classical in
/-- The first forward intersection with the marked ray, in distance
coordinates. Its value outside the domain of return is immaterial. -/
def rayReturn (F : Field) (m : Plane) (x : ℝ) : ℝ :=
  if h : ∃ y > 0, F.FirstHit (markRay m) (launch m x) (launch m y)
  then h.choose else x

theorem rayReturn_eq {F : Field} {m : Plane} {x y : ℝ} (hy : 0 < y)
    (hh : F.FirstHit (markRay m) (launch m x) (launch m y)) : rayReturn F m x = y := by
  have h : ∃ y > 0, F.FirstHit (markRay m) (launch m x) (launch m y) := ⟨y, hy, hh⟩
  rw [rayReturn, dite_eq_left h]
  exact launch_injective m (h.choose_spec.2.unique hh ⟨_, h.choose_spec.1, rfl⟩ ⟨y, hy, rfl⟩)

/-- On a transverse first-return arc the derivative has the exponential
divergence factor times the ratio of the two normal velocities. -/
theorem rayReturn_arc {F : Field} {m : Plane} {r s T : ℝ} {z : ℝ → Plane}
    (hm : F.eval m = 0) (hr : 0 < r) (hs : 0 < s)
    (hna : (F.eval (launch m r)).2 ≠ 0) (hnb : (F.eval (launch m s)).2 ≠ 0)
    (hT : 0 < T) (h₀ : z 0 = launch m r) (h₁ : z T = launch m s)
    (hz : ∀ t ∈ Icc 0 T, HasDerivAt z (F.eval (z t)) t)
    (hi : ∀ t ∈ Ioo 0 T, z t ∉ markRay m) :
    AnalyticAt ℝ (rayReturn F m) r ∧
      (∀ᶠ x in 𝓝 r, 0 < rayReturn F m x ∧
        F.FirstHit (markRay m) (launch m x) (launch m (rayReturn F m x))) ∧
      deriv (rayReturn F m) r * (F.eval (z T)).2 =
        Real.exp (∫ t in 0..T, F.trace (z t)) * (F.eval (z 0)).2 := by
  let G := F.about m
  let w := fun t => z t - m
  have w₀ : w 0 = (r, 0) := by simp [w, h₀, launch]
  have w₁ : w T = (s, 0) := by simp [w, h₁, launch]
  have hw : ∀ t ∈ Icc 0 T, HasDerivAt w (G.eval (w t)) t := by
    intro t ht
    simpa [w, G] using (hz t ht).sub_const m
  obtain ⟨H⟩ := Rotation.ray_section_flow (F := G) hT hr hs (by simpa [G] using hm) w₀ w₁ hw
    (fun t ht h => hi t ht (markRay_iff.mpr h))
    (by simpa only [G, Field.eval_about, launch] using hna)
    (by simpa only [G, Field.eval_about, launch] using hnb)
  let d : ℝ → Flow.Data := fun t => (Flow.coefficients G, (t, 0))
  have hd : ContDiffAt ℝ ω d r := by unfold d; fun_prop
  let q := fun x => H.flow (d x, H.time (d x))
  let P := fun x => (q x).1
  have ha := H.analytic_end
  have hnear := H.first
  have hdr : (Flow.coefficients G, w 0) = d r := by rw [w₀]
  rw [hdr] at ha hnear
  have hp : AnalyticAt ℝ P r := (ha.contDiffAt.comp r hd).fst.analyticAt
  have hret : ∀ᶠ x in 𝓝 r, 0 < P x ∧ F.FirstHit (markRay m) (launch m x) (launch m (P x)) := by
    filter_upwards [hd.continuousAt.tendsto.eventually hnear, Ioi_mem_nhds hr] with x hh hx
    obtain ⟨⟨h₁, h₂⟩, h'⟩ := hh ⟨hx, rfl⟩
    change G.FirstHit Rotation.ray (x, 0) (q x) at h'
    rw [show q x = (P x, 0) from Prod.ext rfl h₂] at h'
    exact ⟨h₁, Field.about_hit h'⟩
  have he : rayReturn F m =ᶠ[𝓝 r] P := hret.mono fun _ h => rayReturn_eq h.1 h.2
  refine ⟨hp.congr he.symm, ?_, ?_⟩
  · filter_upwards [hret, he] with x h heq
    rwa [heq]
  let ψ := fun p : Plane => m + H.flow (d p.1, p.2)
  let τ := fun x => H.time (d x)
  have ht : τ r = T := by unfold τ; rw [← hdr, H.time_eq]
  have hcτ : DifferentiableAt ℝ τ r := by
    have hc := H.analytic_time
    rw [hdr] at hc
    exact hc.differentiableAt.comp r (hd.differentiableAt (by simp))
  have hseg : uIcc 0 (τ r) = Icc 0 T := by rw [ht, uIcc_of_le hT.le]
  have hsub : uIcc 0 (τ r) ⊆ Ioo (-H.δ) (T + H.δ) := by
    rw [hseg]
    exact fun t ht => ⟨by linarith [ht.1, H.pos], by linarith [ht.2, H.pos]⟩
  have hreg := H.regular
  rw [hdr] at hreg
  have hsol := hd.continuousAt.tendsto.eventually hreg
  have hsm : ∀ t ∈ uIcc 0 (τ r), ContDiffAt ℝ 1 ψ (r, t) := by
    intro t h
    have hf := (hreg.self_of_nhds.2 t (hsub h)).1.contDiffAt (n := 1)
    have hi' : ContDiffAt ℝ 1 (fun p : Plane => (d p.1, p.2)) (r, t) := by
      unfold d
      fun_prop
    exact contDiffAt_const.add (hf.comp (r, t) hi')
  have hode : ∀ t ∈ uIcc 0 (τ r), ∀ᶠ p in 𝓝 (r, t),
      HasDerivAt (fun s => ψ (p.1, s)) (F.eval (ψ p)) p.2 := by
    intro t h
    filter_upwards [prod_mem_nhds hsol (isOpen_Ioo.mem_nhds (hsub h))] with p hh
    have hv := (hh.1.2 _ hh.2).2
    change HasDerivAt _ ((F.about m).eval (H.flow (d p.1, p.2))) p.2 at hv
    rw [Field.eval_about] at hv
    exact hv.const_add m
  have hstart : (fun x => ψ (x, 0)) =ᶠ[𝓝 r] launch m :=
    hsol.mono fun x h => congrArg (m + ·) h.1
  have hend : (fun x => ψ (x, τ x)) =ᶠ[𝓝 r] launch m ∘ P := by
    filter_upwards [hd.continuousAt.tendsto.eventually hnear, Ioi_mem_nhds hr] with x hh hx
    have hq : q x ∈ Rotation.ray := (hh ⟨hx, rfl⟩).1
    exact congrArg (m + ·) (Prod.ext rfl hq.2 : q x = (P x, 0))
  have hflux := Return.passage_flux hsm hode (launch_deriv m r).differentiableAt
    (launch_deriv m (P r)).differentiableAt hp.differentiableAt hcτ hstart hend
  have hval (t : ℝ) (h : t ∈ Icc 0 T) : ψ (r, t) = z t := by
    unfold ψ
    rw [← hdr, H.agrees _ h]
    simp only [w, add_sub_cancel]
  have hint : (∫ t in 0..T, F.trace (ψ (r, t))) = ∫ t in 0..T, F.trace (z t) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hT.le]
    exact fun t h => congrArg F.trace (hval t h)
  have hzT : launch m (P r) = z T := by
    have hfin : ψ (r, τ r) = launch m (P r) := hend.eq_of_nhds
    rw [ht, hval T ⟨hT.le, le_rfl⟩] at hfin
    exact hfin.symm
  rw [he.deriv_eq]
  rw [ht, hint, (launch_deriv _ _).deriv, (launch_deriv _ _).deriv, hzT, ← h₀] at hflux
  simpa [wedge] using hflux

/-- Smoothness extends to a full neighborhood of any launch with a
transverse first return. -/
theorem rayReturn_regular {F : Field} {m : Plane} {r s : ℝ}
    (hm : F.eval m = 0) (hr : 0 < r) (hs : 0 < s)
    (hna : (F.eval (launch m r)).2 ≠ 0) (hnb : (F.eval (launch m s)).2 ≠ 0)
    (hh : F.FirstHit (markRay m) (launch m r) (launch m s)) :
    AnalyticAt ℝ (rayReturn F m) r ∧
      ∀ᶠ x in 𝓝 r, 0 < rayReturn F m x ∧
        F.FirstHit (markRay m) (launch m x) (launch m (rayReturn F m x)) := by
  obtain ⟨T, hT, z, h₀, h₁, hz, hi⟩ := hh
  obtain ⟨ha, hs', _⟩ := rayReturn_arc hm hr hs hna hnb hT h₀ h₁ hz hi
  exact ⟨ha, hs'⟩

namespace Annulus

variable {F : Field} {m : Plane} (A : Annulus F m)

theorem transverse {x : ℝ} (hx : launch m x ∈ A.K) : (F.eval (launch m x)).2 ≠ 0 := by
  have h := A.turns _ hx
  rw [show launch m x - m = (x, 0) from add_sub_cancel_left _ _] at h
  intro hn
  apply h
  simp [wedge, hn]

theorem regular (hm : F.eval m = 0) {x : ℝ} (hx : x ∈ Icc A.a A.b) :
    AnalyticAt ℝ (rayReturn F m) x ∧
      ∀ᶠ y in 𝓝 x, 0 < rayReturn F m y ∧
        F.FirstHit (markRay m) (launch m y) (launch m (rayReturn F m y)) := by
  obtain ⟨y, hy, hK, hhit⟩ := A.first_hit x hx
  exact rayReturn_regular hm (A.pos.trans_le hx.1) hy (A.transverse (A.segment x hx))
    (A.transverse hK) hhit

theorem endpoint {x : ℝ} (hx : x ∈ Icc A.a A.b)
    (h : ∃ Γ, F.PeriodicOrbit Γ ∧ Γ ∩ markRay m = {launch m x}) :
    rayReturn F m x = x := by
  obtain ⟨y, hy, _, hhit⟩ := A.first_hit x hx
  obtain ⟨Γ, hΓ, he⟩ := h
  have hm : launch m x ∈ Γ ∩ markRay m := by rw [he]; exact mem_singleton _
  have hy' : launch m y ∈ Γ ∩ markRay m := ⟨hhit.mem_orbit hΓ hm.1, y, hy, rfl⟩
  rw [he, mem_singleton_iff] at hy'
  exact (rayReturn_eq hy hhit).trans (launch_injective m hy')

end Annulus
namespace Annulus

variable {F : Field} {m : Plane} (A : Annulus F m)

/-- Every fixed point on the interval is the first return of a genuine,
possibly nonisolated, periodic orbit. -/
theorem fixed_orbit (hm : F.eval m = 0) {x : ℝ} (hx : x ∈ Icc A.a A.b)
    (hf : rayReturn F m x = x) :
    ∃ Γ : Orbit, Γ ∩ markRay m = {launch m x} ∧ ReturnAt F Γ (rayReturn F m) x := by
  obtain ⟨hc, hh⟩ := A.regular hm hx
  have hhit := hh.self_of_nhds.2
  have hpos : 0 < x := A.pos.trans_le hx.1
  rw [hf] at hhit
  obtain ⟨Γ, hΓ, he⟩ := hhit.periodic ⟨x, hpos, rfl⟩
  have hmem : launch m x ∈ Γ ∩ markRay m := by rw [he]; exact mem_singleton _
  have hr : x ∈ Ioo 0 (x+1) := ⟨hpos, lt_add_one x⟩
  refine ⟨Γ, he, hΓ, hf, hc.contDiffAt, launch m, 0, x+1, hr, hmem.1,
    ((launch_analytic m).of_le le_top).contDiffOn, (launch_injective m).injOn, ?_, ?_⟩
  · rw [(launch_deriv m x).deriv]
    simpa [wedge] using A.transverse (A.segment x hx)
  · have hval : rayReturn F m x ∈ Ioo 0 (x+1) := by rw [hf]; exact hr
    filter_upwards [hh, hc.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hval)]
      with y hy hret
    obtain ⟨T, hT, z, h₀, h₁, hode, hno⟩ := hy.2
    exact ⟨hret, T, hT, z, h₀, h₁, hode, fun t ht h => hno t ht (image_mono Ioo_subset_Ioi_self h)⟩

/-- One traversal at a zero of the common displacement. -/
theorem fixed_loop (hm : F.eval m = 0) {x : ℝ} (hx : x ∈ Icc A.a A.b)
    (hf : rayReturn F m x = x) :
    ∃ L : Loop F, launch m x ∈ range L.z ∧
      (∀ t ∈ Ioo 0 L.T, L.z t ≠ L.z 0) ∧
      deriv (rayReturn F m) x = Real.exp (∫ t in 0..L.T, F.trace (L.z t)) := by
  obtain ⟨Γ, he, H⟩ := A.fixed_orbit hm hx hf
  obtain ⟨T, hT, z, hz, hp, hΓ, hno, hd⟩ := H.multiplier
  let L : Loop F := ⟨z, hz, ⟨T/2, 0, hno _ ⟨by linarith, by linarith⟩⟩, T, hT, hp⟩
  have hmem : launch m x ∈ Γ ∩ markRay m := by rw [he]; exact mem_singleton _
  exact ⟨L, hΓ.symm ▸ hmem.1, hno, hd⟩

/-- The velocity never becomes radial. Its oriented area with the
radius, and hence the normal velocity at the two hits, retains its sign. -/
theorem deriv_pos (hm : F.eval m = 0) {x : ℝ} (hx : x ∈ Icc A.a A.b) :
    0 < deriv (rayReturn F m) x := by
  obtain ⟨y, hy, hk, T, hT, z, h₀, h₁, hz, hi⟩ := A.first_hit x hx
  have hx' := A.pos.trans_le hx.1
  have hflux := (rayReturn_arc hm hx' hy (A.transverse (A.segment x hx)) (A.transverse hk)
    hT h₀ h₁ hz hi).2.2
  let w := fun t => wedge (z t - m) (F.eval (z t))
  have hw : ∀ t ∈ Icc 0 T, w t ≠ 0 := fun t h =>
    A.turns _ (A.traps hz (h₀.symm ▸ A.segment x hx) t h)
  have hc : ContinuousOn w (Icc 0 T) := by
    have hcont : Continuous (fun p => wedge (p - m) (F.eval p)) := by
      unfold wedge Field.eval Poly.eval
      fun_prop
    exact fun t ht => (hcont.continuousAt.comp (hz t ht).continuousAt).continuousWithinAt
  have he : w 0 = x * (F.eval (z 0)).2 := by simp [w, h₀, launch, wedge]
  have he' : w T = y * (F.eval (z T)).2 := by simp [w, h₁, launch, wedge]
  rcases lt_or_gt_of_ne (hw 0 ⟨le_rfl, hT.le⟩) with hn | hp
  · have hn' : w T < 0 := by
      by_contra! h
      obtain ⟨t, ht, hzero⟩ := intermediate_value_Icc hT.le hc ⟨hn.le, h⟩
      exact hw t ht hzero
    rw [he] at hn
    rw [he'] at hn'
    have ha := neg_of_mul_neg_right hn hx'.le
    have hb := neg_of_mul_neg_right hn' hy.le
    exact pos_of_mul_neg_left (hflux.symm ▸ mul_neg_of_pos_of_neg (Real.exp_pos _) ha) hb.le
  · have hp' : 0 < w T := by
      by_contra! h
      obtain ⟨t, ht, hzero⟩ := intermediate_value_Icc' hT.le hc ⟨h, hp.le⟩
      exact hw t ht hzero
    rw [he] at hp
    rw [he'] at hp'
    have ha := pos_of_mul_pos_right hp hx'.le
    have hb := pos_of_mul_pos_right hp' hy.le
    exact pos_of_mul_pos_left (hflux.symm ▸ mul_pos (Real.exp_pos _) ha) hb.le

theorem strictMono (hm : F.eval m = 0) : StrictMonoOn (rayReturn F m) (Icc A.a A.b) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun _ h => (A.regular hm h).1.continuousAt.continuousWithinAt)
    (fun _ h => A.deriv_pos hm (interior_subset h))

theorem mapsTo (hm : F.eval m = 0) : MapsTo (rayReturn F m) (Icc A.a A.b) (Icc A.a A.b) := by
  intro x hx
  have ha := left_mem_Icc.mpr A.ab.le
  have hb := right_mem_Icc.mpr A.ab.le
  have hmono := (A.strictMono hm).monotoneOn
  exact ⟨(A.endpoint ha A.left).symm.trans_le (hmono ha hx hx.1),
    (hmono hx hb hx.2).trans_eq (A.endpoint hb A.right)⟩

end Annulus

end
end FourCycles
