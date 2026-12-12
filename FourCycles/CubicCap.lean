module

public import FourCycles.CubicNeutral

@[expose] public section

/-!
# The two continuous comparisons of §4.3

On admissible measured data these are the three-piece comparisons
of Theorems 4.8 and 4.11. Continuity follows from the polynomial
response limits, including at a pole or vanishing section force.
-/

noncomputable section

namespace FourCycles.Cubic.Cap

open Set Filter Closure Strip
open Motion (Point)
open scoped Topology

variable {t z T : ℝ}

def star (x : Point) := TStar x.1
def neutral (x : Point) := zStar x.1
def limitZ (x : Point) := zZero x.1
def limitT (x : Point) := zeroT x.1 x.2.1
def limitG (x : Point) := zeroG x.1 x.2.1

theorem star_cont (ht : 0 < t) : ContinuousAt star (t, z, T) :=
  (TStar_cont ht).comp_of_eq continuousAt_fst rfl

theorem neutral_cont : Continuous neutral := Strip.star_cont.comp continuous_fst
theorem limitZ_cont : Continuous limitZ := zZero_cont.comp continuous_fst

theorem limitT_cont (hz : 0 < z) (hu : z < 1) : ContinuousAt limitT (t, z, T) :=
  (zeroT_cont (t := t) hz hu).comp_of_eq (continuousAt_fst.prodMk continuousAt_snd.fst) rfl

theorem limitG_cont (hz : 0 < z) (hu : z < 1) : ContinuousAt limitG (t, z, T) :=
  (zeroG_cont (t := t) hz hu).comp_of_eq (continuousAt_fst.prodMk continuousAt_snd.fst) rfl

def onStrip (x : Point) : ℝ := by
  classical
  exact if x ∈ strip then Motion.response x else limitG x

theorem onStrip_eq {x : Point} (h : x ∈ strip) : onStrip x = Motion.response x := by
  simp only [onStrip, ite_eq_left h]

theorem onStrip_star (ht : 0 < t) : onStrip (t, zStar t, TStar t) = zeroG t (zStar t) := by
  have hn : (t, zStar t, TStar t) ∉ strip := by
    intro h
    rcases (allowed ht).mp h with h | h
    · exact (lt_irrefl _ h.1.2)
    · exact (lt_irrefl _ h.1.1)
  simp only [onStrip, ite_eq_right hn, limitG]

theorem onStrip_cont_star (ht : 0 < t) : ContinuousAt onStrip (t, zStar t, TStar t) := by
  classical
  unfold ContinuousAt
  rw [onStrip_star ht]
  have hz := (endpoints ht).1
  have hu := zStar_lt_one t
  exact (G_star ht).if ((limitG_cont hz hu).continuousWithinAt (s := stripᶜ))

def upperFit (x : Point) : Point :=
  (x.1, min (za x.1 x.2.2) (max (zb x.1 x.2.2) x.2.1), x.2.2)

def affineFit (x : Point) : Point := (x.1, affineInverse (x.1, x.2.2), x.2.2)

def ordinary (x : Point) :=
  if TStar x.1 < x.2.2 then onStrip (upperFit x) else onStrip (affineFit x)

def K (t z T : ℝ) := ordinary (t, z, T)

theorem upper_strip (ht : 0 < t) (hT : TStar t < T) : upperFit (t, z, T) ∈ strip := by
  apply (allowed ht).mpr
  left
  apply (ordinary_inverse ht hT).mpr
  exact ⟨le_min (inv_order ht hT).le (le_max_left _ _), min_le_left _ _⟩

theorem affine_strip (ht : 0 < t) (hT : T ∈ Ioo 0 (TStar t)) : affineFit (t, z, T) ∈ strip := by
  obtain ⟨hz, he⟩ := low_spec ht hT
  apply (allowed ht).mpr
  right
  exact ⟨hz, he.le, he.symm.trans_lt (reflected_hits ht hz).2⟩

theorem upper_eq (ht : 0 < t) (hT : TStar t < T) :
    ordinary (t, z, T) = Motion.response (upperFit (t, z, T)) := by
  rw [ordinary, ite_eq_left hT, onStrip_eq (upper_strip ht hT)]

theorem affine_eq (ht : 0 < t) (hT : T ∈ Ioo 0 (TStar t)) :
    ordinary (t, z, T) = Chart.Edge.affine.G (t, affineInverse (t, T)) := by
  rw [ordinary, ite_eq_right hT.2.not_gt, onStrip_eq (affine_strip ht hT)]
  change Motion.response (t, affineInverse (t, T), T) =
    Motion.response (t, affineInverse (t, T), Ta t (affineInverse (t, T)))
  rw [(low_spec ht hT).2]

theorem regular_eq (ht : 0 < t) (hT : TStar t < T) (hz : z ∈ Icc (zb t T) (za t T)) :
    ordinary (t, z, T) = Motion.response (t, z, T) := by
  rw [upper_eq ht hT, upperFit, max_eq_right hz.1, min_eq_right hz.2]

theorem pole_eq (ht : 0 < t) (hT : TStar t < T) (hz : z ≤ zb t T) :
    ordinary (t, z, T) = Motion.response (t, zb t T, T) := by
  rw [upper_eq ht hT, upperFit, max_eq_left hz, min_eq_right (inv_order ht hT).le]

theorem upper_star (t z : ℝ) : upperFit (t, z, TStar t) = (t, zStar t, TStar t) := by
  simp only [upperFit, za, zb, inv_star, min_eq_left (le_max_left _ _)]

theorem affine_star (t z : ℝ) : affineFit (t, z, TStar t) = (t, zStar t, TStar t) := by
  simp only [affineFit, affineInverse_star]

theorem ordinary_star (ht : 0 < t) : ordinary (t, z, TStar t) = zeroG t (zStar t) := by
  rw [ordinary, ite_eq_right (lt_irrefl _), affine_star, onStrip_star ht]

theorem upper_cont (ht : 0 < t) (hT : TStar t ≤ T) : ContinuousAt upperFit (t, z, T) := by
  have h (e : Chart.Edge) : ContinuousAt (invGraph e) (t, T) := by
    rcases hT.eq_or_lt with he | hi
    · rw [← he]; exact high_star e ht
    · exact (inv_smooth e ht hi).continuousAt
  have hh (e : Chart.Edge) : ContinuousAt (fun x : Point => invGraph e (x.1, x.2.2)) (t, z, T) :=
    (h e).comp_of_eq (continuousAt_fst.prodMk continuousAt_snd.snd) rfl
  exact continuousAt_fst.prodMk (((hh .affine).min ((hh .pole).max continuousAt_snd.fst)).prodMk_nhds
    continuousAt_snd.snd)

theorem affine_cont (ht : 0 < t) (hT : 0 < T) : ContinuousAt affineFit (t, z, T) := by
  have h : ContinuousAt (fun x : Point => affineInverse (x.1, x.2.2)) (t, z, T) :=
    (affineInverse_cont ht hT).comp_of_eq (continuousAt_fst.prodMk continuousAt_snd.snd) rfl
  exact continuousAt_fst.prodMk (h.prodMk continuousAt_snd.snd)

theorem ordinary_cont (ht : 0 < t) (hT : 0 < T) : ContinuousAt ordinary (t, z, T) := by
  rcases lt_trichotomy (TStar t) T with hl | he | hr
  · obtain ⟨q⟩ := (upper_strip (z := z) ht hl).1.exists_match
    have hd := (Motion.response_smooth (u := upperFit (t, z, T)) q).continuousAt.comp (upper_cont ht hl.le)
    apply hd.congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.eventually_const_lt ht,
      (star_cont ht).eventually_lt continuousAt_snd.snd hl] with u hu hu'
    exact upper_eq hu hu'
  · subst T
    have h₁ := (onStrip_cont_star ht).comp_of_eq (upper_cont (z := z) ht le_rfl) (upper_star t z)
    have h₂ := (onStrip_cont_star ht).comp_of_eq (affine_cont (z := z) ht hT) (affine_star t z)
    unfold ContinuousAt
    rw [ordinary_star ht]
    unfold ContinuousAt at h₁ h₂
    simp only [Function.comp_apply, upper_star, affine_star, onStrip_star ht] at h₁ h₂
    exact (h₁.mono_left inf_le_left).if (h₂.mono_left inf_le_left)
  · obtain ⟨q⟩ := (affine_strip (z := z) ht ⟨hT, hr⟩).1.exists_match
    have hd := (Motion.response_smooth (u := affineFit (t, z, T)) q).continuousAt.comp (affine_cont ht hT)
    apply hd.congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.eventually_const_lt ht, continuousAt_snd.snd.eventually_const_lt hT,
      continuousAt_snd.snd.eventually_lt (star_cont ht) hr] with u hu hu' hu''
    rw [ordinary, ite_eq_right (show ¬ TStar u.1 < u.2.2 from hu''.not_gt)]
    exact onStrip_eq (affine_strip hu ⟨hu', hu''⟩)

def lowerEdge (x : Point) :=
  if x.2.1 < neutral x then Chart.Edge.affine.G (x.1, x.2.1) else limitG x

def middle := {x : Point | neutral x < x.2.1 ∧ x.2.1 < limitZ x ∧ x.2.2 < limitT x}

def reflected (x : Point) : ℝ := by
  classical
  exact if x ∈ middle then Motion.response x else lowerEdge x

def R (t z T : ℝ) := reflected (t, z, T)

/-- The comparisons needed from §4.3. To the right of
the zero-force endpoint no test of the first response is necessary.
The affine endpoint is included on the open reflected strip. -/
def higher (t z T : ℝ) : Prop :=
  (z = zStar t → TStar t < T) ∧ (z = zZero t → 0 < T) ∧
    (z ∈ Ioo (zStar t) (zZero t) → Ta t z ≤ T)

theorem middle_mem (ht : 0 < t) (h : higher t z T) (hx : (t, z, T) ∈ middle) :
    (t, z, T) ∈ lowerStrip := by
  have hz : z ∈ Ioo (zStar t) (zZero t) := ⟨hx.1, hx.2.1⟩
  exact ⟨⟨ht, hz⟩, h.2.2 hz, hx.2.2⟩

theorem middle_nhds (ht : 0 < t) (hx : (t, z, T) ∈ middle) : middle ∈ 𝓝 (t, z, T) := by
  have hz : 0 < z := (endpoints ht).1.trans hx.1
  have hu : z < 1 := hx.2.1.trans (endpoints ht).2.2
  filter_upwards [neutral_cont.continuousAt.eventually_lt continuousAt_snd.fst hx.1,
    continuousAt_snd.fst.eventually_lt limitZ_cont.continuousAt hx.2.1,
    continuousAt_snd.snd.eventually_lt (limitT_cont hz hu) hx.2.2] with u h₁ h₂ h₃
  exact ⟨h₁, h₂, h₃⟩

theorem outside (ht : 0 < t) (hz : 0 < z) (hu : z < 1) (h : higher t z T)
    (hx : (t, z, T) ∉ middle)
    (hn : z ∈ Ioo (zStar t) (zZero t) → T ≠ zeroT t z) :
    middleᶜ ∈ 𝓝 (t, z, T) := by
  rcases lt_or_ge z (zStar t) with hl | hl
  · have he : ∀ᶠ u : Point in 𝓝 (t, z, T), u.2.1 < neutral u :=
      continuousAt_snd.fst.eventually_lt neutral_cont.continuousAt hl
    exact he.mono (fun u hu hi => hu.not_ge hi.1.le)
  rcases lt_or_ge (zZero t) z with hr | hr
  · have he : ∀ᶠ u : Point in 𝓝 (t, z, T), limitZ u < u.2.1 :=
      limitZ_cont.continuousAt.eventually_lt continuousAt_snd.fst hr
    exact he.mono (fun u hu hi => hu.not_ge hi.2.1.le)
  have h₀ : zeroT t z < T := by
    rcases hl.eq_or_lt with he | hl
    · rw [← he, zeroT_star ht]; exact h.1 he.symm
    rcases hr.eq_or_lt with he | hr
    · rw [he, zeroT_end ht]; exact h.2.1 he
    exact lt_of_le_of_ne (le_of_not_gt (fun he => hx ⟨hl, hr, he⟩)) (hn ⟨hl, hr⟩).symm
  have he : ∀ᶠ u : Point in 𝓝 (t, z, T), limitT u < u.2.2 :=
    (limitT_cont hz hu).eventually_lt continuousAt_snd.snd h₀
  exact he.mono (fun u hu hi => hu.not_ge hi.2.2.le)

/-- The ordinary affine limit agrees with the zero-force boundary
at the neutral asymmetry. -/
theorem affineG_star (ht : 0 < t) :
    Tendsto Chart.Edge.affine.G (𝓝[ordinarySet] (t, zStar t)) (𝓝 (zeroG t (zStar t))) := by
  have hl : Tendsto (fun p : ℝ × ℝ => Ta p.1 p.2) (𝓝[ordinarySet] (t, zStar t)) (𝓝 (TStar t)) :=
    (Ta_star ht).mono_left (nhdsWithin_mono _ subset_union_left)
  have hr : Tendsto (fun p : ℝ × ℝ => (p.1, p.2, Ta p.1 p.2)) (𝓝[ordinarySet] (t, zStar t))
      (𝓝[strip] (t, zStar t, TStar t)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨continuousWithinAt_fst.prodMk_nhds (continuousWithinAt_snd.prodMk_nhds hl), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact (allowed hp.1).mpr (Or.inl ⟨hp.2, (ordinary_hits hp.1 hp.2).2.2.le, le_rfl⟩)
  exact (G_star ht).comp hr

theorem lower_cont (ht : 0 < t) (hz : 0 < z) (hu : z < 1) : ContinuousAt lowerEdge (t, z, T) := by
  have hpr : ContinuousAt (fun x : Point => (x.1, x.2.1)) (t, z, T) :=
    continuousAt_fst.prodMk continuousAt_snd.fst
  rcases lt_trichotomy z (zStar t) with hl | he | hr
  · have h := ((ordinary_hits ht ⟨hz, hl⟩).1.response_smooth.continuousAt.comp_of_eq hpr rfl)
    apply h.congr_of_eventuallyEq
    have hi : ∀ᶠ x : Point in 𝓝 (t, z, T), x.2.1 < neutral x :=
      continuousAt_snd.fst.eventually_lt neutral_cont.continuousAt hl
    filter_upwards [hi] with x hx
    exact ite_eq_left hx
  · subst z
    have h₁ : ∀ᶠ u : Point in 𝓝 (t, zStar t, T), 0 < u.1 := continuousAt_fst.eventually_const_lt ht
    have h₂ : ∀ᶠ u : Point in 𝓝 (t, zStar t, T), 0 < u.2.1 := continuousAt_snd.fst.eventually_const_lt hz
    let s := {x : Point | x.2.1 < neutral x}
    have hi : Tendsto (fun x : Point => (x.1, x.2.1)) (𝓝[s] (t, zStar t, T))
        (𝓝[ordinarySet] (t, zStar t)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hpr.continuousWithinAt, ?_⟩
      filter_upwards [self_mem_nhdsWithin,
        h₁.filter_mono nhdsWithin_le_nhds,
        h₂.filter_mono nhdsWithin_le_nhds] with x hx ht hz
      exact ⟨ht, hz, hx⟩
    unfold ContinuousAt
    rw [show lowerEdge (t, zStar t, T) = zeroG t (zStar t) from ite_eq_right (lt_irrefl _)]
    exact ((affineG_star ht).comp hi).if ((limitG_cont hz hu).continuousWithinAt (s := sᶜ))
  · apply (limitG_cont hz hu).congr_of_eventuallyEq
    have hi : ∀ᶠ x : Point in 𝓝 (t, z, T), neutral x < x.2.1 :=
      neutral_cont.continuousAt.eventually_lt continuousAt_snd.fst hr
    filter_upwards [hi] with x hx
    exact ite_eq_right hx.not_gt

theorem reflected_middle {x : Point} (hx : x ∈ middle) : reflected x = Motion.response x := by
  simp only [reflected, ite_eq_left hx]

theorem reflected_edge {x : Point} (hx : x ∉ middle) : reflected x = lowerEdge x := by
  simp only [reflected, ite_eq_right hx]

theorem reflected_zero {x : Point} (hx : x ∉ middle) (hz : neutral x ≤ x.2.1) :
    reflected x = limitG x := by
  rw [reflected_edge hx, lowerEdge, ite_eq_right hz.not_gt]

theorem reflected_affine {x : Point} (hz : x.2.1 < neutral x) :
    reflected x = Chart.Edge.affine.G (x.1, x.2.1) := by
  rw [reflected_edge (show x ∉ middle from fun h => hz.not_ge h.1.le), lowerEdge, ite_eq_left hz]

theorem middle_zero_limit (ht : 0 < t) (hz : z ∈ Ioo (zStar t) (zZero t)) :
    𝓝[middle] (t, z, zeroT t z) ≤ 𝓝[lowerStrip] (t, z, zeroT t z) := by
  let x := (t, z, zeroT t z)
  have h := reflected_hits ht hz
  have hT : ContinuousAt (fun u : Point => Ta u.1 u.2.1) x :=
    h.1.local_graph.1.continuousAt.comp_of_eq (continuousAt_fst.prodMk continuousAt_snd.fst) rfl
  have he : ∀ᶠ u : Point in 𝓝 x, Ta u.1 u.2.1 < u.2.2 := hT.eventually_lt continuousAt_snd.snd h.2
  have hh : ∀ᶠ u : Point in 𝓝 x, 0 < u.1 := continuousAt_fst.eventually_const_lt ht
  refine le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_)
  filter_upwards [self_mem_nhdsWithin, hh.filter_mono nhdsWithin_le_nhds,
    he.filter_mono nhdsWithin_le_nhds] with u hu ht hT
  exact ⟨⟨ht, hu.1, hu.2.1⟩, hT.le, hu.2.2⟩

theorem reflected_cont (ht : 0 < t) (hz : 0 < z) (hu : z < 1) (h : higher t z T) :
    ContinuousAt reflected (t, z, T) := by
  classical
  by_cases hi : (t, z, T) ∈ middle
  · obtain ⟨q⟩ := lower_match (middle_mem ht h hi)
    apply (Motion.response_smooth q).continuousAt.congr_of_eventuallyEq
    filter_upwards [middle_nhds ht hi] with x hx
    exact reflected_middle hx
  by_cases hb : z ∈ Ioo (zStar t) (zZero t) ∧ T = zeroT t z
  · obtain ⟨hb, rfl⟩ := hb
    have he : lowerEdge (t, z, zeroT t z) = zeroG t z := ite_eq_right hb.1.not_gt
    have hs := (lower_cont (T := zeroT t z) ht hz hu).tendsto
    rw [he] at hs
    unfold ContinuousAt
    rw [reflected_edge hi, he]
    exact ((G_zero ht hb).mono_left (middle_zero_limit ht hb)).if
      (p := fun x => x ∈ middle) (hs.mono_left inf_le_left)
  · apply (lower_cont ht hz hu).congr_of_eventuallyEq
    filter_upwards [outside ht hz hu h hi (fun hz he => hb ⟨hz, he⟩)] with x hx
    exact reflected_edge hx

end FourCycles.Cubic.Cap
