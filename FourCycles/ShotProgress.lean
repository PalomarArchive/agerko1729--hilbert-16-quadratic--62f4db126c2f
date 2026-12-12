module

public import FourCycles.CompactFlow
public import FourCycles.FlightSlope
public import FourCycles.Transit

@[expose] public section

/-! # First transverse passage out of a restoring strip -/
namespace FourCycles.Slide
open Set Filter
open scoped Topology
noncomputable section

/-- A trajectory from a turning state to the specified horizontal section. -/
structure Shot (F : Field) (w : Plane) (m : ℝ) where
  z : ℝ → Plane
  d : ℝ
  pos : 0 < d
  ode : F.ArcODE z 0 d
  start : z 0 = w
  endrow : (z d).2 = m
  forward : ∀ t ∈ Ioc 0 d, 0 < (m-w.2)*(F.eval (z t)).2

/-- Continuation conditional only on compactness of each uncompleted leg. -/
theorem prolong (F : Field) (w : Plane) {T : ℝ} (hT : 0 < T)
    {K : Set Plane} (hc : IsCompact K) (hw : w ∈ K)
    (stay : ∀ t ∈ Icc 0 T, ∀ z, z 0=w → F.ArcODE z 0 t → z t ∈ K) :
    ∃ z, z 0=w ∧ F.ArcODE z 0 T := by
  obtain ⟨d,hd,hs⟩ := F.uniform_step hc
  have go (n : ℕ) : ∃ z, z 0 = w ∧ F.ArcODE z 0 (min ((n:ℝ)*d) T) := by
    induction n with
    | zero =>
      obtain ⟨z,hz,ho⟩ := hs w hw
      exact ⟨z,hz,fun t ht => ho t ⟨ht.1,by simpa using ht.2.trans ((min_le_left _ _).trans (by simp [hd.le]))⟩⟩
    | succ n ih =>
      obtain ⟨z,hz,ho⟩ := ih
      let b := min ((n:ℝ)*d) T
      have hb : b ∈ Icc 0 T := ⟨le_min (by positivity) hT.le,min_le_right _ _⟩
      obtain ⟨u,hu,hu'⟩ := hs (z b) (stay b hb z hz ho)
      have hshift : F.ArcODE (fun t => u (t-b)) b (b+d) := by
        intro t ht
        have he := hu' (t-b) ⟨by linarith [ht.1],by linarith [ht.2]⟩
        simpa only [Function.comp_def,one_smul] using
          he.scomp (h := fun x : ℝ => x-b) t ((hasDerivAt_id' t).sub_const b)
      obtain ⟨v,hv,hv'⟩ := F.join_arc hb.1 (le_add_of_nonneg_right hd.le) ho hshift (by simp [hu])
      have he : min (((n+1:ℕ):ℝ)*d) T ≤ b+d := by
        unfold b
        rcases le_total ((n:ℝ)*d) T with ht | ht
        · rw [min_eq_left ht]
          calc _ ≤ ((n+1:ℕ):ℝ)*d := min_le_left _ _
               _ = (n:ℝ)*d+d := by simp [add_mul]
        · rw [min_eq_right ht]
          exact (min_le_right _ _).trans (by linarith)
      exact ⟨v,hv.trans hz,fun t ht => hv' t ⟨ht.1,ht.2.trans he⟩⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (T/d)
  simpa only [min_eq_right ((div_lt_iff₀ hd).mp hn).le] using go n

theorem first_bad {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (h₀ : 0 < f a) (h₁ : f b ≤ 0) :
    ∃ x ∈ Ioc a b, f x = 0 ∧ ∀ t ∈ Ico a x, 0 < f t := by
  let k := Icc a b ∩ f ⁻¹' Iic 0
  have hk : IsCompact k := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨x,hx,hm⟩ := hk.exists_isMinOn ⟨b,⟨hab,le_rfl⟩,h₁⟩ continuous_id.continuousOn
  have ha : a < x := hx.1.1.lt_of_ne fun h => h₀.not_ge (h.symm ▸ hx.2)
  have pos (t : ℝ) (ht : t ∈ Ico a x) : 0 < f t := by
    by_contra! h
    exact ht.2.not_ge (hm ⟨⟨ht.1,ht.2.le.trans hx.1.2⟩,h⟩)
  obtain ⟨v,hv,he⟩ := intermediate_value_Icc' ha.le (hc.mono (Icc_subset_Icc_right hx.1.2)) ⟨hx.2,h₀.le⟩
  have hv' : v=x := hv.2.eq_of_not_lt (fun h => (pos v ⟨hv.1,h⟩).ne' he)
  exact ⟨x,⟨ha,hx.1.2⟩,hv' ▸ he,pos⟩

/-- Strict progress follows from acceleration at rest. No extension of
the restoring sign beyond the turning position is needed. -/
theorem outgoing {Y V : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hy : ∀ t ∈ Icc 0 T, HasDerivAt Y (V t) t)
    (hd : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ V t)
    (h₀ : V 0=0) (hp : ∀ t ∈ Icc 0 T, Y 0 ≤ Y t → V t=0 → 0 < deriv V t) :
    ∀ t ∈ Ioc 0 T, 0 < V t := by
  have hh := eventually_nhdsWithin_sign_eq_of_deriv_pos (hp 0 ⟨le_rfl,hT⟩ le_rfl h₀) h₀
  have hu : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < V t := by
    filter_upwards [hh.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht ht'
    rw [sign_pos (sub_pos.mpr ht'),sign_eq_one_iff] at ht
    exact ht
  obtain ⟨a,ha,hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hu
  intro t ht
  by_contra! hn
  obtain ⟨b,hb,hb'⟩ := exists_between (lt_min ha ht.1)
  obtain ⟨u,hu,he,hp'⟩ := first_bad (lt_min_iff.mp hb').2.le
    (fun k hk => (hd k ⟨hb.le.trans hk.1,hk.2.trans ht.2⟩).continuousAt.continuousWithinAt)
    (hsmall ⟨hb,(lt_min_iff.mp hb').1⟩) hn
  have hsub : Icc 0 u ⊆ Icc 0 T := Icc_subset_Icc_right (hu.2.trans ht.2)
  have hv : StrictMonoOn Y (Icc 0 u) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun k hk => (hy k (hsub hk)).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro k hk
    rw [(hy k (hsub (Ioo_subset_Icc_self hk))).deriv]
    rcases lt_or_ge k b with h | h
    · exact hsmall ⟨hk.1,h.trans (lt_min_iff.mp hb').1⟩
    exact hp' k ⟨h,hk.2⟩
  have hpos := hb.trans hu.1
  have he' := Excursion.upcross hpos (fun k hk => hd k (hsub hk))
    (fun k hk => hp k (hsub hk) (hv.monotoneOn ⟨le_rfl,hpos.le⟩ hk hk.1)) h₀.ge
  exact he'.ne' he

end
end FourCycles.Slide
