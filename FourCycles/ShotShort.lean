module

public import FourCycles.ShotEnergy

@[expose] public section

/-! # Shrinking a passage to a simple rest point -/
namespace FourCycles.Slide
open Set Filter
open scoped Topology
noncomputable section

variable {F : Field} {w : Plane} {m s : ℝ}

theorem short_near {b : ℝ} (hb : 0 < b) {U : Set Plane} (hU : U ∈ 𝓝 w)
    (hm : w.2=m) (h₀ : (F.eval w).2=0) (hv : 0 < s*acc F w) :
    ∀ᶠ y in 𝓝 w, Y s y < s*m → ∀ p : Shot F y m,
      p.d < b ∧ ∀ t ∈ Icc 0 p.d, p.z t ∈ U := by
  obtain ⟨δ,hδ,h⟩ := F.uniform_step (isCompact_singleton (x := w))
  obtain ⟨z,hz,ho⟩ := h w (mem_singleton _)
  obtain ⟨f,J,hJ,d,hd,he,hf⟩ := F.analytic_flow hδ.le ho
  rw [hz] at hJ he
  have ht (t : ℝ) (ht : t ∈ Icc 0 δ) : t ∈ Ioo (-d) (δ+d) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hsm (t : ℝ) (hu : t ∈ Icc 0 δ) := ((hf _ (mem_of_mem_nhds hJ)).2 t (ht t hu)).1
  have hmem : ∀ᶠ p in 𝓝 (w,(0:ℝ)), f p ∈ U := by
    apply (hsm 0 ⟨le_rfl,hδ.le⟩).continuousAt.eventually_mem
    rw [(hf _ (mem_of_mem_nhds hJ)).1]
    exact hU
  obtain ⟨A,hA,C,hC,hs⟩ := mem_nhds_prod_iff.mp hmem
  obtain ⟨e,he',hec⟩ := Metric.mem_nhds_iff.mp hC
  have hzero : (V s F ∘ z) 0=0 := by simp [V,hz,h₀]
  have hdv : 0 < deriv (V s F ∘ z) 0 := by rw [(acc_d (ho 0 ⟨le_rfl,hδ.le⟩)).deriv,hz]; exact hv
  have hj : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < (V s F ∘ z) u := by
    filter_upwards [(eventually_nhdsWithin_sign_eq_of_deriv_pos hdv hzero).filter_mono
      nhdsWithin_le_nhds,self_mem_nhdsWithin] with x hx h'
    rwa [sign_pos (sub_pos.mpr h'),sign_eq_one_iff] at hx
  obtain ⟨k,hk,hv'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hj
  obtain ⟨t,ht₀,ht'⟩ := exists_between (lt_min (lt_min hb hδ) (lt_min he' hk))
  simp only [lt_min_iff] at ht'
  have sub : Icc 0 t ⊆ Icc 0 δ := Icc_subset_Icc_right ht'.1.2.le
  have hu : StrictMonoOn (Y s ∘ z) (Icc 0 t) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun u hu => (row_d (s := s) (ho u (sub hu))).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro u hu
    rw [(row_d (ho u (sub (Ioo_subset_Icc_self hu)))).deriv]
    exact hv' ⟨hu.1,hu.2.trans ht'.2.2⟩
  have htop : t ∈ Icc 0 δ := ⟨ht₀.le,ht'.1.2.le⟩
  have hw : s*m < Y s (f (w,t)) := by
    rw [he t htop]
    simpa only [Function.comp_apply,hz,Y,hm] using hu ⟨le_rfl,ht₀.le⟩ ⟨ht₀.le,le_rfl⟩ ht₀
  have hc : ContinuousAt (fun x => Y s (f (x,t))) w :=
    continuousAt_const.mul (((hsm t htop).continuousAt.comp_of_eq
      (continuousAt_id.prodMk continuousAt_const) rfl).snd)
  filter_upwards [hA,hJ,hc.eventually_const_lt hw] with y hy hj hy' ha p
  have agree (u : ℝ) (hup : u ∈ Icc 0 p.d) (hu : u ≤ t) : p.z u=f (y,u) := by
    exact Field.segment_unique (g := fun x => f (y,x)) (fun x hx => p.ode x ⟨hx.1,hx.2.trans hup.2⟩)
      (fun x hx => ((hf y hj).2 x (ht x (sub ⟨hx.1,hx.2.trans hu⟩))).2)
      (p.start.trans (hf y hj).1.symm) ⟨hup.1,le_rfl⟩
  have hlt : p.d < t := by
    by_contra! hle
    have hh := (p.travel ha).monotoneOn ⟨ht₀.le,hle⟩ ⟨p.pos.le,le_rfl⟩ hle
    simp only [Function.comp_apply,agree t ⟨ht₀.le,hle⟩ le_rfl,Y,p.endrow] at hh
    exact hy'.not_ge hh
  refine ⟨hlt.trans ht'.1.1,?_⟩
  intro u hu
  rw [agree u hu (hu.2.trans hlt.le)]
  have hcu : u ∈ C := hec (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hu.1]
    exact (hu.2.trans_lt hlt).trans ht'.2.1)
  exact hs (show (y,u) ∈ A ×ˢ C from ⟨hy,hcu⟩)

end
end FourCycles.Slide
