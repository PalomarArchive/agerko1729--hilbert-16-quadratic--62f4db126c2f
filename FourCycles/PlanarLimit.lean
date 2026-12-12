module

public import FourCycles.SwingLimit

@[expose] public section

/-! # Kinetic limits with two converging force parameters -/
namespace FourCycles.Shooting.Planar
open Set Filter
open scoped Topology NNReal
noncomputable section

variable {a : ℝ → ℝ} {b : Plane → ℝ → ℝ} {A h E : ℝ}
    {r : ℕ → Plane} {p : Plane} {y : ℕ → ℝ}

theorem shadow (v : ∀ n, Leg a (b (r n)) (y n))
    (hy : ∀ n, y n ∈ Ioc 0 A) (hp : Tendsto r atTop (𝓝 p)) (hh : Tendsto y atTop (𝓝 h))
    (he : Tendsto (fun n => (v n).u 0) atTop (𝓝 E))
    (ha : ContinuousOn a (Icc 0 A)) (hb : ContinuousOn (Function.uncurry b) (univ ×ˢ Icc 0 A)) :
    ∃ z : Shadow a (b p) h E, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoUniformly (fun n x => (v (φ n)).flat (clip A x)) z.f atTop := by
  have hA := ((hy 0).1.trans_le (hy 0).2).le
  have hr (n : ℕ) : r n ∈ insert p (range r) := mem_insert_of_mem _ (mem_range_self n)
  have hh' := isClosed_Icc.mem_of_tendsto hh (Eventually.of_forall fun n => Ioc_subset_Icc_self (hy n))
  obtain ⟨k,hk⟩ := (isCompact_Icc.image_of_continuousOn ha.nnnorm).bddAbove
  obtain ⟨l,hl⟩ := ((hp.isCompact_insert_range.prod
    (isCompact_Icc (a := (0:ℝ)) (b := A))).image_of_continuousOn
    (hb.nnnorm.mono (fun _ hx => ⟨mem_univ _,hx.2⟩))).bddAbove
  let K := max A.toNNReal (max k l)
  have hK : A ≤ (K:ℝ) := (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr (le_max_left _ _))
  have hbound (n : ℕ) := (v n).bounds (hy n).1 ((hy n).2.trans hK) (by
    intro x hx
    have hx' := Icc_subset_Icc_right (hy n).2 hx
    exact ⟨(hk ⟨x,hx',rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hl ⟨(r n,x),⟨hr n,hx'⟩,rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))⟩)
  obtain ⟨z,φ,hφ,hc,hz⟩ := ascoli hA (fun n => (hbound n).1) (fun n => (hbound n).2)
  let f := fun n x => (v (φ n)).flat (clip A x)
  have hr' := hp.comp hφ.tendsto_atTop
  have hy' := hh.comp hφ.tendsto_atTop
  have hm : Tendsto (fun n => f n (y (φ n))) atTop (𝓝 (z h)) :=
    hz.tendsto_comp hc.continuousAt hy'
  have hz₀ : z h = 0 := by
    apply tendsto_nhds_unique hm
    apply tendsto_const_nhds.congr'
    filter_upwards with n
    rw [show f n (y (φ n)) = (v (φ n)).flat (clip A (y (φ n))) from rfl,
      clip_eq (Ioc_subset_Icc_self (hy _)),(v _).flat_eq (right_mem_Icc.mpr (hy _).1.le),(v _).zero]
  have hz₁ : z 0 = E := by
    apply tendsto_nhds_unique (hz.tendsto_at 0)
    apply (he.comp hφ.tendsto_atTop).congr'
    filter_upwards with n
    rw [clip_eq (left_mem_Icc.mpr hA),(v _).flat_eq (left_mem_Icc.mpr (hy _).1.le)]
    rfl
  have hn (x : ℝ) : 0 ≤ z x := ge_of_tendsto (hz.tendsto_at x)
    (Eventually.of_forall (fun n => ((hbound (φ n)).1 _).1))
  let D := fun (q : Plane × Plane) => a (clip A q.2.1)*speed q.2.2 + b q.1 (clip A q.2.1)
  have hD : Continuous D := by
    have h₁ : Continuous (fun q : Plane × Plane => clip A q.2.1) :=
      (clip_lip A).continuous.comp continuous_snd.fst

    exact ((ha.comp_continuous h₁ (fun _ => clip_mem hA _)).mul (speed_cont.comp continuous_snd.snd)).add
      (hb.comp_continuous (continuous_fst.prodMk h₁) (fun _ => ⟨mem_univ _,clip_mem hA _⟩))
  let g := fun n x => (clip A x,f n x)
  let w := fun x => (clip A x,z x)
  have ht : TendstoUniformly g w atTop := by
    rw [Metric.tendstoUniformly_iff] at hz ⊢
    intro ε hε
    filter_upwards [hz ε hε] with n hn x
    exact max_lt (by simpa [w,g] using hε) (hn x)
  have ht' := Confinement.compose_limit (K := Icc 0 A ×ˢ Icc 0 ((1+2*(K:ℝ)^2)^2))
    (isCompact_Icc.prod isCompact_Icc) (fun n x => ⟨clip_mem hA x,(hbound (φ n)).1 _⟩) ht hr' hD
  have hd (x : ℝ) (hx : x ∈ Ioo 0 h) : HasDerivAt z (a x*speed (z x)+b p x) x := by
    obtain ⟨s,hs,hs'⟩ := exists_between hx.2
    have hd : ∀ᶠ n in atTop, ∀ t ∈ Ioo 0 s, HasDerivAt (f n) (D (r (φ n),g n t)) t := by
      filter_upwards [hy'.eventually (eventually_gt_nhds hs')] with n hn t ht
      have h₀ : t ∈ Ioo 0 (y (φ n)) := ⟨ht.1,ht.2.trans hn⟩
      have h₁ : t ∈ Ioo 0 A := ⟨ht.1,h₀.2.trans_le (hy _).2⟩
      have h₂ : f n =ᶠ[𝓝 t] (v (φ n)).flat := by
        filter_upwards [Icc_mem_nhds h₁.1 h₁.2] with x hx
        exact congrArg (v (φ n)).flat (clip_eq hx)
      simpa only [D,g,clip_eq (Ioo_subset_Icc_self h₁),h₂.eq_of_nhds] using
        ((v (φ n)).flat_d h₀).congr_of_eventuallyEq h₂
    have hd' := hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo ht'.tendstoUniformlyOn hd
      (fun t _ => hz.tendsto_at t) ⟨hx.1,hs⟩
    have ht : x ∈ Icc 0 A := ⟨hx.1.le,hx.2.le.trans hh'.2⟩
    simpa only [D,w,clip_eq ht] using hd'
  exact ⟨⟨z,hc,hn,hz₁,hz₀,hd⟩,φ,hφ,hz⟩

theorem realize {L H : ℕ → ℝ} {F : ℝ} (v : ∀ n, Swing a (b (r n)) (L n) (H n))
    (hv : ∀ n, (v n).h ≤ A) (hp : Tendsto r atTop (𝓝 p))
    (he : Tendsto L atTop (𝓝 E)) (hf : Tendsto H atTop (𝓝 F)) (he' : 0<E) (hf' : 0<F)
    (ha : ∀ x ∈ Icc 0 A, ContinuousAt a x)
    (hb : ∀ u x, x ∈ Icc 0 A → ContinuousAt (Function.uncurry b) (u,x))
    (hs : Signs a (b p) A) : ∃ w : Swing a (b p) E F, w.h ≤ A := by
  obtain ⟨q,hq,φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq
    (show ∀ n, (v n).h ∈ Icc 0 A from fun n => ⟨(v n).pos.le,hv n⟩)
  have hc : ContinuousOn a (Icc 0 A) := fun _ hx => (ha _ hx).continuousWithinAt
  have hd : ContinuousOn (Function.uncurry b) (univ ×ˢ Icc 0 A) :=
    fun _ hx => (hb _ _ hx.2).continuousWithinAt
  have hm (n : ℕ) : (v (φ n)).h ∈ Ioc 0 A := ⟨(v _).pos,hv _⟩
  have hu : Tendsto (fun n => (v (φ n)).u.u 0) atTop (𝓝 E) := by
    exact (he.comp hφ.tendsto_atTop).congr' (Eventually.of_forall fun n => (v _).first.symm)
  have hj : Tendsto (fun n => (v (φ n)).v.u 0) atTop (𝓝 F) := by
    exact (hf.comp hφ.tendsto_atTop).congr' (Eventually.of_forall fun n => (v _).last.symm)
  obtain ⟨u,_⟩ := shadow (fun n => (v (φ n)).u) hm (hp.comp hφ.tendsto_atTop) ht hu hc.neg hd
  obtain ⟨z,_⟩ := shadow (fun n => (v (φ n)).v) hm (hp.comp hφ.tendsto_atTop) ht hj hc hd
  obtain ⟨w,hw⟩ := hs.realize hq he' hf' u z
    (fun _ hx => ha _ (Icc_subset_Icc_right hq.2 hx))
    (fun _ hx => (hb _ _ (Icc_subset_Icc_right hq.2 hx)).comp
      (continuousAt_const.prodMk continuousAt_id))
  exact ⟨w,hw.trans_le hq.2⟩

end
end FourCycles.Shooting.Planar
