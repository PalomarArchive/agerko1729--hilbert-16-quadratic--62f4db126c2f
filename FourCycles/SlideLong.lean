module

public import FourCycles.ShotDivergence

@[expose] public section

/-!
# Duration near a stationary turn

In the decreasing height coordinate the distance to the stationary
point plus the sum of the two speeds grows at most exponentially
with elapsed duration. A turn close to rest therefore has large
duration before it can reach any fixed smaller height.
-/

namespace FourCycles.Slide
open Response Set Filter
open scoped Topology
noncomputable section

variable {H d C a : ℝ} {c : Perko.Chart} {s : Side c}

structure Slow (s : Side c) (H d C : ℝ) : Prop where
  lower : 0 < d
  upper : d < H
  pos : 0 < C
  friction : ∀ x ∈ Ioo d H, (s.a x)⁻¹ ≤ C
  force : ∀ x ∈ Ioo d H, -s.b x/s.a x ≤ C*(H-x)

theorem slow_end (hH : 0 < H) (ha : DifferentiableAt ℝ s.a H) (hb : DifferentiableAt ℝ s.b H)
    (ha' : 0 < s.a H) (hb' : s.b H=0) : ∃ d C, Slow s H d C := by
  let q := fun t => s.b t/s.a t
  let C := max ((s.a H)⁻¹) (deriv q H)+1
  have hd : (s.a H)⁻¹ < C := (le_max_left _ _).trans_lt (lt_add_one _)
  have he : deriv q H < C := (le_max_right _ _).trans_lt (lt_add_one _)
  have hp := (inv_pos.mpr ha').trans hd
  have hu : DifferentiableAt ℝ q H := hb.div ha ha'.ne'
  have hv := hu.hasDerivAt.tendsto_slope.mono_left (nhdsLT_le_nhdsNE H)
  have hz : q H=0 := by simp [q,hb']
  have hh : ∀ᶠ x in 𝓝[<] H, (s.a x)⁻¹ ≤ C ∧ -s.b x/s.a x ≤ C*(H-x) := by
    filter_upwards [((ha.continuousAt.inv₀ ha'.ne').eventually_lt continuousAt_const hd).filter_mono
      nhdsWithin_le_nhds,hv.eventually (eventually_lt_nhds he),self_mem_nhdsWithin] with x hx hf hg
    rw [slope_def_field,hz,sub_zero] at hf
    have h := (div_lt_iff_of_neg (sub_neg.mpr hg)).mp hf
    rw [neg_div]; exact ⟨hx.le,by unfold q at h; linarith⟩
  obtain ⟨j,hj,hv'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hh
  obtain ⟨d,hd,hd'⟩ := exists_between (max_lt hj hH)
  have hf (x : ℝ) (hx : x ∈ Ioo d H) := hv' ⟨((le_max_left j 0).trans_lt hd).trans hx.1,hx.2⟩
  exact ⟨d,C,(le_max_right j 0).trans_lt hd,hd',hp,fun x hx => (hf x hx).1,fun x hx => (hf x hx).2⟩

private theorem travel_rate {f p n : ℝ} (hf : 0 < f) (hp : 0 < p) (hn : 0 < n) (hi : f⁻¹ ≤ C) :
    -(-f*(1/p+1/n))⁻¹ ≤ C*(p+n) := by
  have he : -(-f*(1/p+1/n))⁻¹=f⁻¹*(p*n/(p+n)) := by field_simp;ring
  rw [he]
  apply le_trans _ (mul_le_mul_of_nonneg_right hi (add_pos hp hn).le)
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hf).le
  apply (div_le_iff₀ (add_pos hp hn)).mpr
  nlinarith only [sq_nonneg p,sq_nonneg n,mul_pos hp hn]

theorem Slow.estimate (h : Slow s H d C) (ha : a ∈ Ioo d H) {M τ : ℝ → ℝ} {E : ℝ}
    (w : s.Data M τ E a) : H-d ≤ Real.exp (C*τ E)*(H-a) := by
  let v := w.v
  have hv : v.h=a := w.height
  have hd : d ∈ Ioo 0 v.h := ⟨h.lower,ha.1.trans_eq hv.symm⟩
  let b := v.t d
  have hb : b ∈ Ioo 0 (τ E) :=
    ⟨v.stop ▸ v.decreasing (Ioo_subset_Icc_self hd) ⟨v.pos.le,le_rfl⟩ hd.2,
      v.start ▸ v.decreasing ⟨le_rfl,v.pos.le⟩ (Ioo_subset_Icc_self hd) hd.1⟩
  let F := fun t => H-v.X t+(v.p t+v.n t)
  have hc : ContinuousOn F (Icc 0 b) :=
    ((continuousOn_const.sub v.X_cont).add (v.speed_cont.1.add v.speed_cont.2)).mono
      (Icc_subset_Icc_right hb.2.le)
  have subst' (t : ℝ) (ht : t ∈ Ioo 0 b) : ∃ e, HasDerivAt F e t ∧ e ≤ C*F t := by
    have ht' : t ∈ Ioo 0 (τ E) := ⟨ht.1,ht.2.trans hb.2⟩
    have hx := v.X_interior ht'
    have hx' : v.X t ∈ Ioo d H := by
      refine ⟨lt_of_not_ge fun hn => ht.2.not_ge ?_,(hx.2.trans_eq hv).trans ha.2⟩
      exact (v.decreasing.antitoneOn (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hd) hn).trans_eq
        (v.TX (Ioo_subset_Icc_self ht'))
    obtain ⟨hn,hp⟩ := v.velocities (Ioo_subset_Ioc_self ht')
    have hh := hn.trans hp
    have h₁ : HasDerivAt (v.p+v.n) (v.force (v.X t)) t := by
      apply ((v.speed_derivatives ht').1.add (v.speed_derivatives ht').2).congr_deriv
      field_simp;ring
    have h₂ := (v.X_deriv ht').const_sub H
    refine ⟨_,h₂.add h₁,?_⟩
    have h₃ := h.friction _ hx'
    rw [←w.drag] at h₃
    have h₄ := travel_rate (v.damping _ (Ioo_subset_Ioc_self hx)) hh hn h₃
    have h₅ := h.force _ hx'
    rw [←w.drag,←w.force] at h₅
    change v.force (v.X t) ≤ _ at h₅
    change -(v.rate (v.X t))⁻¹ ≤ _ at h₄
    unfold F
    linarith only [h₄,h₅]
  let g := fun t : ℝ => Real.exp (C*(b-t))
  have gd (t : ℝ) : HasDerivAt g (-C*g t) t := by
    apply (((hasDerivAt_id' t).const_sub b).const_mul C).exp.congr_deriv
    unfold g;ring
  have hf : AntitoneOn (g*F) (Icc 0 b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      ((show ContinuousOn g _ from fun t _ => (gd t).continuousAt.continuousWithinAt).mul hc)
    · rw [interior_Icc]
      intro t ht
      obtain ⟨e,he,_⟩ := subst' t ht
      exact ((gd t).mul he).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro t ht
    obtain ⟨e,he,h₁⟩ := subst' t ht
    rw [((gd t).mul he).deriv]
    have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ g t from (Real.exp_pos _).le)
    linarith only [h₂]
  have hi := hf ⟨le_rfl,hb.1.le⟩ ⟨hb.1.le,le_rfl⟩ hb.1.le
  have he : v.X b=d := v.XT (Ioo_subset_Icc_self hd)
  simp only [Pi.mul_apply,F,g,sub_self,mul_zero,Real.exp_zero,one_mul,sub_zero,
    he,v.Xstop,hv,v.speed_stop.1,v.speed_stop.2,add_zero] at hi
  have hv' := v.velocities (Ioo_subset_Ioc_self hb)
  exact (le_trans (by linarith only [hv'.1,hv'.2]) hi).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hb.2.le h.pos.le))
      (sub_pos.mpr ha.2).le)

theorem Slow.long (h : Slow s H d C) (hs : ∀ a ∈ Ioo 0 H, Active s a) (t : ℝ) :
    ∃ a ∈ Ioo 0 H, t < (graph s).path.t a := by
  have hp : 0 < (H-d)/Real.exp (C*t) := div_pos (sub_pos.mpr h.upper) (Real.exp_pos _)
  obtain ⟨a,ha,ha'⟩ := exists_between (max_lt h.upper (sub_lt_self H hp))
  have hda := (le_max_left _ _).trans_lt ha
  have hh : H-a < (H-d)/Real.exp (C*t) := by linarith only [(le_max_right _ _).trans_lt ha]
  have hv : a ∈ Ioo 0 H := ⟨h.lower.trans hda,ha'⟩
  let p := hs a hv
  have hg := h.estimate ⟨hda,ha'⟩ p.datum
  rw [p.index.τ_eq] at hg
  have hf := ((lt_div_iff₀ (Real.exp_pos _)).mp hh).trans_le hg
  rw [mul_comm (H-a)] at hf
  exact ⟨a,hv,lt_of_mul_lt_mul_left (Real.exp_lt_exp.mp
    (lt_of_mul_lt_mul_right hf (sub_pos.mpr ha').le)) h.pos.le⟩

end
end FourCycles.Slide
