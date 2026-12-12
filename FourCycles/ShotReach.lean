module

public import FourCycles.ShotFront

@[expose] public section

/-!
# A faster shot in a mechanical chart

Over a compact strip with positive ordinate the mechanical
velocity is bounded on each finite time interval, since its
derivative is bounded above by a constant times one plus the
oriented ordinate speed. This gives compact continuation.
-/
namespace FourCycles.Slide
open Set
noncomputable section
variable {c : Perko.Chart} {k σ a b m t : ℝ} {v : Plane}

private theorem orient_v (hk : k^2=1) (v : Plane) :
    V σ (oriented c.field k) v=k*V σ c.field v := by
  rw [V,orient_eval hk,V]
  change σ*(k*_)=_
  ring

private theorem orient_weight (hk : k^2=1) {z : ℝ → Plane}
    (h : HasDerivAt z ((oriented c.field k).eval (z t)) t) (hy : 0 < (z t).2) :
    HasDerivAt (fun x => k*weighted c σ (z x))
      (k*drag c (z t).2*V σ (oriented c.field k) (z t)+push c σ (z t).2) t := by
  let g := fun x => t+k*(x-t)
  have hd : HasDerivAt g k t := by
    simpa only [mul_one] using (((hasDerivAt_id' t).sub_const t).const_mul k).const_add t
  have he : g t=t := by simp [g]
  have he' (x : ℝ) : g (g x)=x := by unfold g; linear_combination (x-t)*hk
  have hf : HasDerivAt (z ∘ g) (c.field.eval ((z ∘ g) t)) t := by
    have hi : HasDerivAt z ((oriented c.field k).eval (z t)) (g t) := by rwa [he]
    simpa only [Function.comp_apply,he,orient_eval hk,smul_smul,←pow_two,hk,one_smul]
      using hi.scomp t hd
  have hi := weight_d c σ hf (by simpa only [Function.comp_apply,he] using hy)
  have hv : HasDerivAt (weighted c σ ∘ (z ∘ g))
      (drag c (z t).2*V σ c.field (z t)+push c σ (z t).2) (g t) := by
    simpa only [Function.comp_apply,he] using hi
  have hu := (hv.comp t hd).const_mul k
  simp only [Function.comp_apply,he'] at hu
  apply hu.congr_deriv
  rw [orient_v hk]
  linear_combination push c σ (z t).2*hk

private theorem strip_pos (ha : 0 < a) (hm : 0 < m) {x : ℝ} (hx : x ∈ uIcc a m) : 0 < x :=
  (lt_min ha hm).trans_le hx.1

theorem chart_front (ha : 0 < a) (hm : 0 < m) (hk : k^2=1) (hh : σ*a < σ*m)
    (hy : v.2=a) (hv : 0 < V σ (oriented c.field k) v) :
    Front (oriented c.field k) σ (turn c a) v m := by
  refine ⟨hh,hy,?_,hv,?_⟩
  · rw [orient_v hk,V,turn_rest c ha,mul_zero,mul_zero]
  intro x y hx he hV
  have hn : σ ≠ 0 := by rintro rfl; simp at hh
  have hk' : k ≠ 0 := by rintro rfl; norm_num at hk
  have hr : x.2=y.2 := mul_left_cancel₀ hn he
  have hrow : 0 < x.2 := strip_pos ha hm (between hh hx)
  refine Prod.ext ?_ hr
  rw [orient_v hk,orient_v hk] at hV
  have hu := mul_left_cancel₀ hn (mul_left_cancel₀ hk' hV)
  rw [rhs,rhs,←hr] at hu
  exact mul_right_cancel₀ hrow.ne' (add_right_cancel hu)

private theorem coefficient_bound (ha : 0 < a) (hm : 0 < m) : ∃ H : ℝ, 0 ≤ H ∧
    ∀ x ∈ uIcc a m, k*drag c x ≤ H ∧ push c σ x ≤ H := by
  let f := fun x => max (k*drag c x) (push c σ x)
  have hf : ContinuousOn f (uIcc a m) := by
    intro y hy
    have hn := (strip_pos ha hm hy).ne'
    have hu : ContinuousAt (drag c) y := by
      unfold drag mult Response.Side.weight Perko.Chart.damping
      fun_prop (disch := assumption)
    have hv : ContinuousAt (push c σ) y := by
      unfold push Response.Side.weight Perko.Chart.R Poly.eval
      fun_prop (disch := assumption)
    exact (show ContinuousAt f y from (continuousAt_const.mul hu).max hv).continuousWithinAt
  obtain ⟨y,_,hh⟩ := isCompact_uIcc.exists_isMaxOn ⟨a,left_mem_uIcc⟩ hf
  refine ⟨max 0 (f y),le_max_left _ _,fun x hx => ?_⟩
  exact max_le_iff.mp ((hh hx).trans (le_max_right _ _))

private theorem compact_band (ha : 0 < a) (hm : 0 < m) (hk : k^2=1) (hh : σ*a < σ*m) (U : ℝ) :
    ∃ K : Set Plane, IsCompact K ∧ ∀ z : Plane,
      z.2 ∈ uIcc a m → k*weighted c σ z ∈ Icc 0 U → z ∈ K := by
  have hn : σ ≠ 0 := by rintro rfl; simp at hh
  have hk' : k ≠ 0 := by rintro rfl; norm_num at hk
  let S := uIcc a m ×ˢ Icc 0 U
  let f : Plane → Plane := fun p => (p.2/(k*σ*(side c).weight p.1)-c.g/p.1,p.1)
  have hc : IsCompact S := isCompact_uIcc.prod isCompact_Icc
  have hf : ContinuousOn f S := by
    intro z hz
    have hx := (strip_pos ha hm hz.1).ne'
    have he := mul_ne_zero (mul_ne_zero hk' hn) ((side c).weight_ne z.1)
    have hi : ContinuousAt (fun z : Plane => (side c).weight z.1) z := by
      unfold Response.Side.weight; fun_prop (disch := assumption)
    exact (((continuousAt_snd.div (continuousAt_const.mul hi) he).sub
      (continuousAt_const.div continuousAt_fst hx)).prodMk continuousAt_fst).continuousWithinAt
  refine ⟨f '' S,hc.image_of_continuousOn hf,fun u hu hv => ⟨(u.2,k*weighted c σ u),⟨hu,hv⟩,?_⟩⟩
  have hu' := (strip_pos ha hm hu).ne'
  have hw := (side c).weight_ne u.2
  refine Prod.ext ?_ rfl
  dsimp [f,weighted,Response.Side.v]
  field_simp; ring

theorem chart_reaches (q : Shot (oriented c.field k) (turn c a) m) (ha : 0 < a) (hm : 0 < m)
    (hk : k^2=1) (hh : σ*a < σ*m) (hy : v.2=a) (hv : 0 < V σ (oriented c.field k) v) :
    Nonempty (Shot (oriented c.field k) v m) := by
  let F := oriented c.field k
  let W := fun z => k*weighted c σ z
  have hw {z : Plane} (hpos : 0 < z.2) (hi : 0 < V σ F z) : 0 ≤ W z := by
    have hp := mul_pos (mult_pos c hpos) hi
    rw [show F=oriented c.field k from rfl,orient_v hk] at hp
    unfold W
    rw [weighted_eq c σ hpos]
    linarith only [hp]
  obtain ⟨H,hH,hB⟩ := coefficient_bound (c := c) (k := k) (σ := σ) ha hm
  let U := W v+H*(q.d+(σ*m-σ*a))
  obtain ⟨K,hK,huse⟩ := compact_band (c := c) ha hm hk hh U
  have hu : W v ≤ U := le_add_of_nonneg_right (mul_nonneg hH (add_nonneg q.pos.le (sub_nonneg.mpr hh.le)))
  have hk₀ := huse v (hy.symm ▸ left_mem_uIcc) ⟨hw (hy.symm ▸ ha) hv,hu⟩
  apply (chart_front ha hm hk hh hy hv).reaches q hK hk₀
  intro x hx z hz ho hr
  have hrow (t : ℝ) (ht : t ∈ Icc 0 x) : (z t).2 ∈ uIcc a m := between hh (hr t ht).1
  let f := fun t => H*t+H*Y σ (z t)-W (z t)
  have hd (t : ℝ) (ht : t ∈ Icc 0 x) : DifferentiableAt ℝ f t ∧ 0 ≤ deriv f t := by
    have hj := orient_weight (σ := σ) hk (ho _ ht) (strip_pos ha hm (hrow t ht))
    have hi : HasDerivAt f (H*1+H*V σ F (z t)-(k*drag c (z t).2*V σ F (z t)+push c σ (z t).2)) t :=
      ((((hasDerivAt_id' t).const_mul H).add ((row_d (ho _ ht)).const_mul H)).sub hj)
    refine ⟨hi.differentiableAt,?_⟩
    rw [hi.deriv]
    obtain ⟨h₁,h₂⟩ := hB _ (hrow _ ht)
    have hv' : 0 < V σ F (z t) := (hr _ ht).2
    linarith only [mul_le_mul_of_nonneg_right h₁ hv'.le,h₂]
  have hinc : MonotoneOn f (Icc 0 x) := monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun _ ht => (hd _ ht).1.continuousAt.continuousWithinAt)
    (fun _ ht => (hd _ (interior_subset ht)).1.differentiableWithinAt)
    (fun _ ht => (hd _ (interior_subset ht)).2)
  have ht : x ∈ Icc 0 x := ⟨hx.1,le_rfl⟩
  have hi := hinc ⟨le_rfl,hx.1⟩ ht hx.1
  unfold f at hi
  rw [hz,show Y σ v=σ*a by rw [Y,hy]] at hi
  apply huse (z x) (hrow _ ht)
  refine ⟨hw (strip_pos ha hm (hrow _ ht)) (hr _ ht).2,?_⟩
  change W (z x) ≤ W v+H*(q.d+(σ*m-σ*a))
  linarith only [hi,mul_le_mul_of_nonneg_left (hr _ ht).1.2 hH,mul_le_mul_of_nonneg_left hx.2 hH]

end
end FourCycles.Slide
