module

public import FourCycles.AdjacentProfiles

@[expose] public section

/-!
# The two-cycle bound for every negative one-direction index (§7.3)

The sampled slopes are needed only on the physical projection,
where the upper active pole has a definite derivative sign.
-/

open Set
noncomputable section
namespace FourCycles.DoubleParams

variable {p : DoubleParams} {a : Plane} {x : ℝ}

private theorem first_signed {r b : ℝ} (q : Response.Order.Signed b) (p : Response.Order.Varying r)
    (hr : 0 < r) (h : r = b) (hi : PrimaryInput r p.input q.input) (hz : p.z r = q.z r) :
    q.T r < p.T r := by
  subst b
  exact q.first_variation p hr hi hz

namespace RayData

variable {hp : p.regular} (d : p.RayData hp a x)

theorem high_cap (hq : p.q < 0) (ha : 0 < a.2) : -p.q*d.v.rows.h < p.k*p.K := by
  let L := (Conjugacy.same p.field).tour d.w.L
  have hz : L.z = d.w.L.z := by ext t : 1; change d.w.L.z (1*t) = _; rw [one_mul]
  have hpos := Perko.Chart.visit_high (p := p.chart) d.w ha
  have h := projection_cap hp hq L (fun t => by rw [hz]; exact hpos t) (d.v.rows.u d.v.rows.h)
  erw [d.v.rows.uy _ (right_mem_Icc.mpr d.v.rows.lh.le)] at h
  exact h

theorem high_inputs (hq : p.q < 0) (hu : 0 ≤ p.U) (hv : p.V < 0) (hl : p.L < 0)
    (hd : p.PH.d < 0) (ha : 0 < a.2) {v i : ℝ → ℝ} (hm : StrictMonoOn v (Ioo 0 d.time))
    (hi : ∀ t ∈ Ioo 0 d.time, v t ∈ Ioo 1 p.K ∧ i t = p.slope (v t)) :
    PrimaryInput d.time d.i.curve.input i := by
  obtain ⟨hpos,hmono⟩ := upper_shape hp hq hu hv hl hd
  have hcap (t : ℝ) (ht : t ∈ Ioo 0 d.time) : -p.q*d.i.y t < p.k*p.K := by
    have h := (d.i.v.X_interior ht).2
    rw [d.i.height] at h
    have hy : d.i.y t < d.v.rows.h := by
      change p.K+1*d.i.v.X t < _
      linarith only [h]
    exact (mul_lt_mul_of_pos_left hy (neg_pos.mpr hq)).trans (d.high_cap hq ha)
  have he (t : ℝ) (ht : t ∈ Ioo 0 d.time) := hpos _ (d.marked_input t ht).1 (hcap t ht)
  have hstrict : StrictMonoOn d.i.curve.input (Ioo 0 d.time) := by
    intro s hs t ht hst
    rw [(d.marked_input s hs).2,(d.marked_input t ht).2]
    have hy := (d.marked_input t ht).1
    exact hmono _ _ (hp.1.trans hy) (d.marked_decreasing hs ht hst)
      (hcap s hs) (.inr hy) (he s hs).le
  refine ⟨hstrict,?_⟩
  intro s t hs hst ht hle
  have hs' : s ∈ Ioo 0 d.time := ⟨hs,hst.trans ht⟩
  have ht' : t ∈ Ioo 0 d.time := ⟨hs.trans hst,ht⟩
  have he' : p.γ < d.i.curve.input t := by rw [(d.marked_input t ht').2]; exact he t ht'
  rcases lt_or_ge (i t) p.γ with hlt | hgt
  · exact hlt.trans he'
  apply lt_trans _ (hle.trans_lt (hstrict hs' ht' hst))
  rw [(hi t ht').2] at hgt ⊢
  rw [(hi s hs').2]
  have hy := (hi t ht').1.2
  have hc := (mul_lt_mul_of_pos_left (hy.trans (d.marked_input t ht').1) (neg_pos.mpr hq)).trans (hcap t ht')
  exact hmono _ _ (hi s hs').1.1 (hm hs' ht' hst) hc (.inl hy) hgt

include d in
theorem high_neutral_of_inputs (hm : p.field.eval a = 0) (hK : p.K < a.2)
    (hs : ∀ y ∈ Ico d.v.rows.l 1, p.slope y < 1/4)
    (hinput : ∀ {v i : ℝ → ℝ}, StrictMonoOn v (Ioo 0 d.time) →
      (∀ t ∈ Ioo 0 d.time, v t ∈ Ioo 1 p.K ∧ i t = p.slope (v t)) →
      PrimaryInput d.time d.i.curve.input i)
    (hn : deriv (rayReturn p.field a) x = 1) : iteratedDeriv 2 (rayReturn p.field a) x < 0 := by
  have heq := d.duration hn
  have sub : Ioo 0 d.time ⊆ Ioo 0 (Return.EnergyArc.loss d.s.o d.v.E) := by rw [heq]
  rcases lt_or_ge 1 d.v.rows.l with hw | hw
  · let q := d.o hw
    have hi : PrimaryInput d.time d.i.curve.input q.curve.input := by
      apply hinput (v := q.y)
      · intro s hs t ht hst
        change p.K + -1*q.v.X s < p.K + -1*q.v.X t
        linarith only [row_decreasing q.v (sub hs) (sub ht) hst]
      intro t ht
      have hv := q.v.X_interior (sub ht)
      rw [q.height] at hv
      have hy : q.y t ∈ Ioo 1 p.K := by
        change 1 < p.K + -1*q.v.X t ∧ p.K + -1*q.v.X t < p.K
        constructor <;> linarith only [hv.1,hv.2,hw]
      exact ⟨hy,q.input hp (sub ht) (zero_lt_one.trans hy.1) hy.1.ne' hy.2.ne⟩

    have hz : d.i.curve.z d.time = q.curve.z d.time := by
      change d.i.v.z (Return.EnergyArc.loss d.s.i d.v.E) = q.v.z d.time
      have hm := d.s.identity.eq_of_nhds
      simp only [Function.comp_apply,d.w.ret.fixed,d.s.initial] at hm
      exact d.i.v.data.1.trans ((congrArg (fun y => Response.z (Real.sqrt (2*d.v.E))
        (Real.sqrt (2*y))) hm).trans (q.v.data.1.symm.trans
          (congrArg q.v.z (d.duration hn).symm)))
    exact d.curvature_neg hw hn (PrimaryInput.ordinary d.i.curve q.curve d.i.v.duration_pos heq hi hz)
  let v := d.middle hm hK hs hw hn
  have hdec : StrictAntiOn v.X (Ioo 0 d.time) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
      (fun t ht => (v.X_deriv (sub ht)).continuousAt.continuousWithinAt)
    intro t ht
    have hh := sub (interior_subset ht)
    rw [(v.X_deriv hh).deriv]
    exact inv_lt_zero.mpr (v.rate_neg (v.X_interior hh))
  have hinc : StrictMonoOn (fun t => p.K-v.X t) (Ioo 0 d.time) :=
    fun _ hs _ ht hst => sub_lt_sub_left (hdec hs ht hst) _
  have hi : PrimaryInput d.time d.i.curve.input v.curve.input :=
    hinput hinc
      (fun t ht => ⟨d.middle_row v (sub ht),d.middle_input v (sub ht)⟩)
  have ht := first_signed v.curve d.i.curve d.i.v.duration_pos heq hi (d.middle_match v hn).symm
  obtain ⟨k,hk,hder⟩ := d.middle_curvature v hn
  rw [hder]
  exact mul_neg_of_pos_of_neg hk (sub_neg.mpr ht)

include d in
theorem high_neutral (hq : p.q < 0) (hu : 0 < p.U) (hv : p.V < 0) (hl : p.L < 0)
    (hd : p.PH.d < 0) (hm : p.field.eval a = 0) (hK : p.K < a.2)
    (hn : deriv (rayReturn p.field a) x = 1) : iteratedDeriv 2 (rayReturn p.field a) x < 0 :=
  d.high_neutral_of_inputs hm hK (d.secondary_slope hm hK hq hl.le hu)
    (fun h h' => d.high_inputs hq hu.le hv hl hd (zero_lt_one.trans (hp.1.trans hK)) h h') hn

end RayData

theorem all_negative_test (hp : p.regular) (hQ : p.q < 0)
    (hl : p.L < -1/(4*(1+2*p.q)^2)) : p.HighTest := by
  intro a x he hm ha hh hn
  obtain ⟨_,g,hg,hder⟩ := graph_of_hit hp he (zero_lt_one.trans (hp.1.trans_le hm)) ha hh
  have hm' : p.K < a.2 := by
    by_contra! hb
    rw [hder,←Real.exp_zero] at hn
    exact (Real.exp_lt_exp.mpr (g.all_inside hg hp hQ hl hb)).not_ge hn
  refine ⟨hm',?_⟩
  intro hf
  obtain ⟨c,h⟩ := g.high_active hp.1 hm'
  have hv := g.V_neg hp.1 (h.bot.trans_lt h.start).le hm'
  have hu : 0 < p.U := by
    by_contra! hb
    have hd := Real.exp_lt_exp.mpr (g.all_negative_repels hp hQ hl hm hb hv.le)
    rw [Real.exp_zero,←hder,hf] at hd
    exact lt_irrefl _ hd
  have hL := p.L_neg hp hl
  obtain ⟨u,hi,v,ho,hF,hD⟩ := h.force hp
  have hs := p.PH_necessary hp hu.le hL hv.le ⟨h.floor.trans_lt hi.1,hi.2⟩ ho.1 hF hD
  obtain ⟨d⟩ := p.ray_data hp he hm' ha hh
  exact d.high_neutral hQ hu hv hL hs he hm' hf

theorem all_negative_count (p : DoubleParams) (hp : p.regular) (hQ : p.q < 0)
    (hl : p.L < -1/(4*(1+2*p.q)^2)) (ha : 0 < a.2) :
    (p.field.nest a).encard ≤ 2 := by
  by_cases hn : (p.field.nest a).Subsingleton
  · exact (encard_le_one_iff_subsingleton.mpr hn).trans (by norm_num)
  have he : p.field.eval a = 0 := by
    by_contra h
    exact hn (fun _ hx _ _ => (h hx.2.1).elim)
  have hm : p.K < a.2 := by
    by_contra! hb
    apply hn
    apply p.unique_of_sign hp ha (-1)
    intro g hg
    rw [neg_one_mul,neg_pos]
    exact g.all_inside hg hp hQ hl hb
  apply twist_two ha (Ico_subset_Icc_self (p.reach_bound hp hm.le))
  apply rotate_high hp he hm
  exact fun _ ht w => all_negative_test (p.twist_regular w hp) hQ (p.twist_gap w hp ht hl)

theorem all_negative_not_upperFour (p : DoubleParams) (hp : p.regular) (hQ : p.q < 0)
    (hl : p.L < -1/(4*(1+2*p.q)^2)) : ¬p.field.upperFour := by
  rintro ⟨a,ha,_,h⟩
  have hn := h.trans ((p.field.hyperbolic_count a).trans (p.all_negative_count hp hQ hl ha))
  norm_num at hn

end FourCycles.DoubleParams
