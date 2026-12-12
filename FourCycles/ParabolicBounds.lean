module

public import FourCycles.ParabolicColumn

@[expose] public section

/-!
# Disconjugacy and bounds for parabolic flights

Conjugate the velocity by half the exponential damping.
On either branch the transformed derivative, oriented from
the turn, cannot reach zero. Comparing the kinetic loss with
the height drop bounds the slope and curvature without local
inverse estimates.
-/

namespace FourCycles.Quarter

open Set Filter
open scoped Topology ContDiff

noncomputable section

namespace Parabolic

variable {u : Data} {k : Plane} {s t : ℝ}

theorem scaled_mem {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (t : ℝ) : s*t ∈ uIcc 0 t := by
  rw [mem_uIcc]
  rcases le_total 0 t with ht|ht
  · left
    exact ⟨mul_nonneg hs.1 ht,by simpa using mul_le_mul_of_nonneg_right hs.2 ht⟩
  · right
    exact ⟨by simpa using mul_le_mul_of_nonpos_right hs.2 ht,
      mul_nonpos_of_nonneg_of_nonpos hs.1 ht⟩

theorem disconjugate (h : ExistsAt (lift (t,k))) (hk : (t,k) ∈ shape) (ht : t ≠ 0) :
    t*vel (t,k) < 0 ∧ acc₀ (t,k)+vel (t,k)/2 < 0 := by
  let f := fun r => t*vel (r*t,k)*Real.exp (r*t/2)
  let g := fun r => t^2*Real.exp (r*t/2)*(acc₀ (r*t,k)+vel (r*t,k)/2)
  let y := fun r => pos (r*t,k)
  have hi (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : ExistsAt (lift (r*t,k)) := h.take (scaled_mem hr t)
  have hd (r : ℝ) : HasDerivAt (fun s => s*t) t r := by
    simpa only [one_mul] using (hasDerivAt_id' r).mul_const t
  have dy (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : HasDerivAt y (vel (r*t,k)*t) r :=
    (pos_d (hi _ hr)).comp_of_eq r (hd r) rfl
  have dv (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : HasDerivAt (fun s => vel (s*t,k)) (acc₀ (r*t,k)*t) r :=
    (vel_d (hi _ hr)).comp_of_eq r (hd r) rfl
  have df (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : HasDerivAt f (g r) r := by
    convert! ((dv _ hr).const_mul t).mul (((hd r).div_const 2).exp) using 1
    unfold g
    ring
  have dg (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
      HasDerivAt g (t^2*(1/4-slope k (y r))*f r) r := by
    have ha : HasDerivAt (fun s => acc₀ (s*t,k))
        ((-acc₀ (r*t,k)-slope k (y r)*vel (r*t,k))*t) r := (hi _ hr).Ad.comp_of_eq r (hd r) rfl
    convert! ((((hd r).div_const 2).exp.const_mul (t^2)).mul (ha.add ((dv r hr).div_const 2))) using 1
    simp only [f,Pi.add_apply]
    ring
  have h₀ : g 0 < 0 := by simp [g,sq_pos_of_ne_zero ht]
  have h₁ : f 0 = 0 := by simp [f]
  have h₂ : y 0 = 0 := by simp [y]
  have hdwn (a : ℝ) (ha : a ≤ 1) (hh : ∀ s ∈ Ioo 0 a, g s < 0) :
      ∀ s ∈ Ioc 0 a, f s < 0 := by
    have hm : StrictAntiOn f (Icc 0 a) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (fun r hr => (df r ⟨hr.1,hr.2.trans ha⟩).continuousAt.continuousWithinAt)
      rw [interior_Icc]
      intro r hr
      rw [(df r ⟨hr.1.le,hr.2.le.trans ha⟩).deriv]
      exact hh _ hr
    intro s hs
    exact (hm ⟨le_rfl,hs.1.le.trans hs.2⟩ (Ioc_subset_Icc_self hs) hs.1).trans_eq h₁
  have hold : ∀ r ∈ Icc (0:ℝ) 1, g r < 0 := by
    intro r hr
    by_contra! hn
    have hc : ContinuousOn g (Icc 0 1) := fun r hr => (dg _ hr).continuousAt.continuousWithinAt
    let S := Icc 0 1 ∩ g ⁻¹' Ici 0
    have hs : IsCompact S := hc.upperSemicontinuousOn.isCompact_inter_preimage_Ici isCompact_Icc 0
    obtain ⟨a,ha,hmin⟩ := hs.exists_isLeast (show S.Nonempty from ⟨r,hr,hn⟩)
    have hgl (s) (hs : s ∈ Ioo 0 a) : g s < 0 := by
      by_contra! hn
      exact hs.2.not_ge (hmin ⟨⟨hs.1.le,hs.2.le.trans ha.1.2⟩,hn⟩)
    have hfl := hdwn a ha.1.2 hgl
    have hy : AntitoneOn y (Icc 0 a) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun s hs => (dy s ⟨hs.1,hs.2.trans ha.1.2⟩).continuousAt.continuousWithinAt)
      · rw [interior_Icc]
        exact fun s hs => (dy _ ⟨hs.1.le,hs.2.le.trans ha.1.2⟩).differentiableAt.differentiableWithinAt
      rw [interior_Icc]
      intro s hs
      rw [(dy s ⟨hs.1.le,hs.2.le.trans ha.1.2⟩).deriv,mul_comm]
      exact (neg_of_mul_neg_left (hfl _ (Ioo_subset_Ioc_self hs)) (Real.exp_pos _).le).le
    have hh : AntitoneOn g (Icc 0 a) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (hc.mono (Icc_subset_Icc_right ha.1.2))
      · rw [interior_Icc]
        exact fun s hs => (dg _ ⟨hs.1.le,hs.2.le.trans ha.1.2⟩).differentiableAt.differentiableWithinAt
      rw [interior_Icc]
      intro s hs
      rw [(dg s ⟨hs.1.le,hs.2.le.trans ha.1.2⟩).deriv]
      have hys := (hy ⟨le_rfl,ha.1.1⟩ (Ioo_subset_Icc_self hs) hs.1.le).trans_eq h₂
      have hl : slope k (y s) ≤ 1/4 :=
        (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hk.2 hys)).trans hk.1
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hl))
        (hfl _ (Ioo_subset_Ioc_self hs)).le
    exact ((hh ⟨le_rfl,ha.1.1⟩ ⟨ha.1.1,le_rfl⟩ ha.1.1).trans_lt h₀).not_ge ha.2
  have hh := hold 1 ⟨zero_le_one,le_rfl⟩
  have hp := hdwn 1 le_rfl (fun _ hs => hold _ (Ioo_subset_Icc_self hs)) 1 ⟨zero_lt_one,le_rfl⟩
  simp only [f,g,one_mul] at hp hh
  exact ⟨neg_of_mul_neg_left hp (Real.exp_pos _).le,
    neg_of_mul_neg_right hh (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)⟩

theorem branch_of_existing (h : ExistsAt (lift (t,k))) (hk : (t,k) ∈ shape) : Branch (t,k) := by
  intro s hs
  by_cases he : s=0
  · rw [he]; exact ready0 _
  have hd : ExistsAt (lift (s,k)) := h.take hs
  have hh := (disconjugate hd hk he).1
  rw [←div_eq (u := (s,k)) (vel0 k),←mul_assoc] at hh
  exact ⟨hd,neg_of_mul_neg_right hh (mul_self_nonneg _)⟩

theorem force_pos (h : u ∈ family.domain) : 0 < F u := by
  have hc := cuts h.1
  have hd := (disconjugate hc.right.active.1 h.2 hc.after.ne').2
  change -v (back u)-force u.2 (x (back u)) + v (back u)/2 < 0 at hd
  rw [end_height h.1,end_vel] at hd
  unfold F
  linarith only [hd,positive_n h.1]

def heightDrop (u : Data) := -height u

namespace Bounds
variable (h : u ∈ family.domain)
include h

theorem hh : 0 < heightDrop u := neg_pos.mpr (low_height h.1)

theorem heightD : HasDerivAt (fun t => heightDrop (t,u.2)) (p u*n u/V u) u.1 := by
  convert! (height_rate h.1).neg using 1
  ring

theorem Vcont : ContinuousOn (fun s => V (s,u.2)) (Icc 0 u.1) :=
  (continuous_flight h.1 Germ.launch p_s).add (continuous_flight h.1 Germ.ret n_s)

theorem Hcont : ContinuousOn (fun s => heightDrop (s,u.2)) (Icc 0 u.1) :=
  (continuous_flight h.1 Germ.pos h_s).neg

theorem taller : StrictMonoOn (fun s => heightDrop (s,u.2)) (Icc 0 u.1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (Hcont h)
  rw [interior_Icc]
  intro s hs
  have hu := family.back h (Ioo_subset_Ioc_self hs)
  rw [(heightD hu).deriv]
  exact div_pos (mul_pos (positive_p hu.1) (positive_n hu.1)) (total hu.1)

theorem loss_bound : z u * V u < 2*heightDrop u := by
  let f := fun t => V (t,u.2)*heightDrop (t,u.2) - (p (t,u.2)^2-n (t,u.2)^2)/2
  have hm : StrictMonoOn f (Icc 0 u.1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact ((Vcont h).mul (Hcont h)).sub ((((continuous_flight h.1 Germ.launch p_s).pow 2).sub
        ((continuous_flight h.1 Germ.ret n_s).pow 2)).div_const 2)
    rw [interior_Icc]
    intro s hs
    have he := family.back h (Ioo_subset_Ioc_self hs)
    have hs := ((V_rate he.1).mul (heightD he)).sub
      ((((p_rate he.1).pow 2).sub ((n_rate he.1).pow 2)).div_const 2)
    have hp : HasDerivAt f (F (s,u.2)*heightDrop (s,u.2)) s := by
      convert! hs using 1
      have hn := (total he.1).ne'
      field_simp
      unfold V
      ring
    rw [hp.deriv]
    exact mul_pos (force_pos he) (hh he)
  have ht := (cuts h.1).time
  have hi := hm (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht
  have he : f 0 = 0 := by simp [f,V]
  rw [he] at hi
  have hp := total h.1
  rw [z,div_mul_cancel₀ _ hp.ne']
  apply lt_of_mul_lt_mul_right (a := V u) _ hp.le
  change 0 < V u*heightDrop u - (p u^2-n u^2)/2 at hi
  unfold V at hi ⊢
  nlinarith only [hi]

theorem potential_bound :
    2*heightDrop u-u.2.1*(heightDrop u)^2+u.2.2*(heightDrop u)^3/3 < (V u)^2 := by
  have hc := cuts h.1
  have hl := hc.left.budget right_mem_uIcc left_mem_uIcc hc.before
  change energy (0,u.2) < potential u.2 (height u)+p u^2/2 at hl
  rw [energy_zero,potential] at hl
  unfold V heightDrop
  nlinarith only [hl,positive_p h.1,positive_n h.1]

def level (e : ℝ) := 1+(2/e)^2

theorem parameters {e : ℝ} (he : 0 < e) (hz : e ≤ z u) :
    2 ≤ level e * heightDrop u ∧ -level e ≤ u.2.1 ∧
    u.2.2*heightDrop u ≤ 3*level e ∧ u.2.2 ≤ 2*(level e)^2 := by
  have ha := hh h
  have hb := total h.1
  have hu := (mul_le_mul_of_nonneg_right hz hb.le).trans_lt (loss_bound h)
  have hv : V u < 2/e * heightDrop u := by
    rw [div_mul_eq_mul_div,lt_div_iff₀ he,mul_comm]
    exact hu
  have hp := (potential_bound h).trans ((sq_lt_sq₀ hb.le (by positivity)).mpr hv)
  have hd : 2/heightDrop u-u.2.1+u.2.2*heightDrop u/3 < (2/e)^2 := by
    apply lt_of_mul_lt_mul_right (a := (heightDrop u)^2) _ (sq_nonneg _)
    have hid : 2/heightDrop u*(heightDrop u)^2 = 2*heightDrop u := by field_simp
    nlinarith only [hp,hid]
  have hd₀ := div_pos (by norm_num : (0:ℝ)<2) ha
  have hd₁ := mul_nonneg h.2.2 ha.le
  have ht := h.2.1
  have h₀ : 2/heightDrop u ≤ level e := by unfold level; linarith only [ht,hd₁,hd]
  have h₁ : -level e ≤ u.2.1 := by unfold level; linarith only [hd₀,hd₁,hd]
  have h₂ : u.2.2*heightDrop u ≤ 3*level e := by unfold level; linarith only [ht,hd₀,hd]
  have h₀ := (div_le_iff₀ ha).mp h₀
  refine ⟨h₀,h₁,h₂,?_⟩
  have hL : 0 ≤ level e := by unfold level; positivity
  nlinarith only [mul_le_mul_of_nonneg_left h₀ h.2.2,mul_le_mul_of_nonneg_left h₂ hL]

theorem growth {e : ℝ} (he : 0 < e) (hz : e ≤ z u) :
    V u + heightDrop u + 1 ≤ Real.exp (3*level e*u.1) := by
  let c := 3*level e
  have hc : 1 ≤ c := by unfold c level; nlinarith only [sq_nonneg (2/e)]
  obtain ⟨_,hL,hK,_⟩ := parameters h he hz
  let y := fun t => V (t,u.2)+heightDrop (t,u.2)+1
  let f := fun t => Real.exp (-(c*t))*y t
  have hd (t) (ht : t ∈ Ioo 0 u.1) :
      HasDerivAt f (Real.exp (-(c*t)) *
        (F (t,u.2) + p (t,u.2)*n (t,u.2)/V (t,u.2)-c*y t)) t := by
    have hu := family.back h (Ioo_subset_Ioc_self ht)
    have hy := ((V_rate hu.1).add (heightD hu)).add_const 1
    convert! ((((hasDerivAt_id' t).const_mul c).neg).exp).mul hy using 1
    simp only [Pi.neg_apply,Pi.add_apply,y]
    ring
  have ht := (cuts h.1).time
  have ha : AntitoneOn f (Icc 0 u.1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      ((continuousOn_const.mul continuousOn_id).neg.rexp.mul (((Vcont h).add (Hcont h)).add continuousOn_const))
    · rw [interior_Icc]
      exact fun t ht => (hd _ ht).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro t hq
    change deriv f t ≤ 0
    rw [(hd t hq).deriv]
    apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    have hu := family.back h (Ioo_subset_Ioc_self hq)
    have hH := hh hu
    have hV := total hu.1
    have h₁ := (taller h).monotoneOn (Ioo_subset_Icc_self hq) (right_mem_Icc.mpr ht.le) hq.2.le
    have h₂ := (mul_le_mul_of_nonneg_left h₁ h.2.2).trans hK
    have h₃ : F (t,u.2) ≤ 1+c*heightDrop (t,u.2) := by
      have hh : -u.2.1+u.2.2*heightDrop (t,u.2)/2 ≤ c := by unfold c at *; linarith only [hc,hL,h₂]
      have hi := mul_le_mul_of_nonneg_right hh hH.le
      unfold heightDrop at hi ⊢
      unfold F force
      nlinarith only [hi]
    have h₄ : p (t,u.2)*n (t,u.2)/V (t,u.2) ≤ V (t,u.2) := by
      rw [div_le_iff₀ hV]
      unfold V
      nlinarith only [sq_nonneg (p (t,u.2)),sq_nonneg (n (t,u.2)),
        mul_nonneg (positive_p hu.1).le (positive_n hu.1).le]
    unfold y
    nlinarith only [h₃,h₄,hc,mul_le_mul_of_nonneg_right hc hV.le]
  have hh := ha (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht.le
  have he : f 0 = 1 := by simp [f,y,V,heightDrop]
  rw [he] at hh
  change Real.exp (-(c*u.1))*y u.1 ≤ 1 at hh
  rw [Real.exp_neg,inv_mul_eq_div,div_le_one (Real.exp_pos _)] at hh
  exact hh

theorem segment {s : ℝ} (hs : s ∈ Icc (center u) (other u)) :
    ExistsAt (lift (s,u.2)) ∧ height u ≤ pos (s,u.2) ∧ pos (s,u.2) ≤ 0 := by
  have hc := cuts h.1
  rcases le_total s 0 with ha|ha
  · have hv : s ∈ Icc (center u) 0 := ⟨hs.1,ha⟩
    have h₁ := hc.left.up.monotoneOn (left_mem_Icc.mpr hc.before.le) hv hs.1
    have h₂ := hc.left.up.monotoneOn hv (right_mem_Icc.mpr hc.before.le) ha
    exact ⟨(hc.left _ (mem_uIcc.mpr (.inr hv))).1,h₁,h₂.trans_eq (pos0 _)⟩
  have hv : s ∈ Icc 0 (other u) := ⟨ha,hs.2⟩
  have h₁ := hc.right.down.antitoneOn hv (right_mem_Icc.mpr hc.after.le) hs.2
  have h₂ := hc.right.down.antitoneOn (left_mem_Icc.mpr hc.after.le) hv ha
  exact ⟨(hc.right _ (Icc_subset_uIcc hv)).1,hc.hits.trans_le h₁,h₂.trans_eq (pos0 _)⟩

theorem damped : StrictAntiOn (fun s => Real.exp (s/2)*vel (s,u.2)) (Icc (center u) (other u)) := by
  have hd (s) (hs : s ∈ Icc (center u) (other u)) :=
    (((hasDerivAt_id' s).div_const 2).exp).mul (vel_d (segment h hs).1)
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
  intro s hs
  have hh := interior_subset hs
  have hp : acc₀ (s,u.2)+vel (s,u.2)/2 < 0 := by
    by_cases he : s = 0
    · simp [he]
    exact (disconjugate (segment h hh).1 h.2 he).2
  rw [(hd s hh).deriv]
  nlinarith only [mul_neg_of_pos_of_neg (Real.exp_pos (s/2)) hp]

theorem velocity {s : ℝ} (hs : s ∈ Icc (center u) (other u)) :
    -Real.exp u.1*V u ≤ vel (s,u.2) ∧ vel (s,u.2) ≤ V u := by
  have ht := (cuts h.1).time
  have hc : center u ≤ other u := le_add_of_nonneg_right ht.le
  have hd := (damped h).antitoneOn
  have hl := hd (left_mem_Icc.mpr hc) hs hs.1
  have hr := hd hs (right_mem_Icc.mpr hc) hs.2
  change Real.exp (s/2)*vel (s,u.2) ≤ Real.exp (center u/2)*p u at hl
  change Real.exp (other u/2)*v (back u) ≤ Real.exp (s/2)*vel (s,u.2) at hr
  rw [end_vel] at hr
  have he : Real.exp (other u/2) ≤ Real.exp (s/2)*Real.exp u.1 := by
    rw [←Real.exp_add,Real.exp_le_exp,other]
    linarith only [ht,hs.1]
  have he' : Real.exp (center u/2) ≤ Real.exp (s/2) := Real.exp_le_exp.mpr (by linarith only [hs.1])
  have hp := positive_p h.1
  have hn := positive_n h.1
  have hpos := Real.exp_pos (s/2)
  have hU := Real.exp_pos u.1
  unfold V
  constructor
  · apply le_of_mul_le_mul_left _ hpos
    nlinarith only [hr,mul_le_mul_of_nonneg_right he hn.le,mul_pos (mul_pos hpos hU) hp]
  apply le_of_mul_le_mul_left _ hpos
  nlinarith only [hl,mul_le_mul_of_nonneg_right he' hp.le,mul_pos hpos hn]

end Bounds
end Parabolic

end
end FourCycles.Quarter
