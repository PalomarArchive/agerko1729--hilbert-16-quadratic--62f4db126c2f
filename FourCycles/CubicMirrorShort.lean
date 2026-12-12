module

public import FourCycles.CubicMirrorMeasured

@[expose] public section

/-!
# The reflected response at an ordinary turn

On the middle branch the polynomial estimate for the ordinary
comparison is unchanged. On the affine branch the closure
equation recovers the fourth-order coefficient of the omitted
first response from the asymmetry coefficient alone.
-/

noncomputable section
namespace FourCycles.Cubic.Short

open Set Filter Closure
open scoped Topology

variable {ζ t z T : ℝ} {w τ α : ℝ → ℝ}

private theorem scale (hp : 0 < z) (hu : z < 1) (he : Affine.Hit t z T) : size t z T = cap t z T := by
  have ha : Chart.d z^3*((z^3-z)*size t z T + B t z T*(1-z^2)+H t z*z+J t z) = 0 := he.2
  have hb := (mul_eq_zero.mp ha).resolve_left (pow_ne_zero _ (Chart.scale_pos hp hu).ne')
  have hd : 0 < 1-z^2 := by nlinarith only [hp,hu]
  change size t z T = (B t z T*(1-z^2)+H t z*z+J t z)/(z*(1-z^2))
  apply (eq_div_iff (mul_pos hp hd).ne').mpr
  linarith only [hb]


private theorem ordinary_pos (ht : 0 < t) (hz : z ∈ Ioo 0 (zStar t)) : 0 < B t z (Strip.Ta t z) := by
  obtain ⟨m⟩ := (Strip.ordinary_hits ht hz).1.1
  have hs := (Strip.signs ht hz.1.le m.c.z_lt_one).1.mpr hz.2
  have hj : 0 < Chart.J (Motion.E t) (Motion.M t) z := (div_pos_iff_of_pos_right m.H_pos).mp hs
  rw [m.data.2.1] at hj
  unfold B
  rw [m.data.2.2]
  exact (mul_pos_iff_of_pos_right m.c.w.r_pos).mp hj

private theorem difference (ht : 0 < t) (hw : w t ∈ Ioo 0 1) :
    b w τ t - b w α t = (l τ t - l α t) * (y w t)^2 / (16*x w t) := by
  have hp := hw.1
  have hu : 0 < 1-w t^2 := by nlinarith only [hw.1,hw.2]
  change (τ t*(1-w t^2)^3-24*w t*(J t (w t)+w t*H t (w t)))/(16*w t*(1-w t^2))/t^3 -
    (α t*(1-w t^2)^3-24*w t*(J t (w t)+w t*H t (w t)))/(16*w t*(1-w t^2))/t^3 = _
  unfold l y x sq
  field_simp
  ring

private theorem affine_cap (hw : Bdd (a w)) (hb : Bdd (b w α)) :
    Close (fun t => cap t (w t) (α t)) (fun _ => 1) := by
  have X := x0 hw
  have Y := y0 X.left
  have h := (((H0 hw).mul X).add
    (Close.square.mul (((Close.ref hb).mul Y).add (j0 hw)))).div (X.mul Y) (by norm_num)
  apply h.eq
  · filter_upwards [pos] with t ht
    change (B t (w t) (α t)*(1-w t^2)+H t (w t)*w t+J t (w t))/(w t*(1-w t^2)) = _
    unfold b j y x sq
    field_simp
    ring
  exact .of_forall (by intro t; ring)


private theorem affine_close (hw : Bdd (a w)) (hb : Bdd (b w α))
    (hf : ∀ᶠ t in clock, controlled (H t (w t)) (J t (w t)) (B t (w t) (α t)) (cap t (w t) (α t))) :
    Close (slack w α) (fun _ => 0) := by
  have h := hb.add (j0 hw).left
  have hc := affine_cap hw hb
  have hgap : Bdd (fun t => (H t (w t)-cap t (w t) (α t))/sq t) := by
    simpa only [sub_self,sub_zero] using ((H0 hw).sub hc).gap
  have he : Bdd (affineError w α) := ((Bdd.const 480).mul h.abs).mul (hgap.abs.add
    (((Bdd.const 2).mul ((Bdd.of_lim time).pow 4)).mul (h.pow 2)))
  have htotal : Bdd (total w α) := h
  have hB := htotal.mul_zero (by simpa using time.pow 3)
  apply Close.of_gap (Bdd.const _)
  apply he.bound
  filter_upwards [pos,hf,hc.lim.eventually (Ioo_mem_nhds (by norm_num : (1:ℝ)/2<1) (by norm_num : (1:ℝ)<2)),
    (H0 hw).lim.eventually (Ioo_mem_nhds (by norm_num : (1:ℝ)/2<1) (by norm_num : (1:ℝ)<2)),
    hB.eventually (Ioo_mem_nhds (by norm_num : -(1/4:ℝ)<0) (by norm_num : (0:ℝ)<1/4))] with t ht hf hc hh hB
  have ht₃ := pow_pos ht 3
  have he := total_eq (w := w) (T := α) ht
  have hs := slack_eq (w := w) (T := α) ht
  have hb : |B t (w t) (α t)+J t (w t)| ≤ 1/4 := by rw [he]; exact abs_le.mpr ⟨hB.1.le,hB.2.le⟩
  have hg := (hf hc.2.le hh.1.le hh.2.le hb).2.2 hc.1.le
  rw [he,hs,abs_mul (t^3),abs_mul (t^3),abs_of_pos ht₃] at hg
  have hsq : 0 < sq t := sq_pos_of_pos ht
  rw [sub_zero,abs_div,abs_of_pos hsq,div_le_iff₀ hsq]
  apply (mul_le_mul_iff_of_pos_left ht₃).mp
  unfold affineError
  rw [abs_div,abs_of_pos hsq]
  convert! hg using 1
  unfold sq
  field_simp


private theorem affine_first (hw : Close (a w) (fun _ => ζ)) (ht : Close (l τ) (fun _ => L ζ))
    (hf : ∀ᶠ t in clock, w t ∈ Ioo 0 (zStar t) ∧ α t = Strip.Ta t (w t) ∧ α t ≤ τ t) :
    Close (l α) (fun _ => L ζ) := by
  have hu : ∀ᶠ t in clock, w t ∈ Ioo 0 1 := by
    filter_upwards [pos,hf] with t ht hh
    have he := Strip.endpoints ht
    exact ⟨hh.1.1,hh.1.2.trans (he.2.1.trans he.2.2)⟩
  have hb : Bdd (b w α) := by
    apply (b0 hw.left ht).left.bound
    filter_upwards [pos,hf,hu] with t ht hh hu
    rw [abs_of_nonneg]
    · apply sub_nonneg.mp
      rw [difference ht hu]
      have h₁ : 0 < x w t := div_pos hu.1 ht
      have hl : l α t ≤ l τ t := by unfold l; gcongr; exact hh.2.2
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr hl) (sq_nonneg _)) (by positivity)
    unfold b
    rw [hh.2.1]
    exact (div_pos (ordinary_pos ht hh.1) (pow_pos ht 3)).le
  have hs := affine_close hw.left hb (by
    filter_upwards [pos,hf,hu] with t ht hh hu
    rw [hh.2.1]
    have ha := Strip.ordinary_hits ht hh.1
    rw [← scale hu.1 hu.2 ha.1]
    exact strip_control ((Strip.allowed ht).mpr (Or.inl ⟨hh.1,ha.2.2.le,le_rfl⟩)))
  have hj : Close (slack w τ) (fun _ => 0) := by
    apply (slack0 hw.left ht).trans
    simpa using (Close.const 12).mul ((Close.const ζ).sub hw)
  have X := x0 hw.left
  have Y := y0 X.left
  apply (ht.add (((hj.sub hs).mul ((Close.const 8).mul X)).div (Y.pow 2) (by norm_num))).eq
  · filter_upwards [pos,hu] with t ht hh
    have hi := difference (τ := τ) (α := α) ht hh
    have hx : 0 < x w t := div_pos hh.1 ht
    have hy : 0 < y w t := by unfold y; nlinarith only [hh.1,hh.2]
    unfold slack
    field_simp at hi ⊢
    linarith only [hi]
  exact .of_forall (by intro t; ring)

variable {M : ℝ → ℝ} {E σ : ℝ} {v : Arc M E}

private theorem init {τ : ℝ → ℝ} (h : Turn v.z τ v.G ζ)
    (hf : ∀ᶠ t in clock, Fit t (v.z t) (τ t) (v.fitted Cap.R t) (v.z t) (size t (v.z t) (τ t))) :
    ∃ A : ℝ, ∀ᶠ t in clock, -A*t^7 ≤ v.gap Cap.R σ t := by
  have hm : Matched v.z τ (v.fitted Cap.R) v.z (fun t => size t (v.z t) (τ t)) := hf
  obtain ⟨c,hc⟩ := (Bdd.const σ).mul (hm.gap h)
  refine ⟨c,?_⟩
  filter_upwards [pos,hc] with t ht hc
  rw [←mul_div_assoc] at hc
  exact (le_div_iff₀ (pow_pos ht 7)).mp (abs_le.mp hc).1

theorem Turn.affine_launch (h : Turn v.z v.T v.G ζ)
    (hl : ∀ t ∈ Ioo 0 (v.τ E), Reflected.AboveAffine t (v.z t) (v.T t))
    (hz : ∀ᶠ t in clock, v.z t < zStar t) : Reflected.Launch v σ := by
  let α := fun t => Strip.Ta t (v.z t)
  have hs : ∀ᶠ t in clock, v.z t ∈ Ioo 0 (zStar t) ∧ α t = Strip.Ta t (v.z t) ∧ α t ≤ v.T t := by
    filter_upwards [Ioo_mem_nhdsGT v.duration_pos,hz] with t ht hz
    have hi : v.z t ∈ Ioo 0 (zStar t) := ⟨v.z_pos _ (Ioo_subset_Ioc_self ht),hz⟩
    exact ⟨hi,rfl,((hl _ ht).strict (Strip.ordinary_hits ht.1 hi).1).le⟩
  have hh : Turn v.z α v.G ζ := ⟨h.ratio,affine_first h.ratio h.first hs,h.second⟩
  refine ⟨init hh ?_,?_⟩
  · filter_upwards [pos,hs] with t ht hs
    have ha := Strip.ordinary_hits ht hs.1
    exact on_strip ((Strip.allowed ht).mpr (Or.inl ⟨hs.1,ha.2.2.le,le_rfl⟩)) ht le_rfl
      (Cap.reflected_affine (x := (t,v.z t,v.T t)) hs.1.2) (Or.inl rfl)
  filter_upwards [hz] with t hz ht
  exact (hz.not_ge ht.2.1.le).elim

theorem middle_fit (hl : ∀ t ∈ Ioo 0 (v.τ E), Reflected.AboveAffine t (v.z t) (v.T t))
    (hz : Cap.active v ∈ clock) :
    Matched v.z v.T (v.fitted Cap.R) v.z (fun t => size t (v.z t) (v.T t)) := by
  filter_upwards [hz] with t ht
  have hv := Cap.middle_mem ht.1.1 ((hl _ ht.1).location ht.1.1) ht.2
  exact on_strip ((Strip.allowed ht.1.1).mpr (Or.inr ⟨hv.1.2,hv.2⟩)) ht.1.1 le_rfl
    (Cap.reflected_middle ht.2) (Or.inl rfl)

theorem Turn.middle_launch (h : Turn v.z v.T v.G ζ)
    (hl : ∀ t ∈ Ioo 0 (v.τ E), Reflected.AboveAffine t (v.z t) (v.T t))
    (hz : Cap.active v ∈ clock) (hk : ∀ᶠ t in clock, 0 < Cap.signed v σ t) : Reflected.Launch v σ :=
  ⟨init h (middle_fit hl hz),hk.mono (fun _ hk _ => hk)⟩

end FourCycles.Cubic.Short
