module

public import FourCycles.JacobiPotential

@[expose] public section

/-!
# Interior speed ratio of the matched oblique passages

When the interior slope becomes negative, its area test
is smallest at the slope minimum. The restored potential
gives a strictly positive value there.
-/

noncomputable section
namespace FourCycles.Jacobi
open Set Filter Response Motion
open scoped Topology

namespace Stage
variable {p : DoubleParams} {a : Angular} {ε B E T d : ℝ} {M τ : ℝ → ℝ}
  (i : Stage p a ε B M τ E T d) {t : ℝ}

theorem heightOf_cont : ContinuousOn i.leg.visits.heightOf (Icc 0 T) :=
  i.leg.fold.Y_cont.comp i.leg.visits.cont (fun _ hx => (i.leg.visits.closed hx).1)

theorem heightOf_turn : i.leg.visits.heightOf 0 = i.leg.fold.H := by
  rw [Visits.heightOf,Function.comp_apply,i.leg.visits.turn]
  exact i.leg.fold.Y_turn

theorem heightOf_end : i.leg.visits.heightOf T = 0 := by
  rw [Visits.heightOf,Function.comp_apply,i.leg.visits.launch]
  exact i.leg.fold.Y_zero

theorem heightOf_anti : StrictAntiOn i.leg.visits.heightOf (Icc 0 T) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) i.heightOf_cont
  rw [interior_Icc]
  intro x hx
  rw [(i.leg.visits.height_deriv hx).deriv]
  exact neg_neg_of_pos (i.leg.visits.flux_pos (Ioo_subset_Ioc_self hx))

theorem heightOf_pos (ht : t ∈ Ico 0 T) : i.leg.visits.heightOf t ∈ Ioc 0 i.leg.fold.H := by
  have hu := Ico_subset_Icc_self ht
  have hp := i.leg.visits.duration_pos
  exact ⟨i.heightOf_end.symm.trans_lt (i.heightOf_anti hu (right_mem_Icc.mpr hp.le) ht.2),
    ((i.heightOf_anti.antitoneOn (left_mem_Icc.mpr hp.le) hu ht.1).trans_eq i.heightOf_turn)⟩

theorem heightOf_cut {x : ℝ} (hx : x ∈ Ioo 0 i.leg.fold.H) : ∃ t ∈ Ioo 0 T, i.leg.visits.heightOf t = x := by
  have he := intermediate_value_Icc' i.leg.visits.duration_pos.le i.heightOf_cont
  rw [i.heightOf_turn,i.heightOf_end] at he
  obtain ⟨t,ht,h⟩ := he (Ioo_subset_Icc_self hx)
  refine ⟨t,⟨ht.1.lt_of_ne ?_,ht.2.lt_of_ne ?_⟩,h⟩
  · rintro rfl; rw [i.heightOf_turn] at h; exact hx.2.ne' h
  · rintro rfl; rw [i.heightOf_end] at h; exact hx.1.ne h

theorem input_at (ht : t ∈ Ioo 0 T) : i.leg.visits.input t = i.law.l (i.leg.visits.heightOf t) := i.input ht

theorem input_deriv (ht : t ∈ Ioo 0 T) :
    deriv i.leg.visits.input t = -deriv i.law.l (i.leg.visits.heightOf t)*i.leg.visits.flux t := by
  rw [(i.leg.visits.input_deriv ht).deriv,i.law.b (i.leg.visits.out_mem ht)]
  rfl

def primitive (x : ℝ) := ∫ t in i.leg.fold.H..x, i.b.W t

theorem primitive_deriv (hx : t ∈ Ioc 0 i.leg.fold.H) : HasDerivAt i.primitive (i.b.W t) t :=
  primitive_derivative isOpen_Ioo ordConnected_Ioo (fun _ hy => (i.b.force hy).continuousAt)
    (i.reach (right_mem_Ioc.mpr i.leg.fold.pos)) (i.reach hx)

def area : i.leg.visits.Area :=
  i.leg.visits.areaOf (F := i.primitive) (fun _ ht =>
    (i.primitive_deriv (i.heightOf_pos ht)).congr_deriv (i.law.matchForce _ (i.heightOf_pos ht)).symm)

variable {Mi Me ti te : ℝ → ℝ} (o : Stage p a (-1) B Mi ti E (te E) d)
  (e : Stage p a 1 a.cap Me te E (te E) d) (g : a.Regular)

namespace Shape
variable {o e} (j : Shape o e) {y t : ℝ}

theorem minimum_slope (hy : y ∈ Ioc 0 o.leg.fold.H) : o.law.l j.r.low ≤ o.law.l y := by
  rcases le_total y j.r.low with h|h
  · exact j.low _ ⟨hy.1,h⟩
  · exact j.r.rising.monotoneOn (left_mem_Icc.mpr j.r.low_top.le) ⟨h,hy.2⟩ h

theorem station : deriv o.law.l j.r.low = 0 := by
  have h : IsLocalMin o.law.l j.r.low := by
    filter_upwards [isOpen_Ioo.mem_nhds j.low_mem] with y hy
    exact j.minimum_slope (Ioo_subset_Ioc_self hy)
  exact h.deriv_eq_zero

def bottom (h : o.law.l j.r.low < 0) : Bottom a p where
  frame := o.b.frame
  reg := g
  z := o.b.z j.r.low
  high := o.b.z_in (o.reach (Ioo_subset_Ioc_self j.low_mem))
  station := by
    have hh := o.reach (Ioo_subset_Ioc_self j.low_mem)
    have he : deriv o.b.l j.r.low = 0 := j.station
    rw [(o.b.ld g hh).deriv,div_eq_zero_iff] at he
    exact he.resolve_right (a.Lpos _ (o.b.z_in hh)).ne'
  below := (o.b.l_eq g (o.reach (Ioo_subset_Ioc_self j.low_mem))).symm.trans_lt (h.trans g.gamma_pos)

include g in
theorem area_low (h : o.law.l j.r.low < 0) :
    0 < o.b.W j.r.low^2 + 2*o.law.l j.r.low*(o.primitive o.leg.fold.H-o.primitive j.r.low) := by
  let b := j.bottom g h
  let H := o.leg.fold.H
  have hh := j.r.low_top
  have hi := o.reach (Ioo_subset_Ioc_self j.low_mem)
  have ht := o.reach (right_mem_Ioc.mpr o.leg.fold.pos)
  have he : o.law.l j.r.low = a.lam b.z := o.b.l_eq g hi
  have hz : b.z ≤ o.b.z H := (o.b.z_mono hi ht hh).le
  let F := (b.primitive ∘ b.v) ∘ o.b.z
  have hd : ∀ x ∈ Icc j.r.low H, HasDerivAt (o.primitive - F) 0 x := by
    intro x hx
    have hx' : x ∈ Ioc 0 o.leg.fold.H := ⟨j.r.positive.trans_le hx.1,hx.2⟩
    have hr := o.reach hx'
    have hg : b.z ≤ o.b.z x := o.b.z_mono.monotoneOn hi hr hx.1
    have h' := (b.primitive_deriv hg).comp x (o.b.z_deriv hr)
    apply ((o.primitive_deriv hx').sub h').congr_deriv
    rw [mul_assoc,mul_inv_cancel₀ (a.Lpos p (o.b.z_in hr)).ne',mul_one,o.b.W_eq,sub_self]
  obtain ⟨x,hx,h'⟩ := exists_hasDerivAt_eq_slope (o.primitive - F) (fun _ => 0) hh
    (fun _ hx => (hd _ hx).continuousAt.continuousWithinAt) (fun _ hx => hd _ (Ioo_subset_Icc_self hx))
  have hp : F j.r.low = 0 := by
    change b.primitive (b.v b.z) = _
    rw [b.v_zero,b.primitive_zero]
  have hu : o.primitive H-o.primitive j.r.low = b.primitive (b.v (o.b.z H)) := by
    change o.primitive H-o.primitive j.r.low = F H
    rw [eq_div_iff (sub_pos.mpr hh).ne',Pi.sub_apply,Pi.sub_apply,hp] at h'
    linarith only [h']
  rw [hu,he,o.b.W_eq]
  exact b.test (he ▸ h) hz

include g in
theorem speed (early : ∀ y ∈ Ioo 0 j.cutoff, 0 ≤ o.law.l y) :
    ∀ t ∈ Ioo 0 (te E), deriv o.leg.visits.u t ≤ 0 := by
  let v := o.leg.visits
  apply o.area.decrease
  rintro ⟨t,ht,hneg⟩
  have hn := o.heightOf_pos (Ioo_subset_Ico_self ht)
  rw [o.input_at ht] at hneg
  have hh := (j.minimum_slope hn).trans_lt hneg
  obtain ⟨u,hu,hval⟩ := o.heightOf_cut j.low_mem
  have hcc := Ioo_subset_Icc_self hu
  refine ⟨u,⟨hu,?_⟩,?_⟩
  · intro t ht hnt
    have ht' := Ioo_subset_Icc_self ht
    have htop := o.heightOf_pos (Ioo_subset_Ico_self ht)
    rw [o.input_at ht] at hnt
    have he : j.cutoff ≤ v.heightOf t := by
      by_contra! h
      exact hnt.not_ge (early _ ⟨htop.1,h⟩)
    constructor
    · intro s hs
      have hv : s ∈ Ioo 0 (te E) := ⟨ht.1.trans hs.1,hs.2.trans hu.2⟩
      have h₁ := o.heightOf_pos (Ioo_subset_Ico_self hv)
      have h₂ := o.heightOf_anti (Ioo_subset_Icc_self hv) hcc hs.2
      rw [hval] at h₂
      have hg := j.r.rise _ ⟨h₂,h₁.2⟩
      rw [o.input_deriv hv]
      exact (mul_neg_of_neg_of_pos (neg_neg_of_pos hg) (v.flux_pos (Ioo_subset_Ioc_self hv))).le
    · intro s hs
      have hv : s ∈ Ioo 0 (te E) := ⟨hu.1.trans hs.1,hs.2.trans ht.2⟩
      have h₁ := o.heightOf_pos (Ioo_subset_Ico_self hv)
      have h₂ := o.heightOf_anti hcc (Ioo_subset_Icc_self hv) hs.1
      have h₃ := o.heightOf_anti (Ioo_subset_Icc_self hv) ht' hs.2
      rw [hval] at h₂
      have hg := j.negative _ ⟨h₁.1,h₂.le⟩ (he.trans h₃.le)
      rw [o.input_deriv hv]
      exact mul_nonneg (neg_nonneg.mpr hg) (v.flux_pos (Ioo_subset_Ioc_self hv)).le
  · change 0 ≤ o.leg.fold.W (o.leg.visits.heightOf u)^2 + 2*o.leg.visits.input u *
      (o.primitive (o.leg.visits.heightOf 0)-o.primitive (o.leg.visits.heightOf u))
    rw [o.input_at hu,hval,o.heightOf_turn,o.law.matchForce _ (Ioo_subset_Ioc_self j.low_mem)]
    exact (j.area_low g hh).le

include g in
theorem sign_of_shape (he : e.Restoring) (hm : Mi E = Me E) (ho : Changes o.v.v e.v.v)
    (early : ∀ y ∈ Ioo 0 j.cutoff, 0 ≤ o.law.l y) (hb : j.Stationary) :
    iteratedDeriv 3 (Me-Mi) E < 0 :=
  j.sign_of_stationary g he hm ho (fun _ => j.speed g early) hb

include g in
theorem sign_of_one_minimum (he : e.Restoring) (hm : Mi E = Me E) (ho : Changes o.v.v e.v.v)
    (hz : j.cutoff = 0) : iteratedDeriv 3 (Me-Mi) E < 0 :=
  j.sign_of_shape g he hm ho (by simp [hz]) (by simp [Stationary,hz])

end Shape

end Stage

end FourCycles.Jacobi
