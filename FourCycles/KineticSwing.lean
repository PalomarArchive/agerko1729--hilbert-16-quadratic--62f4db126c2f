module

public import FourCycles.KineticWindow
public import FourCycles.GermAlong

@[expose] public section

/-!
# Kinetic graphs in the undivided distance coordinate

Comparison before either rest needs no sign assumption
on the damping. With positive damping, strengthening the
restoring force raises the terminal energy at fixed launch.
-/

open Set Filter
open scoped Topology ContDiff
namespace FourCycles.Shooting
noncomputable section

variable {a b c : ℝ → ℝ} {h x y k E H : ℝ}

def speed (x : ℝ) := Real.sqrt (2*x)

theorem speed_pos (h : 0 < x) : 0 < speed x := Real.sqrt_pos.mpr (mul_pos zero_lt_two h)
theorem speed_sq (h : 0 ≤ x) : speed x^2 = 2*x := Real.sq_sqrt (mul_nonneg zero_le_two h)
theorem speed_lt (hx : 0 ≤ x) (h : x < y) : speed x < speed y :=
  Real.sqrt_lt_sqrt (mul_nonneg zero_le_two hx) (mul_lt_mul_of_pos_left h zero_lt_two)
theorem speed_cont : Continuous speed := (continuous_const.mul continuous_id).sqrt
@[simp] theorem speed_zero : speed 0 = 0 := by simp [speed]

structure Leg (a b : ℝ → ℝ) (h : ℝ) where
  u : ℝ → ℝ
  c : ContinuousOn u (Icc 0 h)
  pos : ∀ x ∈ Ico 0 h, 0 < u x
  zero : u h = 0
  rate : ∀ x ∈ Ioo 0 h, HasDerivAt u (a x*speed (u x)+b x) x

namespace Leg
variable (v : Leg a b h) (w : Leg a c k)

theorem nonneg (hx : x ∈ Icc 0 h) : 0 ≤ v.u x := by
  rcases hx.2.lt_or_eq with ht | rfl
  · exact (v.pos _ ⟨hx.1,ht⟩).le
  exact v.zero.ge

theorem velocity (hx : x ∈ Ioo 0 h) :
    HasDerivAt (speed ∘ v.u) (a x+b x/speed (v.u x)) x := by
  have hp := v.pos _ (Ioo_subset_Ico_self hx)
  refine (((v.rate x hx).const_mul 2).sqrt (mul_ne_zero two_ne_zero hp.ne')).congr_deriv ?_
  change 2*(a x*speed (v.u x)+b x)/(2*speed (v.u x)) = _
  field_simp [(speed_pos hp).ne']

theorem factor (ha : ∀ x ∈ Icc 0 h, ContinuousAt a x) (hx : x ∈ Ioo 0 (min h k)) :
    ∃ m : ℝ → ℝ, (∀ x, 0 < m x) ∧ ContinuousOn (m*(v.u-w.u)) (Icc 0 x) ∧
      ∀ y ∈ Ioo 0 x, HasDerivAt (m*(v.u-w.u)) (m y*(b y-c y)) y := by
  have hv := hx.2.trans_le (min_le_left _ _)
  have hw := hx.2.trans_le (min_le_right _ _)
  have v' := v.c.mono (Icc_subset_Icc_right hv.le)
  have w' := w.c.mono (Icc_subset_Icc_right hw.le)
  let B := fun y => -(2*a y)/(speed (v.u y)+speed (w.u y))
  have hp (y : ℝ) (hy : y ∈ Icc 0 x) : 0 < speed (v.u y)+speed (w.u y) :=
    add_pos (speed_pos (v.pos _ ⟨hy.1,hy.2.trans_lt hv⟩)) (speed_pos (w.pos _ ⟨hy.1,hy.2.trans_lt hw⟩))
  have hc : ContinuousOn B (Icc 0 x) := by
    have hu : ContinuousOn a (Icc 0 x) := fun y hy => (ha _ ⟨hy.1,hy.2.trans hv.le⟩).continuousWithinAt
    exact (continuousOn_const.mul hu).neg.div ((speed_cont.comp_continuousOn v').add
      (speed_cont.comp_continuousOn w')) (fun _ hy => (hp _ hy).ne')
  let g := B ∘ fun y => (projIcc 0 x hx.1.le y : ℝ)
  have hg : Continuous g := hc.comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) (fun y => (projIcc 0 x hx.1.le y).property)
  let m := fun y => Real.exp (∫ s in 0..y, g s)
  have hd (y : ℝ) : HasDerivAt m (m y*g y) y := (hg.integral_hasStrictDerivAt 0 y).hasDerivAt.exp
  refine ⟨m,fun _ => Real.exp_pos _,(continuous_iff_continuousAt.mpr (fun y => (hd y).continuousAt)).continuousOn.mul
    (v'.sub w'),?_⟩
  intro y hy
  have h₁ : y ∈ Ioo 0 h := ⟨hy.1,hy.2.trans hv⟩
  have h₂ : y ∈ Ioo 0 k := ⟨hy.1,hy.2.trans hw⟩
  refine ((hd y).mul ((v.rate y h₁).sub (w.rate y h₂))).congr_deriv ?_
  have he : g y = B y := by dsimp only [g,Function.comp_apply]; rw [projIcc_of_mem _ (Ioo_subset_Icc_self hy)]
  rw [he,Pi.sub_apply]
  have hpos := hp y (Ioo_subset_Icc_self hy)
  unfold B
  field_simp
  linear_combination (m y*a y)*speed_sq (v.nonneg (Ioo_subset_Icc_self h₁)) -
    (m y*a y)*speed_sq (w.nonneg (Ioo_subset_Icc_self h₂))

theorem compare (ha : ∀ x ∈ Icc 0 h, ContinuousAt a x) (hu : w.u 0 ≤ v.u 0)
    (hf : ∀ x ∈ Ioo 0 (min h k), c x < b x) (hx : x ∈ Ioo 0 (min h k)) : w.u x < v.u x := by
  obtain ⟨m,hp,hc,hd⟩ := v.factor w ha hx
  have hh := Excursion.rises hx.1 hc (fun y hy => (hd y hy).deriv.symm ▸
    mul_pos (hp _) (sub_pos.mpr (hf _ ⟨hy.1,hy.2.trans hx.2⟩)))
  exact sub_pos.mp (pos_of_mul_pos_right ((mul_nonneg (hp _).le (sub_nonneg.mpr hu)).trans_lt hh) (hp _).le)

theorem ordered (w : Leg a b k) (ha : ∀ x ∈ Icc 0 h, ContinuousAt a x)
    (hx : x ∈ Ioo 0 (min h k)) : ∃ l > (0:ℝ), v.u x-w.u x = l*(v.u 0-w.u 0) := by
  obtain ⟨m,hp,hc,hd⟩ := v.factor w ha hx
  obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope (m*(v.u-w.u)) (fun y => m y*(b y-b y)) hx.1 hc hd
  simp only [sub_self,mul_zero,sub_zero,Pi.mul_apply,Pi.sub_apply] at he
  refine ⟨m 0/m x,div_pos (hp _) (hp _),?_⟩
  rw [div_mul_eq_mul_div,eq_div_iff (hp x).ne']
  linarith only [(eq_div_iff hx.1.ne').mp he]

theorem reach (hh : 0 < h) (hc : ∀ x ∈ Ioo 0 (min h k), w.u x ≤ v.u x) : k ≤ h := by
  by_contra! hn
  rw [min_eq_left hn.le] at hc
  have hm : h ∈ closure (Ioo 0 h) := by rw [closure_Ioo hh.ne]; exact right_mem_Icc.mpr hh.le
  have hw := w.c.mono (Icc_subset_Icc_right hn.le)
  have hv := v.c
  rw [←closure_Ioo hh.ne] at hw hv
  exact (w.pos _ ⟨hh.le,hn⟩).not_ge ((le_on_closure hc hw hv hm).trans_eq v.zero)

end Leg

structure Swing (a b : ℝ → ℝ) (E H : ℝ) where
  h : ℝ
  pos : 0 < h
  ca : ∀ x ∈ Icc 0 h, ContinuousAt a x
  cb : ∀ x ∈ Icc 0 h, ContinuousAt b x
  turn : b h < 0
  u : Leg (-a) b h
  v : Leg a b h
  first : u.u 0 = E
  last : v.u 0 = H

theorem Leg.smaller (v : Leg a b h) (w : Leg a b k) (ha : ∀ x ∈ Icc 0 h, ContinuousAt a x)
    (hh : 0 < h) (hb : b h < 0) (hc : ContinuousAt b h) (hi : w.u 0 < v.u 0) : k < h := by
  have H (x : ℝ) (hx : x ∈ Ioo 0 (min h k)) : w.u x < v.u x := by
    obtain ⟨l,hl,he⟩ := v.ordered w ha hx
    exact sub_pos.mp (he.symm ▸ mul_pos hl (sub_pos.mpr hi))
  apply (v.reach w hh (fun x hx => (H x hx).le)).lt_of_ne
  rintro rfl
  rw [min_self] at H
  obtain ⟨m,hm,hmin⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    ((hc.eventually_lt continuousAt_const hb).filter_mono nhdsWithin_le_nhds)
  obtain ⟨l,hl,hl'⟩ := exists_between (max_lt hm hh)
  have hp := (le_max_right _ _).trans_lt hl
  have he := Excursion.rises hl'
    (((speed_cont.comp_continuousOn v.c).sub (speed_cont.comp_continuousOn w.c)).mono
      (Icc_subset_Icc_left hp.le)) (by
    intro y hy
    have h₀ := hmin ⟨(le_max_left _ _).trans_lt (hl.trans hy.1),hy.2⟩
    have h₁ : y ∈ Ioo 0 k := ⟨hp.trans hy.1,hy.2⟩
    have h₂ := w.pos _ (Ioo_subset_Ico_self h₁)
    have h₃ := speed_lt h₂.le (H _ h₁)
    have hn : b y/speed (w.u y) < b y/speed (v.u y) := (div_lt_div_iff₀ (speed_pos h₂)
      ((speed_pos h₂).trans h₃)).mpr (mul_lt_mul_of_neg_left h₃ h₀)
    change 0 < deriv (speed ∘ v.u - speed ∘ w.u) y
    rw [((v.velocity h₁).sub (w.velocity h₁)).deriv]
    linarith only [hn])
  change speed (v.u l)-speed (w.u l) < speed (v.u k)-speed (w.u k) at he
  rw [v.zero,w.zero,sub_self,sub_neg] at he
  exact he.not_gt (speed_lt (w.pos _ ⟨hp.le,hl'⟩).le (H _ ⟨hp,hl'⟩))

namespace Swing
variable {P N : ℝ} (v : Swing a b E H)

include v

theorem positive : 0 < E ∧ 0 < H :=
  ⟨(v.u.pos _ ⟨le_rfl,v.pos⟩).trans_eq v.first,(v.v.pos _ ⟨le_rfl,v.pos⟩).trans_eq v.last⟩

theorem size (w : Swing a b P N) (hp : P ≤ E) : w.h ≤ v.h := by
  apply v.u.reach w.u v.pos
  intro x hx
  obtain ⟨l,hl,he⟩ := v.u.ordered w.u (fun x hx => (v.ca _ hx).neg) hx
  rw [v.first,w.first] at he
  exact sub_nonneg.mp (he.symm ▸ mul_nonneg hl.le (sub_nonneg.mpr hp))

theorem strict_size (w : Swing a b P N) (hp : P < E) : w.h < v.h :=
  v.u.smaller w.u (fun _ hx => (v.ca _ hx).neg) v.pos v.turn (v.cb _ (right_mem_Icc.mpr v.pos.le))
    (w.first.trans_lt (hp.trans_eq v.first.symm))

def flip : Swing (-a) b H E where
  h := v.h
  pos := v.pos
  ca _ hx := (v.ca _ hx).neg
  cb := v.cb
  turn := v.turn
  u := ⟨v.v.u,v.v.c,v.v.pos,v.v.zero,by simpa using v.v.rate⟩
  v := v.u
  first := v.last
  last := v.first

theorem order (w : Swing a b P N) (hp : P ≤ E) : N ≤ H :=
  le_of_not_gt (fun hn => (v.size w hp).not_gt (w.flip.strict_size v.flip hn))

theorem unique (w : Swing a b E N) : H = N := le_antisymm (w.order v le_rfl) (v.order w le_rfl)

def loss := v.u.u-v.v.u

theorem ldc : ContinuousOn v.loss (Icc 0 v.h) := v.u.c.sub v.v.c

theorem ldd (hx : x ∈ Ioo 0 v.h) :
    HasDerivAt v.loss (-a x*(speed (v.u.u x)+speed (v.v.u x))) x :=
  ((v.u.rate _ hx).sub (v.v.rate _ hx)).congr_deriv (by rw [Pi.neg_apply]; ring)

theorem loss_start : v.loss 0 = E-H := by simp [loss,v.first,v.last]
theorem loss_end : v.loss v.h = 0 := by simp [loss,v.u.zero,v.v.zero]

theorem loss_anti (hd : ∀ x ∈ Ioo 0 v.h, 0 < a x) : StrictAntiOn v.loss (Icc 0 v.h) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) v.ldc
  rw [interior_Icc]
  intro x hx
  have he := Ioo_subset_Ico_self hx
  rw [(v.ldd hx).deriv]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (hd _ hx)) (add_pos (speed_pos (v.u.pos _ he)) (speed_pos (v.v.pos _ he)))

theorem raises (w : Swing a c E N) (hd : ∀ x ∈ Ioo 0 v.h, 0 < a x)
    (hp : ∀ x ∈ Ioo 0 v.h, c x < b x) : w.h ≤ v.h ∧ H < N := by
  have hf (x : ℝ) (hx : x ∈ Ioo 0 (min v.h w.h)) := hp x ⟨hx.1,hx.2.trans_le (min_le_left _ _)⟩
  have hu {x : ℝ} (hx : x ∈ Ioo 0 (min v.h w.h)) :=
    v.u.compare w.u (fun _ hy => (v.ca _ hy).neg) (w.first.trans v.first.symm).le hf hx
  have hw := v.u.reach w.u v.pos (fun _ hx => (hu hx).le)
  refine ⟨hw,?_⟩
  by_contra! hn
  have hv {x : ℝ} (hx : x ∈ Ioo 0 (min v.h w.h)) :=
    v.v.compare w.v v.ca (w.last.trans_le (hn.trans_eq v.last.symm)) hf hx
  rw [min_eq_right hw] at hu hv
  have ht := Excursion.rises w.pos (w.ldc.sub (v.ldc.mono (Icc_subset_Icc_right hw))) (by
    intro x hx
    change 0 < deriv (w.loss-v.loss) x
    have he := Ioo_subset_Ioo_right hw hx
    rw [((w.ldd hx).sub (v.ldd he)).deriv,sub_pos]
    exact mul_lt_mul_of_neg_left (add_lt_add (speed_lt (w.u.pos _ (Ioo_subset_Ico_self hx)).le (hu hx))
      (speed_lt (w.v.pos _ (Ioo_subset_Ico_self hx)).le (hv hx))) (neg_neg_of_pos (hd _ he)))
  change w.loss 0-v.loss 0 < w.loss w.h-v.loss w.h at ht
  rw [w.loss_start,v.loss_start,w.loss_end] at ht
  have he := (v.loss_anti hd).antitoneOn ⟨w.pos.le,hw⟩ (right_mem_Icc.mpr v.pos.le) hw
  linarith only [v.loss_end,he,ht,hn]

end Swing

def fromTraversal {M τ : ℝ → ℝ} {test : ℝ → Prop}
    (w : Response.Traversal M τ E test) (ht : w.b w.h < 0) : Swing w.a w.b E (M E) where
  h := w.h
  pos := w.pos
  ca x hx := (w.ca x hx).continuousAt
  cb x hx := (w.cb x hx).continuousAt
  turn := ht
  u := ⟨fun x => w.f (E,x),w.energies.1,fun _ hx => by
    have h := Real.sqrt_pos.mp (w.left hx).1.positive
    exact pos_of_mul_pos_right h zero_le_two,by
    rw [w.energy_f (right_mem_Icc.mpr w.pos.le),Response.energy,w.rest]
    norm_num,fun x hx => (w.left (Ioo_subset_Ico_self hx)).1.kinetic⟩
  v := ⟨fun x => w.g (E,x),w.energies.2,fun _ hx => by
    have h := Real.sqrt_pos.mp (w.right hx).1.positive
    exact pos_of_mul_pos_right h zero_le_two,by
    rw [w.energy_g (right_mem_Icc.mpr w.pos.le),←w.turn,Response.energy,w.rest]
    norm_num,fun x hx => (w.right (Ioo_subset_Ico_self hx)).1.kinetic⟩
  first := w.initial.eq_of_nhds
  last := w.final.eq_of_nhds

end
end FourCycles.Shooting
