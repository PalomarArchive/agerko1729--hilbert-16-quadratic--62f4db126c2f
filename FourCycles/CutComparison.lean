module

public import FourCycles.CutSample

@[expose] public section

/-!
# Excluding a last equality of the two asymmetries

At a last equality the speed ratio is less than one and the
scaled interior height is less than the exterior height.
The remaining forces then have a strict upward contact test.
The resulting inequality of durations contradicts equality of
the remaining signed times.
-/

namespace FourCycles.Excursion.TimedFlight
open Set Filter
open scoped Topology
noncomputable section
variable {r t : ℝ} (e i : TimedFlight r)

/-- At a last equality only the subsequent height portions
of the two profiles need to satisfy these tests. -/
structure Comparison (t : ℝ) : Prop where
  ed : ∀ x ∈ Ioo 0 e.v.h, DifferentiableAt ℝ e.W x
  id : ∀ x ∈ Ioo 0 i.v.h, DifferentiableAt ℝ i.W x
  edd : ∀ x ∈ Ioo (e.x t) e.v.h, DifferentiableAt ℝ (deriv e.W) x
  idd : ∀ x ∈ Ioo (i.x t) i.v.h, DifferentiableAt ℝ (deriv i.W) x
  ep : ∀ x ∈ Ioo (e.x t) e.v.h, 0 < e.W x
  down : ∀ x ∈ Ioo (e.x t) e.v.h, 1/4 ≤ deriv e.W x → deriv (deriv e.W) x < 0
  up : ∀ x ∈ Ioo (i.x t) i.v.h, 1/4 ≤ deriv i.W x → 0 < deriv (deriv i.W) x
  common : ∀ a ∈ Ioo (e.x t) e.v.h, ∀ b ∈ Ioo (i.x t) i.v.h,
    a-e.x t = e.ratio i t*(b-i.x t) → deriv e.W a = deriv i.W b →
    e.ratio i t * deriv (deriv e.W) a < deriv (deriv i.W) b

/-- A corner of the interior slope is allowed away from the tests. -/
structure ComparisonAt (t : ℝ) : Prop where
  ed : ∀ x ∈ Ioo 0 e.v.h, DifferentiableAt ℝ e.W x
  id : ∀ x ∈ Ioo 0 i.v.h, DifferentiableAt ℝ i.W x
  edd : ∀ x ∈ Ioo (e.x t) e.v.h, DifferentiableAt ℝ (deriv e.W) x
  icc : ∀ x ∈ Ioo (i.x t) i.v.h, ContinuousAt (deriv i.W) x
  ep : ∀ x ∈ Ioo (e.x t) e.v.h, 0 < e.W x
  down : ∀ x ∈ Ioo (e.x t) e.v.h, 1/4 ≤ deriv e.W x → deriv (deriv e.W) x < 0
  up : ∀ x ∈ Ioo (i.x t) i.v.h, 1/4 ≤ deriv i.W x → 0 < deriv (deriv i.W) x
  common : ∀ a ∈ Ioo (e.x t) e.v.h, ∀ b ∈ Ioo (i.x t) i.v.h,
    a-e.x t = e.ratio i t*(b-i.x t) → deriv e.W a = deriv i.W b →
    DifferentiableAt ℝ (deriv i.W) b ∧ e.ratio i t * deriv (deriv e.W) a < deriv (deriv i.W) b

variable {e i}

theorem Comparison.weaken (s : Comparison e i t) : ComparisonAt e i t :=
  ⟨s.ed,s.id,s.edd,fun _ h => (s.idd _ h).continuousAt,s.ep,s.down,s.up,
    fun _ ha _ hb h he => ⟨s.idd _ hb,s.common _ ha _ hb h he⟩⟩

theorem Last.excludeAt (h : Last e i t) (s : ComparisonAt e i t)
    (hr : e.v.duration = r) (he : e.v.n.speed e.v.h = 0 ∧ e.v.p.speed e.v.h = 0) : False := by
  have he₁ := e.inside h.ht
  have hi₁ := i.inside h.ht
  have hη := h.pos
  let η := e.ratio i t
  let u := e.v.tail (Ioo_subset_Ico_self he₁) zero_lt_one
  let v := i.v.tail (Ioo_subset_Ico_self hi₁) hη
  have he₂ (x : ℝ) (hx : x ∈ Ioo 0 u.h) : project (e.x t) 1 x ∈ Ioo (e.x t) e.v.h :=
    project_open zero_lt_one hx
  have hi₂ (x : ℝ) (hx : x ∈ Ioo 0 v.h) : project (i.x t) η x ∈ Ioo (i.x t) i.v.h := project_open hη hx
  have he₃ (x : ℝ) (hx : x ∈ Ioo 0 u.h) :=
    translate_deriv zero_lt_one (s.ed _ (Ioo_subset_Ioo_left he₁.1.le (he₂ x hx)))
  have hi₃ (x : ℝ) (hx : x ∈ Ioo 0 v.h) :=
    translate_deriv hη (s.id _ (Ioo_subset_Ioo_left hi₁.1.le (hi₂ x hx)))
  have he₄ (x : ℝ) (hx : x ∈ Ioo 0 u.h) :=
    translate_second zero_lt_one (Ioo_subset_Ioo_left he₁.1.le (he₂ x hx)) s.ed (s.edd _ (he₂ x hx))
  have hi₄ (x : ℝ) (hx : x ∈ Ioo 0 v.h) (hd : DifferentiableAt ℝ (deriv i.W) (project (i.x t) η x)) :=
    translate_second hη (Ioo_subset_Ioo_left hi₁.1.le (hi₂ x hx)) s.id hd
  have hic (x : ℝ) (hx : x ∈ Ioo 0 v.h) : ContinuousAt (deriv (translate i.W (i.x t) η)) x := by
    apply ((s.icc _ (hi₂ x hx)).comp (project_deriv x).continuousAt).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact (hi₃ y hy).deriv
  have hc : u.Curvatures v := by
    refine ⟨(translate_deriv zero_lt_one (by rw [project_zero]; exact s.ed _ he₁)).continuousAt,
      (translate_deriv hη (by rw [project_zero]; exact s.id _ hi₁)).continuousAt,
      ?_,?_,fun x hx => (he₃ x hx).differentiableAt,fun x hx => (hi₃ x hx).differentiableAt,
      fun x hx => (he₄ x hx).differentiableAt,hic,?_,?_,?_⟩
    · simpa only [translate,project_zero,one_mul,force,Function.comp_apply] using! h.force
    · intro x hx; exact mul_pos zero_lt_one (s.ep _ (he₂ x hx))
    · intro x hx hg
      rw [(he₃ x hx).deriv] at hg
      rw [(he₄ x hx).deriv,div_one]
      exact s.down _ (he₂ x hx) hg
    · intro x hx hg
      rw [(hi₃ x hx).deriv] at hg
      have hd := s.up _ (hi₂ x hx) hg
      rw [(hi₄ x hx (differentiableAt_of_deriv_ne_zero hd.ne')).deriv]
      exact div_pos hd hη
    · intro x hx hg
      have h₁ : x ∈ Ioo 0 u.h := ⟨hx.1,hx.2.trans_le (min_le_left _ _)⟩
      have h₂ : x ∈ Ioo 0 v.h := ⟨hx.1,hx.2.trans_le (min_le_right _ _)⟩
      rw [(he₃ x h₁).deriv,(hi₃ x h₂).deriv] at hg
      obtain ⟨hd,hs⟩ := s.common _ (he₂ _ h₁) _ (hi₂ _ h₂) (by
        unfold project η
        rw [div_one,add_sub_cancel_left,add_sub_cancel_left,mul_div_cancel₀ _ hη.ne']) hg
      refine ⟨(hi₄ x h₂ hd).differentiableAt,?_⟩
      rw [(he₄ x h₁).deriv,(hi₄ x h₂ hd).deriv,div_one,lt_div_iff₀ hη,mul_comm]
      exact hs
  have hm : u.n.speed 0 = v.n.speed 0 ∧ u.p.speed 0 = v.p.speed 0 := by
    simp only [u,v,CutFlight.tail,Leg.translated,project_zero,one_mul]
    exact ⟨h.speeds.2,h.speeds.1⟩
  have hu : u.n.speed u.h = 0 ∧ u.p.speed u.h = 0 := by
    simp only [u,CutFlight.tail,Leg.translated,project_end zero_lt_one,he.1,he.2,mul_zero,and_self]
  have hv : v.loss v.h = 0 := by rw [CutFlight.tail_loss,i.cut,mul_zero]
  have hh := hc.duration hm hu hv
  rw [CutFlight.tail_duration,CutFlight.tail_duration,hr,
    e.time _ (Ioo_subset_Ioc_self h.ht),i.time _ (Ioo_subset_Ioc_self h.ht)] at hh
  linarith only [hh,i.span]

theorem Last.exclude (h : Last e i t) (s : Comparison e i t)
    (hr : e.v.duration = r) (he : e.v.n.speed e.v.h = 0 ∧ e.v.p.speed e.v.h = 0) : False :=
  h.excludeAt s.weaken hr he

theorem Pair.orderAt (h : Pair e i) (hr : e.v.duration = r)
    (he : e.v.n.speed e.v.h = 0 ∧ e.v.p.speed e.v.h = 0)
    (hc : ∀ t, Last e i t → ComparisonAt e i t) (ht : t ∈ Ioo 0 r) : e.z t < i.z t := by
  by_contra! hn
  obtain ⟨s,hs⟩ := h.last ht hn
  exact hs.excludeAt (hc _ hs) hr he

theorem Pair.order (h : Pair e i) (hr : e.v.duration = r)
    (he : e.v.n.speed e.v.h = 0 ∧ e.v.p.speed e.v.h = 0)
    (hc : ∀ t, Last e i t → Comparison e i t) (ht : t ∈ Ioo 0 r) : e.z t < i.z t := by
  by_contra! hn
  obtain ⟨s,hs⟩ := h.last ht hn
  exact hs.exclude (hc _ hs) hr he

end
end FourCycles.Excursion.TimedFlight
