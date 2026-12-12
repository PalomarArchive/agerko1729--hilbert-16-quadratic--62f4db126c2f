module

public import FourCycles.BelowShiftSlope
public import FourCycles.SwingProfile

@[expose] public section

/-!
# The two stages of the below-root modification (§6.3)

The first derivative agrees across the interior cut. We leave
the curvature at the join out of the differentiability claims.
-/
namespace FourCycles.DoubleParams.Below
open Set Filter
open scoped Topology
noncomputable section
variable {p : DoubleParams} {y u l k : ℝ}

namespace Transition
variable (t : Transition p)

def cut (f g : ℝ → ℝ) (y : ℝ) := if y ≤ t.Y then f y else g y

def bump (l y : ℝ) := l*(f p t.Y - f p y)
def move (l y : ℝ) := t.cut (t.bump l) 0 y
def part (l y : ℝ) := f p y + t.move l y
def factor (l y : ℝ) := if y ≤ t.Y then 1-l else 1

def outgoing (l k : ℝ) : Shape :=
  ⟨fun y => p.D y+l*(f p t.Y-f p y)+k,slopeL p l,curvL p l⟩

def incoming (l : ℝ) : Shape {t.Y} :=
  ⟨fun y => if y ≤ t.Y then p.D y+l*(f p t.Y-f p y) else p.D y,
    t.cut (slopeL p l) p.slope,t.cut (curvL p l) (curv p)⟩

theorem incoming_W (l y : ℝ) : (t.incoming l).W y=p.D y+t.move l y := by
  by_cases h : y ≤ t.Y <;> simp [incoming,move,cut,bump,h]

theorem incoming_P (l y : ℝ) : (t.incoming l).P y=p.slope y+(t.factor l y-1)*RS p (δ p-1) y := by
  by_cases h : y ≤ t.Y <;> simp [incoming,cut,slopeL,factor,h]
  ring

theorem above (l : ℝ) (hy : t.Y<y) :
    (t.incoming l).P y=p.slope y ∧ (t.incoming l).Q y=curv p y := by
  simp [incoming,cut,hy.not_ge]

theorem outgoing_valid (s : Range p) (l k : ℝ) : (t.outgoing l k).Valid p (Ioo (floor p) 1) := by
  have hh (y : ℝ) (hy : y ∈ Ioo (floor p) 1) : y ∈ Ioo 0 p.K :=
    ⟨(floor_pos p s.hq).trans hy.1,hy.2.trans s.hp.1⟩
  have ht (y : ℝ) (hy : y ∈ Ioo (floor p) 1) := s.slopeL_d l (hh y hy) hy.2.ne
  refine ⟨?_,fun y hy => (ht y hy).continuousAt,fun y hy _ => ht y hy⟩
  intro y hy
  have hs := hh y hy
  have hv := ((s.f_d hs hy.2.ne).const_sub (f p t.Y)).const_mul l
  apply (((p.D_deriv s.hp hs.1 hy.2.ne hs.2.ne).add hv).add_const k).congr_deriv
  unfold outgoing slopeL; ring

variable {F G : ℝ → ℝ}

theorem cut_low (hy : y<t.Y) : t.cut F G =ᶠ[𝓝 y] F := by
  filter_upwards [eventually_lt_nhds hy] with x hx
  exact ite_eq_left hx.le

theorem cut_high (hy : t.Y<y) : t.cut F G =ᶠ[𝓝 y] G := by
  filter_upwards [eventually_gt_nhds hy] with x hx
  exact ite_eq_right hx.not_ge

private theorem cut_right (he : F t.Y=G t.Y) {u : ℝ} (h : t.Y ≤ u) :
    t.cut F G u=G u := by
  rcases h.eq_or_lt with rfl|ht
  · rw [cut,ite_eq_left le_rfl,he]
  exact ite_eq_right ht.not_ge

theorem cut_cont (he : F t.Y=G t.Y) (h : ContinuousAt F y) (g : ContinuousAt G y) :
    ContinuousAt (t.cut F G) y := by
  rcases lt_trichotomy y t.Y with ht|rfl|ht
  · exact h.congr_of_eventuallyEq (t.cut_low ht)
  · have hl : ContinuousWithinAt (t.cut F G) (Iic t.Y) t.Y :=
      h.continuousWithinAt.congr (fun _ hx => ite_eq_left hx) (ite_eq_left le_rfl)
    have hr : ContinuousWithinAt (t.cut F G) (Ici t.Y) t.Y :=
      g.continuousWithinAt.congr (fun _ hx => t.cut_right he hx) (t.cut_right he le_rfl)
    exact (hl.union hr).continuousAt (by rw [Iic_union_Ici]; exact univ_mem)
  exact g.congr_of_eventuallyEq (t.cut_high ht)

theorem cut_d (he : F t.Y=G t.Y) (h : HasDerivAt F u t.Y) (g : HasDerivAt G u t.Y) :
    HasDerivAt (t.cut F G) u t.Y := by
  have hl : HasDerivWithinAt (t.cut F G) u (Iic t.Y) t.Y :=
    h.hasDerivWithinAt.congr (fun _ hx => ite_eq_left hx) (ite_eq_left le_rfl)
  have hr : HasDerivWithinAt (t.cut F G) u (Ici t.Y) t.Y :=
    g.hasDerivWithinAt.congr (fun _ hx => t.cut_right he hx) (t.cut_right he le_rfl)
  exact (hl.union hr).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)

theorem move_cont (l : ℝ) (hy : y ∈ Ioo 0 p.K) : ContinuousAt (t.move l) y :=
  t.cut_cont (by simp [bump]) (continuousAt_const.mul (continuousAt_const.sub (f_cont hy))) continuousAt_const

theorem part_cont (l : ℝ) (hy : y ∈ Ioo 0 p.K) : ContinuousAt (t.part l) y :=
  (f_cont hy).add (t.move_cont l hy)

theorem move_d (s : Range p) (l : ℝ) (hy : y ∈ Ioo 0 p.K) (hn : y ≠ 1) :
    HasDerivAt (t.move l) (-p.Fd y*(t.factor l y-1)*RS p (δ p-1) y) y := by
  have h : HasDerivAt (t.bump l) (l*p.Fd y*RS p (δ p-1) y) y :=
    (((s.f_d hy hn).const_sub (f p t.Y)).const_mul l).congr_deriv (by ring)
  rcases lt_trichotomy y t.Y with ht|rfl|ht
  · rw [factor,ite_eq_left ht.le]
    exact (h.congr_of_eventuallyEq (t.cut_low ht)).congr_deriv (by ring)
  · rw [t.stop,mul_zero] at h ⊢
    exact t.cut_d (by simp [bump]) h (hasDerivAt_const _ _)
  rw [factor,ite_eq_right ht.not_ge,sub_self,mul_zero,zero_mul]
  exact (hasDerivAt_const _ _).congr_of_eventuallyEq (t.cut_high ht)

theorem part_d (s : Range p) (l : ℝ) (hy : y ∈ Ioo 0 p.K) (hn : y ≠ 1) :
    HasDerivAt (t.part l) (-p.Fd y*t.factor l y*RS p (δ p-1) y) y :=
  ((s.f_d hy hn).add (t.move_d s l hy hn)).congr_deriv (by ring)

theorem incoming_valid (s : Range p) (l : ℝ) : (t.incoming l).Valid p (Ioo 1 p.K) := by
  have hs (y : ℝ) (hy : y ∈ Ioo 1 p.K) : y ∈ Ioo 0 p.K := ⟨zero_lt_one.trans hy.1,hy.2⟩
  have ht (y : ℝ) (hy : y ∈ Ioo 1 p.K) := s.slopeL_d l (hs _ hy) hy.1.ne'
  have hu (y : ℝ) (hy : y ∈ Ioo 1 p.K) := s.slope_d (hs _ hy) hy.1.ne'
  constructor
  · intro y hy
    rw [funext (t.incoming_W l),t.incoming_P]
    exact ((p.D_deriv s.hp (hs _ hy).1 hy.1.ne' hy.2.ne).add (t.move_d s l (hs _ hy) hy.1.ne')).congr_deriv (by ring)
  · intro y hy
    exact t.cut_cont (by simp [slopeL,t.stop]) (ht _ hy).continuousAt (hu _ hy).continuousAt
  intro y hy h
  change y≠t.Y at h
  change HasDerivAt (t.cut (slopeL p l) p.slope) (-p.Fd y*t.cut (curvL p l) (curv p) y) y
  rcases lt_or_gt_of_ne h with h|h
  · rw [show t.cut (curvL p l) (curv p) y=curvL p l y from ite_eq_left h.le]
    exact (ht y hy).congr_of_eventuallyEq (t.cut_low h)
  rw [show t.cut (curvL p l) (curv p) y=curv p y from ite_eq_right h.not_ge]
  exact (hu y hy).congr_of_eventuallyEq (t.cut_high h)

theorem above_of_negative (hl : l≤1) (hy : 1<y) (hh : t.factor l y*RS p (δ p-1) y<0) :
    t.Y<y := by
  by_contra! hn
  rw [factor,ite_eq_left hn] at hh
  rcases hn.eq_or_lt with rfl|ht
  · rw [t.stop,mul_zero] at hh; exact hh.false
  exact hh.not_ge (mul_nonneg (sub_nonneg.mpr hl) (t.rise _ ⟨hy,ht⟩).le)

end Transition
end
end FourCycles.DoubleParams.Below
