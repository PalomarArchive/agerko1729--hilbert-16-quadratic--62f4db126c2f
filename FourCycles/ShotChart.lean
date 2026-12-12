module

public import FourCycles.ShotCriterion
public import FourCycles.BackChart

@[expose] public section

/-! # Monotone shots in a mechanical chart -/
namespace FourCycles.Slide
open Set
noncomputable section

variable (c : Perko.Chart) (s : ℝ) {m a : ℝ}

def turn (c : Perko.Chart) (a : ℝ) : Plane := (-c.g/a,a)
abbrev side := Response.upperSide c 1
def mult (y : ℝ) := (side c).weight y / y
def push (y : ℝ) := s*(side c).weight y*c.R y
def drag (y : ℝ) := c.damping y*mult c y
def weighted (z : Plane) := s*(side c).v z

theorem mult_pos {y : ℝ} (hy : 0 < y) : 0 < mult c y := by
  unfold mult Response.Side.weight side Response.upperSide
  dsimp; positivity

theorem rhs (p : Plane) : (c.field.eval p).2=p.1*p.2+c.g := by
  simp [Field.eval,Perko.Chart.field,Poly.eval]

theorem weighted_eq {p : Plane} (hy : 0 < p.2) :
    weighted c s p = mult c p.2*V s c.field p := by
  unfold mult V weighted Response.Side.v
  rw [rhs]
  field_simp

theorem weight_d {z : ℝ → Plane} {t : ℝ} (hd : HasDerivAt z (c.field.eval (z t)) t)
    (hy : 0 < (z t).2) :
    HasDerivAt (weighted c s ∘ z)
      (drag c (z t).2*V s c.field (z t)+push c s (z t).2) t := by
  apply (((side c).ode hd hy).2.const_mul s).congr_deriv
  have he := weighted_eq c s hy
  unfold weighted at he
  unfold drag push
  linear_combination c.damping (z t).2 * he

theorem acceleration {z : ℝ → Plane} {t : ℝ} (hd : HasDerivAt z (c.field.eval (z t)) t)
    (hy : 0 < (z t).2) (h : (c.field.eval (z t)).2=0) :
    HasDerivAt (V s c.field ∘ z) (s*c.R (z t).2*(z t).2) t := by
  have hx : z t=turn c (z t).2 := by
    refine Prod.ext ?_ rfl
    change (z t).1 = -c.g/(z t).2
    rw [eq_div_iff hy.ne']
    rw [rhs] at h
    linarith
  have he : (c.field.eval (z t)).1=c.R (z t).2 := by
    rw [hx]; rfl
  have h₁ : HasDerivAt (fun u => (z u).1) (c.field.eval (z t)).1 t := hd.fst
  have h₂ : HasDerivAt (fun u => (z u).2) (c.field.eval (z t)).2 t := hd.snd
  have hu := (((h₁.mul h₂).add_const c.g).const_mul s)
  have hf : V s c.field ∘ z = fun x => s*((z x).1*(z x).2+c.g) :=
    funext (fun x => congrArg (s*·) (rhs c (z x)))
  rw [hf]
  apply hu.congr_deriv
  rw [h,he]
  ring

/-- Uniform coefficients available on a compact restoring interval. -/
structure Bounds (c : Perko.Chart) (s : ℝ) (I : Set ℝ) (ε H : ℝ) : Prop where
  eps : 0 < ε
  high : 0 < H
  range : ∀ y ∈ I, 0 < y ∧ 0 < s*c.R y
  mult : ∀ y ∈ I, mult c y ≤ H
  drag : ∀ y ∈ I, |drag c y| ≤ H
  push : ∀ y ∈ I, push c s y ∈ Icc ε H

theorem bounds_exist {I : Set ℝ} (hc : IsCompact I) (hn : I.Nonempty)
    (hh : ∀ y ∈ I, 0 < y ∧ 0 < s*c.R y) : ∃ ε H, Bounds c s I ε H := by
  have hw (y : ℝ) : 0 < (side c).weight y := by
    unfold side Response.Side.weight Response.upperSide
    dsimp; positivity
  have pos (y : ℝ) (hy : y ∈ I) : 0 < push c s y := by
    unfold push
    rw [mul_right_comm]
    exact mul_pos (hh _ hy).2 (hw y)
  have hp : ContinuousOn (push c s) I := by
    intro y hy
    have h := (hh y hy).1.ne'
    apply ContinuousAt.continuousWithinAt
    unfold push Response.Side.weight Perko.Chart.R Poly.eval
    fun_prop (disch := assumption)
  let f := fun y => max (mult c y) (max |drag c y| (push c s y))
  have hm : ContinuousOn f I := by
    intro y hy
    have h := (hh y hy).1.ne'
    unfold f
    have h₁ : ContinuousAt (mult c) y := by
      unfold mult Response.Side.weight
      fun_prop (disch := assumption)
    have h₂ : ContinuousAt (drag c) y := by
      unfold drag Perko.Chart.damping
      fun_prop (disch := assumption)
    exact h₁.continuousWithinAt.max (h₂.abs.continuousWithinAt.max (hp y hy))
  obtain ⟨u,hu,hmin⟩ := hc.exists_isMinOn hn hp
  obtain ⟨v,hv,hmax⟩ := hc.exists_isMaxOn hn hm
  refine ⟨push c s u,f v,pos u hu,(mult_pos c (hh v hv).1).trans_le (le_max_left _ _),
    hh,fun y hy => (le_max_left _ _).trans (hmax hy),
    fun y hy => ((le_max_left _ _).trans (le_max_right _ _)).trans (hmax hy),
    fun y hy => ⟨hmin hy,((le_max_right _ _).trans (le_max_right _ _)).trans (hmax hy)⟩⟩

variable {s}

theorem between {a m y : ℝ} (h : s*a < s*m) (hy : s*y ∈ Icc (s*a) (s*m)) :
    y ∈ uIcc a m := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · rw [uIcc_of_ge ((mul_lt_mul_left_of_neg hs).mp h).le]
    exact ⟨(mul_le_mul_left_of_neg hs).mp hy.2,(mul_le_mul_left_of_neg hs).mp hy.1⟩
  · simp at h
  · rw [uIcc_of_le ((mul_lt_mul_iff_right₀ hs).mp h).le]
    exact ⟨(mul_le_mul_iff_right₀ hs).mp hy.1,(mul_le_mul_iff_right₀ hs).mp hy.2⟩

theorem turn_rest {a : ℝ} (h : 0 < a) : (c.field.eval (turn c a)).2 = 0 := by
  rw [rhs]
  change (-c.g/a)*a + c.g=0
  rw [div_mul_cancel₀ _ h.ne',neg_add_cancel]

variable {c} {ε H : ℝ} {I : Set ℝ}

theorem Bounds.corridor (h : Bounds c s I ε H) (hm : s*a < s*m) (hi : uIcc a m ⊆ I) :
    Corridor c.field s (turn c a) m (weighted c s) ε H := by
  have hn : s ≠ 0 := by rintro rfl; simp at hm
  have ha := (h.range a (hi left_mem_uIcc)).1
  have hr : V s c.field (turn c a)=0 := by simp [V,turn_rest c ha]
  have mid {u : Plane} (hy : Y s u ∈ Icc (Y s (turn c a)) (s*m)) := between hm hy
  refine ⟨hm,h.eps,h.high,hr,?_,?_,?_,?_,?_⟩
  · rw [weighted_eq c s (show 0 < (turn c a).2 from ha),hr,mul_zero]
  · intro u hy hv
    have hy' := hi (mid hy)
    rw [weighted_eq c s (h.range _ hy').1]
    exact ⟨mul_nonneg (mult_pos _ (h.range _ hy').1).le hv,mul_le_mul_of_nonneg_right (h.mult _ hy') hv⟩
  · intro z t hd hy hv
    obtain ⟨hh,hp⟩ := h.range _ (hi (mid hy))
    have he : (c.field.eval (z t)).2 = 0 := (mul_eq_zero.mp hv).resolve_left hn
    rw [(acceleration c s hd hh he).deriv]
    exact mul_pos hp hh
  · intro z t hd hy hv
    have hy' := hi (mid hy)
    have he := weight_d c s hd (h.range _ hy').1
    refine ⟨he.differentiableAt,?_⟩
    rw [he.deriv]
    obtain ⟨h₁,h₂⟩ := abs_le.mp (h.drag _ hy')
    obtain ⟨h₃,h₄⟩ := h.push _ hy'
    constructor <;> linarith only [mul_le_mul_of_nonneg_right h₁ hv,
      mul_le_mul_of_nonneg_right h₂ hv,h₃,h₄]
  intro L _
  let K := uIcc a m ×ˢ Icc 0 L
  let f : Plane → Plane := fun w => (w.2/(s*(side c).weight w.1)-c.g/w.1,w.1)
  have hc : IsCompact K := isCompact_uIcc.prod isCompact_Icc
  have hf : ContinuousOn f K := by
    intro w hw
    have hp := (h.range w.1 (hi hw.1)).1.ne'
    have he := mul_ne_zero hn ((side c).weight_ne w.1)
    have hh : ContinuousAt (fun z : Plane => (side c).weight z.1) w := by
      unfold Response.Side.weight; fun_prop (disch := assumption)
    exact (((continuousAt_snd.div (continuousAt_const.mul hh) he).sub
      (continuousAt_const.div continuousAt_fst hp)).prodMk continuousAt_fst).continuousWithinAt
  refine ⟨f '' K,hc.image_of_continuousOn hf,fun u hy hv => ⟨(u.2,weighted c s u),⟨mid hy,hv⟩,?_⟩⟩
  have hw := (side c).weight_ne u.2
  have hu := (h.range _ (hi (mid hy))).1
  refine Prod.ext ?_ rfl
  dsimp [f,weighted,Response.Side.v]
  field_simp; ring

theorem shot_exists (h : s*a < s*m) (hh : ∀ y ∈ uIcc a m, 0 < y ∧ 0 < s*c.R y) :
    Nonempty (Shot c.field (turn c a) m) := by
  obtain ⟨ε,H,hb⟩ := bounds_exist c s isCompact_uIcc ⟨a,left_mem_uIcc⟩ hh
  exact (hb.corridor h Subset.rfl).reaches

theorem reverse_exists (h : s*a < s*m) (hh : ∀ y ∈ uIcc a m, 0 < y ∧ 0 < s*c.R y) :
    Nonempty (Shot c.field.reverse (turn c a) m) := by
  have he : ∀ y ∈ uIcc a m, 0 < y ∧ 0 < s*c.back.R y := by
    simpa only [Perko.Chart.back_force] using hh
  obtain ⟨v⟩ := shot_exists h he
  let f := fun u : Plane => (-u.1,u.2)
  have hw (u : Plane) : c.field.reverse.eval (f u) = f (c.back.field.eval u) := by
    rw [Field.eval_reverse]
    apply Prod.ext <;> dsimp [f,Field.eval,Perko.Chart.back,Perko.Chart.field,Poly.eval] <;> ring
  refine ⟨⟨f ∘ v.z,v.d,v.pos,?_,?_,v.endrow,?_⟩⟩
  · intro t ht
    simp only [Function.comp_apply,hw]
    have h₁ : HasDerivAt (fun u => (v.z u).1) (c.back.field.eval (v.z t)).1 t := (v.ode t ht).fst
    have h₂ : HasDerivAt (fun u => (v.z u).2) (c.back.field.eval (v.z t)).2 t := (v.ode t ht).snd
    exact h₁.neg.prodMk h₂
  · rw [Function.comp_apply,v.start]
    dsimp [f,turn,Perko.Chart.back]
    congr 1; ring
  intro t ht
  rw [Function.comp_apply,hw]
  exact v.forward t ht

end
end FourCycles.Slide
