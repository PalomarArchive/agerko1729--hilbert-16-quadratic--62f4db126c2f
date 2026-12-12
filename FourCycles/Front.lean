module

public import FourCycles.SwingMutation

@[expose] public section

/-!
# A positive kinetic graph ending on a transverse section

The parameter W is the energy at the terminal section l. The graph
is positive at both ends. Damping can have either sign.
-/

open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace FourCycles.Shooting
variable {a b : ℝ → ℝ} {l W : ℝ}

structure Front (a b : ℝ → ℝ) (l W : ℝ) where
  u : ℝ → ℝ
  last : u l = W
  c : ContinuousOn u (Icc 0 l)
  pos : ∀ x ∈ Icc 0 l, 0 < u x
  rate : ∀ x ∈ Ioo 0 l, HasDerivAt u (a x*speed (u x)+b x) x

def start (a b : ℝ → ℝ) (l W : ℝ) := sInf {t | ∃ v : Front a b l W, v.u 0 = t}

namespace Front
variable (v w : Front a b l W)

theorem unique (ha : ContinuousOn a (Icc 0 l)) : EqOn v.u w.u (Icc 0 l) := by
  intro x hx
  let B := fun y => -(2*a y)/(speed (v.u y)+speed (w.u y))
  have hp (y : ℝ) (hy : y ∈ Icc 0 l) : 0 < speed (v.u y)+speed (w.u y) :=
    add_pos (speed_pos (v.pos _ hy)) (speed_pos (w.pos _ hy))
  have hb : ContinuousOn B (Icc 0 l) :=
    (continuousOn_const.mul ha).neg.div ((speed_cont.comp_continuousOn v.c).add
      (speed_cont.comp_continuousOn w.c)) (fun y hy => (hp _ hy).ne')
  have hi : uIcc l x ⊆ Icc 0 l := by rw [uIcc_of_ge hx.2]; exact Icc_subset_Icc_left hx.1
  have h : v.u x-w.u x = Real.exp (-(∫ t in l..x, B t))*(v.u l-w.u l) := by
    refine Flight.linear_damping (Y := v.u-w.u) countable_empty (hb.mono hi) ((v.c.sub w.c).mono hi) ?_
    rw [min_eq_right hx.2,max_eq_left hx.2]
    intro y hy
    have h₁ : y ∈ Ioo 0 l := ⟨hx.1.trans_lt hy.1.1,hy.1.2⟩
    have h₂ := Ioo_subset_Icc_self h₁
    have hn := hp y h₂
    refine ((v.rate _ h₁).sub (w.rate _ h₁)).congr_deriv ?_
    simp only [Pi.sub_apply,B]
    field_simp
    linear_combination a y*speed_sq (v.pos _ h₂).le - a y*speed_sq (w.pos _ h₂).le
  rw [v.last,w.last,sub_self,mul_zero] at h
  exact sub_eq_zero.mp h

theorem start (hl : 0 ≤ l) (ha : ContinuousOn a (Icc 0 l)) : Shooting.start a b l W = v.u 0 := by
  have he : {t | ∃ z : Front a b l W, z.u 0 = t} = {v.u 0} := by
    ext x
    constructor
    · rintro ⟨u,rfl⟩
      exact u.unique v ha (left_mem_Icc.mpr hl)
    rintro rfl
    exact ⟨v,rfl⟩
  rw [Shooting.start,he,csInf_singleton]

variable {g : ℝ → ℝ → ℝ} {s : ℝ}

structure Data (v : Front a (g s) l W) where
  f : Flight.Family
  ref : ∀ x ∈ Icc 0 l, f (W,x) = v.u x
  law : ∀ x ∈ Icc 0 l, Response.Law f a (g s) (W,x)
  first : (fun w => f (w,0)) =ᶠ[𝓝 W] Shooting.start a (g s) l
  last : (fun w => f (w,l)) =ᶠ[𝓝 W] id
  positive : ∀ x ∈ Icc 0 l, 0 < Response.D f (W,x)
  integral : deriv (fun t => Shooting.start a (g t) l W) s =
    Response.D f (W,0) * ∫ x in 0..l, φ g s x / Response.D f (W,x)

namespace Data
variable {v : Front a (g s) l W} (d : Data v)

def label (x : ℝ) := Response.D d.f (W,x)

theorem pos (x : ℝ) (hx : x ∈ Icc 0 l) : 0 < d.label x := d.positive _ hx

theorem variation : deriv (fun t => Shooting.start a (g t) l W) s =
    d.label 0 * ∫ x in 0..l, φ g s x / d.label x := d.integral

theorem label_last (hl : 0 ≤ l) : d.label l = 1 :=
  (Response.derivative_D (d.law _ (right_mem_Icc.mpr hl)).smooth).unique
    ((hasDerivAt_id W).congr_of_eventuallyEq d.last)

theorem label_first (hl : 0 ≤ l) : HasDerivAt (Shooting.start a (g s) l) (d.label 0) W :=
  (Response.derivative_D (d.law _ (left_mem_Icc.mpr hl)).smooth).congr_of_eventuallyEq d.first.symm

end Data
end Front
end FourCycles.Shooting
end
