module

public import FourCycles.BelowPair

@[expose] public section

/-! # Expressing physical data in the common height coordinate (§6.3) -/
namespace FourCycles.DoubleParams.Below
open Set Shooting Filter
open scoped Topology
noncomputable section
variable {p : DoubleParams} {x h σ : ℝ} {a b F u g : ℝ → ℝ}

structure Axis (a s : ℝ → ℝ) (h : ℝ) where
  pos : 0<h
  zero : s 0=0
  high : 0<s h
  inv : Pullback s 0 h 0 (s h)
  ds : ∀ x ∈ Ioo 0 h, HasDerivAt s (a x) x
  up : ∀ x ∈ Ioo 0 h, 0<a x

def eHeight (p : DoubleParams) (x : ℝ) := height p (1-x)
def iHeight (p : DoubleParams) (x : ℝ) := height p (1+x)

namespace Axis
variable {s : ℝ → ℝ}

theorem exists_axis (hh : 0<h) (he : s 0=0) (hc : ContinuousOn s (Icc 0 h))
    (hd : ∀ x ∈ Ioo 0 h, HasDerivAt s (a x) x) (hp : ∀ x ∈ Ioo 0 h, 0<a x) : Nonempty (Axis a s h) := by
  have hm : StrictMonoOn s (Icc 0 h) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc
    rw [interior_Icc]
    exact fun x hx => (hd x hx).deriv.symm ▸ hp x hx
  have hi := hm ⟨le_rfl,hh.le⟩ ⟨hh.le,le_rfl⟩ hh
  rw [he] at hi
  exact ⟨⟨hh,he,hi,(Pullback.of_mono hh.le hc hm he rfl).some,hd,hp⟩⟩

def exterior (hp : p.regular) (h₁ : 0<h) (h₂ : h<1) : Axis (left p).a (eHeight p) h :=
  Classical.choice (by
    have hd (x : ℝ) (hx : x ∈ Icc 0 h) : HasDerivAt (eHeight p) ((left p).a x) x := by
      rw [left_a hp (hx.2.trans_lt h₂)]
      apply (((p.F_deriv hp (sub_pos.mpr (hx.2.trans_lt h₂))).comp x
        ((hasDerivAt_id' x).const_sub 1)).const_sub (p.F 1)).congr_deriv
      ring
    exact exists_axis h₁ (by simp [eHeight,height])
      (fun _ hx => (hd _ hx).continuousAt.continuousWithinAt) (fun _ hx => hd _ (Ioo_subset_Icc_self hx))
      (fun _ hx => left_pos hp ⟨hx.1,hx.2.trans h₂⟩))

def inner (hp : p.regular) (t : Transition p) : Axis (right p).a (iHeight p) (t.Y-1) :=
  Classical.choice (by
    have hd (x : ℝ) (hx : x ∈ Icc 0 (t.Y-1)) : HasDerivAt (iHeight p) ((right p).a x) x := by
      rw [right,BelowData.wing_a hp hx.1]
      apply (((p.F_deriv hp (add_pos_of_pos_of_nonneg zero_lt_one hx.1)).comp x
        ((hasDerivAt_id' x).const_add 1)).const_sub (p.F 1)).congr_deriv
      ring
    refine exists_axis (sub_pos.mpr t.Yp) (by simp [iHeight,height])
      (fun _ hx => (hd _ hx).continuousAt.continuousWithinAt) (fun _ hx => hd _ (Ioo_subset_Icc_self hx)) ?_
    intro x hx
    rw [right,BelowData.wing_a hp hx.1.le]
    apply neg_pos.mpr (p.Fd_neg (add_pos zero_lt_one hx.1) (p.A_middle ?_))
    constructor <;> linarith only [hx.1,hx.2,t.Yk])

variable (q : Axis a s h)

theorem first : q.inv.x 0=0 := by
  have he := q.inv.left 0 ⟨le_rfl,q.pos.le⟩
  rwa [q.zero] at he

theorem last : q.inv.x (s h)=h := q.inv.left h ⟨q.pos.le,le_rfl⟩

theorem derivative (hx : x ∈ Ioo 0 (s h)) : HasDerivAt q.inv.x (a (q.inv.x x))⁻¹ x :=
  q.inv.deriv hx (q.ds _ (q.inv.interior hx)) (q.up _ (q.inv.interior hx)).ne'

def roll {A : ℝ → ℝ} {f : Flight.Family} {E : ℝ}
    (hu : ContinuousOn u (Icc 0 h)) (hg : ContinuousOn g (Icc 0 h)) (hp : ∀ x ∈ Icc 0 h, 0<g x)
    (hd : ∀ x ∈ Ioo 0 h, Response.Law f A b (E,x) ∧ u x=f (E,x) ∧ g x=Response.D f (E,x))
    (ha : ∀ x, A x=σ*a x) (hb : ∀ x ∈ Ioo 0 h, -b x=F x*a x) :
    Balance σ (F ∘ q.inv.x) (s h) where
  u := u ∘ q.inv.x
  lab := g ∘ q.inv.x
  uc := hu.comp q.inv.cont q.inv.closed
  lc := hg.comp q.inv.cont q.inv.closed
  up x hx := by
    have h := hd _ (q.inv.interior hx)
    rw [Function.comp_apply,h.2.1]
    exact pos_of_mul_pos_right (Real.sqrt_pos.mp h.1.positive) zero_le_two
  lp x hx := hp _ (q.inv.closed hx)
  ud x hx := by
    have hh := q.inv.interior hx
    let y := q.inv.x x
    have H := hd _ hh
    have eq : u =ᶠ[nhds y] fun v => f (E,v) := (isOpen_Ioo.eventually_mem hh).mono fun _ hx => (hd _ hx).2.1
    have ht := (H.1.kinetic.congr_of_eventuallyEq eq).comp x (q.derivative hx)
    apply ht.congr_deriv
    change (A y*speed (f (E,y))+b y)*(a y)⁻¹=σ*speed (u y)-F y
    rw [←(hd y hh).2.1,ha,show b y= -(F y*a y) by linarith only [hb y hh]]
    have hn := (q.up y hh).ne'
    field_simp; ring
  ld x hx := by
    have hh := q.inv.interior hx
    let y := q.inv.x x
    have H := hd _ hh
    have eq : g =ᶠ[nhds y] fun v => Response.D f (E,v) := (isOpen_Ioo.eventually_mem hh).mono fun _ hx => (hd _ hx).2.2
    have ht := (H.1.label.congr_of_eventuallyEq eq).comp x (q.derivative hx)
    apply ht.congr_deriv
    change A y*(Response.D f (E,y)/speed (f (E,y)))*(a y)⁻¹=σ*g y/speed (u y)
    rw [←(hd y hh).2.1,←(hd y hh).2.2,ha]
    have hn := (q.up y hh).ne'
    field_simp

end Axis
end
end FourCycles.DoubleParams.Below
