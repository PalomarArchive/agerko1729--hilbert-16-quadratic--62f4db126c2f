module

public import FourCycles.MeasuredVariation
public import FourCycles.DoubleWall
public import FourCycles.SecondTransfer

@[expose] public section

/-!
# Physical force input and response curves

Both comparison structures come from the same traversal of the
same physical section. In particular their z and T are identical.
-/

open Set Filter
open scoped Topology ContDiff

namespace FourCycles.Response

noncomputable section
open Return
variable {c : Perko.Chart} {M τ : ℝ → ℝ} {E d : ℝ} {z : ℝ → Plane}

namespace Side

/-- The motion, its turning event and the regular row coefficients. -/
structure Data (s : Side c) (M τ : ℝ → ℝ) (E h : ℝ) where
  v : Traversal M τ E
  height : v.h = h
  drag : v.a = s.a
  force : v.b = s.b
  stop : DX v.Y (E,v.out v.h) = 0
  peak : iteratedDeriv 2 (fun t => v.Y (E,t)) (v.out v.h) < 0
  simple : DX v.V (E,v.out v.h) ≠ 0

variable {s : Side c} {h : ℝ}

def Data.arc (p : Data s M τ E h) : Cubic.Arc M E := p.v.arc p.stop p.peak p.simple
def Data.curve (p : Data s M τ E h) : Order.Varying (τ E) :=
  p.v.varying p.stop p.peak p.simple

theorem Data.shared (p : Data s M τ E h) :
    p.arc.τ = τ ∧ p.arc.z = p.curve.z ∧ p.arc.T = p.curve.T :=
  ⟨rfl,rfl,rfl⟩

def Data.y (p : Data s M τ E h) (t : ℝ) := s.y (p.v.X t)

theorem Data.input {q : DoubleParams} {s : Side q.chart} (d : Data s M τ E h)
    (hq : q.regular) {t : ℝ} (ht : t ∈ Ioo 0 (τ E)) (hy : 0 < d.y t)
    (h₁ : d.y t ≠ 1) (hK : d.y t ≠ q.K) : d.curve.input t = q.slope (d.y t) := by
  let x := d.v.X t
  have hx := Ioo_subset_Ioc_self (d.v.X_interior ht)
  have he := d.v.slope_eq hx
  have hn := (d.v.damping _ hx).ne'
  rw [d.drag,d.force,q.slope_discriminant s hq hy h₁ hK] at he
  rw [d.drag] at hn
  have hh := mul_left_cancel₀ (pow_ne_zero 3 hn) he
  change d.v.slope x = q.slope (s.y x)
  exact sub_right_inj.mp hh.symm

def data (w : s.Excursion z d) (v : s.Bundle M E z d)
    (hc : ContDiffAt ℝ 2 τ E) (hm : deriv M =ᶠ[𝓝 E] fun x => Real.exp (-τ x)) :
    s.Data M τ E w.h := by
  have hh := right_mem_Icc.mpr w.pos.le
  have ht := w.ob hh
  have hy : (v.p (E,w.out w.h)).2 = s.y w.h := by rw [v.ref _ ht,w.oy _ hh]
  have hp : 0 < (v.p (E,w.out w.h)).2 := by rw [hy]; exact w.high _ hh
  have he := s.turn (v.smooth _ ht) hp (v.ode _ ht)
    (by rw [v.ref _ ht,w.rest]) (by rw [hy]; exact w.restoring)
  exact ⟨v.traversal w hc hm,rfl,rfl,rfl,he.1,he.2.1,he.2.2⟩

end Side

namespace ChartPair

variable {F : Field} {a : Conjugacy F c.field} {l : EnergyLine F} {m : ℝ} {L : Loop F}
  (v : Response.ChartPair a l m L) {T : ℝ} (u : EnergyArc l v.E v.H T)
def upperData (ha : v.above) (ht : a.scale*v.U = T) :
    (upperSide c m).Data u.M (EnergyArc.loss u) v.E (v.rows.h-m) := by
  have hdrag (x : ℝ) (hx : x ∈ Ioc 0 v.upper.h) : 0 < (upperSide c m).a x := by
    change x ∈ Ioc 0 (v.rows.h-m) at hx
    have hh : c.damping (m+x) < 0 := ha _ ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hp := add_pos v.pos hx.1
    simp only [Side.a, Side.y, upperSide, Side.weight, one_mul, neg_one_mul]
    exact div_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos (Real.exp_pos _)) hh) hp
  let w := v.upper.forward hdrag zero_lt_one
  let z := fun t => (a.tour L).z (t+v.upper.u 0)
  have h₀ : z 0 = a.map (l.side 1 v.E) := by simp only [z,zero_add,v.upper_times.1,v.begin_visit]
  have hd : a.scale * (v.upper.d 0 - v.upper.u 0) = T := by
    rw [v.upper_times.1,v.upper_times.2]; exact ht
  exact Side.data w (Side.bundle a v.energies v.analytic u v.energies_pos.1 v.energies_pos.2
    ((a.tour L).ode.shift _) h₀ hd)
    ((EnergyArc.smooth_loss u v.energies_pos.1 v.energies_pos.2).of_le le_top)
    (EnergyArc.multiplier u v.energies_pos.1 v.energies_pos.2)

def lowerData (ha : v.below) (ht : a.scale*v.D = T) :
    (lowerSide c m).Data u.M (EnergyArc.loss u) v.E (m-v.rows.l) := by
  have hdrag (x : ℝ) (hx : x ∈ Ioc 0 v.lower.h) : 0 < (lowerSide c m).a x := by
    change x ∈ Ioc 0 (m-v.rows.l) at hx
    have hl : v.rows.l ≤ m-x := by linarith [hx.2]
    have hh := ha _ ⟨hl, sub_lt_self _ hx.1⟩
    simp only [Side.a, Side.y, lowerSide, Side.weight, one_mul, neg_neg, neg_one_mul, ← sub_eq_add_neg]
    exact div_pos (mul_pos (Real.exp_pos _) hh) (v.rows.low.trans_le hl)
  let w := v.lower.forward hdrag zero_lt_one
  let z := fun t => (a.tour L).z (t+v.lower.u 0)
  have h₀ : z 0 = a.map (l.side 1 v.E) := by simp only [z,zero_add,v.lower_times.1,v.begin_visit]
  have hd : a.scale * (v.lower.d 0 - v.lower.u 0) = T := by
    rw [v.lower_times.1,v.lower_times.2,sub_right_comm]; exact ht
  exact Side.data w (Side.bundle (s := lowerSide c m) a v.energies v.analytic u
    v.energies_pos.1 v.energies_pos.2 ((a.tour L).ode.shift _) h₀ hd)
    ((EnergyArc.smooth_loss u v.energies_pos.1 v.energies_pos.2).of_le le_top)
    (EnergyArc.multiplier u v.energies_pos.1 v.energies_pos.2)


end ChartPair

end
end FourCycles.Response
