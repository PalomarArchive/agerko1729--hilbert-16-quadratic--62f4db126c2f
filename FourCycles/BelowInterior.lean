module

public import FourCycles.BelowBoost
public import FourCycles.BelowCount
public import FourCycles.SwingClocks
public import FourCycles.FrontStrengthen

@[expose] public section

/-!
# The interior force and the two energies of a deformed passage (§6.3)

The section at the first maximum of the regular correction is
transverse to all three launches and the trajectories between
them. On its far side the original dynamics are retained.
-/

open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace FourCycles.DoubleParams.Below
open Shooting
variable {p : DoubleParams} {s x E H : ℝ}

namespace Transition
variable (t : Transition p)

def iE (s : ℝ) := extend (-(right p).a) (right p).b (t.jf s) (t.Y-1) id
def iH (s : ℝ) := extend (right p).a (right p).b (t.jf s) (t.Y-1) (output (right p).a (right p).b)
def ib (s : ℝ) := paste (t.Y-1) (t.jf s) (right p).b

structure Interior (z : Selection p) (s E : ℝ) : Prop where
  initialE : t.iE 0 E = E
  initialH : t.iH 0 E = output (right p).a (right p).b E
  smoothE : ContDiffAt ℝ ω (Function.uncurry t.iE) (s,E)
  smoothH : ContDiffAt ℝ ω (Function.uncurry t.iH) (s,E)
  force : ∀ x ∈ Icc 0 z.w.B, t.ib s x < 0
  frontE : ∃ j : Front (-(right p).a) (t.jf s) (t.Y-1) (arrive (-(right p).a) (right p).b (t.Y-1) E),
    j.u 0 = t.iE s E ∧ Nonempty (Front.Data (g := t.jf) j)
  frontH : ∃ j : Front (right p).a (t.jf s) (t.Y-1)
      (arrive (right p).a (right p).b (t.Y-1) (output (right p).a (right p).b E)),
    j.u 0 = t.iH s E ∧ Nonempty (Front.Data (g := t.jf) j)
  splice : ∃ h ≤ z.w.B, ∃ w : Splice (right p).a (right p).b (t.jf s) (t.iE s) (t.iH s)
    E (t.Y-1) (min (p.K-1) h) h, w.Initial

theorem jf_zero : t.jf 0 = (right p).b := by ext; simp [jf]

theorem jf_cut (s : ℝ) : t.jf s (t.Y-1) = (right p).b (t.Y-1) := by
  rw [jf,show 1+(t.Y-1)=t.Y by ring,sub_self,mul_zero,zero_mul,sub_zero]

theorem seam (z : Selection p) (hj : J p < 0) (hc : 3/2 < δ p) (hE : z.l ≤ E)
    (u : Swing (right p).a (right p).b E H) : t.Y-1 < u.h := by
  obtain ⟨m,r,d,h⟩ := z.low
  obtain ⟨v,hv⟩ := (swings d).2
  have hh := t.inside z.w.s hj hc d.graph d.mark
  exact ((sub_lt_sub_right hh 1).trans_eq hv.symm).trans_le (u.size v (h.le.trans hE))

theorem regular_f (hx : x ∈ Ioo 0 p.K) : ContDiffAt ℝ ω (f p) x :=
  (contDiffAt_id.rpow_const_of_ne hx.1.ne').mul (contDiffAt_const.add
    (contDiffAt_const.div (contDiffAt_const.sub contDiffAt_id) (sub_pos.mpr hx.2).ne'))

theorem jf_smooth (s : ℝ) : Smooth (right p).a t.jf s (t.Y-1) := by
  intro x hx
  have hy : 1+x ∈ Ioo 0 p.K := by constructor <;> linarith only [hx.1,hx.2,t.Yk]
  obtain ⟨ha,hb⟩ := right_smooth p hx.1
  have ha' := ha.comp (s,x) (f := Prod.snd) contDiffAt_snd
  have hb' := hb.comp (s,x) (f := Prod.snd) contDiffAt_snd
  have hd : ContDiffAt ℝ ω (fun q : Plane => 1+q.2) (s,x) := by fun_prop
  have hf := (regular_f hy).comp (s,x) hd
  exact ⟨ha,hb'.sub ((contDiffAt_fst.mul (contDiffAt_const.sub hf)).mul ha')⟩

theorem jf_le (hr : Range p) (hs : 0 ≤ s) (hx : x ∈ Icc 0 (t.Y-1)) : t.jf s x ≤ (right p).b x := by
  have ha : 0 ≤ (right p).a x := by
    rcases hx.1.eq_or_lt with rfl|hp
    · rw [right,BelowData.wing_a hr.hp le_rfl];simp [Fd,DoubleParams.A]
    exact (before hr.hp ⟨hp,hx.2.trans_lt (sub_lt_sub_right t.Yk 1)⟩).le
  have hf : f p (1+x) ≤ f p t.Y := by
    have h : 1+x ∈ Icc 1 t.Y := ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
    exact (t.increasing hr).monotoneOn h (right_mem_Icc.mpr t.Yp.le) h.2
  exact sub_le_self _ (mul_nonneg (mul_nonneg hs (sub_nonneg.mpr hf)) ha)

theorem ib_neg (w : Basin p) (hs : 0 ≤ s) (hx : x ∈ Icc 0 w.B) : t.ib s x < 0 := by
  have hb := w.tail.sign _ hx
  unfold ib
  rcases le_total (t.Y-1) x with hg|hg
  · rw [paste.right hg];exact hb
  rw [paste.left hg (t.jf_cut s)]
  exact (t.jf_le w.s hs ⟨hx.1,hg⟩).trans_lt hb

end Transition
end FourCycles.DoubleParams.Below
end
