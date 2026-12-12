module

public import FourCycles.BelowShape
public import FourCycles.BelowBasin
public import FourCycles.Front

@[expose] public section

/-!
# Physical forces up to the cut (§6.3)

The first stage uses the same smooth modification on the
two wings. On the interior, jf is used through the cut only.
-/
namespace FourCycles.DoubleParams.Below
open Set Shooting
noncomputable section
variable {p : DoubleParams} {x y : ℝ}
namespace Transition
variable (t : Transition p)

def ef (l x : ℝ) := Basin.addForce p (fun v => l*(f p t.Y-f p (1-v))) x
def jf (l x : ℝ) := (right p).b x-l*(f p t.Y-f p (1+x))*(right p).a x

theorem phi_e (l x : ℝ) : φ t.ef l x=(f p t.Y-f p (1-x))*(left p).a x := by
  have h := (((hasDerivAt_id' l).mul_const (f p t.Y-f p (1-x))).mul_const ((left p).a x)).const_sub ((left p).b x)
  change HasDerivAt (fun v => t.ef v x) _ l at h
  rw [φ,h.deriv,one_mul,neg_neg]

theorem phi_i (l x : ℝ) : φ t.jf l x=(f p t.Y-f p (1+x))*(right p).a x := by
  have h := (((hasDerivAt_id' l).mul_const (f p t.Y-f p (1+x))).mul_const ((right p).a x)).const_sub ((right p).b x)
  change HasDerivAt (fun v => t.jf v x) _ l at h
  rw [φ,h.deriv,one_mul,neg_neg]

theorem ef_eq (w : Basin p) (l : ℝ) (hx : x ∈ Ioc 0 w.A) :
    -t.ef l x=(t.outgoing l 0).W (1-x)*(left p).a x := by
  rw [ef,w.force_eq _ hx]
  simp only [outgoing,add_zero]

theorem jf_eq (s : Range p) (l : ℝ) (hx : x ∈ Ioc 0 (t.Y-1)) :
    -t.jf l x=(t.incoming l).W (1+x)*(right p).a x := by
  have h₁ : 1<1+x := by linarith only [hx.1]
  have h₂ : 1+x≤t.Y := by linarith only [hx.2]
  have hh : (right p).y x ∈ Ioo 1 p.K := by rw [right,BelowData.wing_y]; exact ⟨h₁,h₂.trans_lt t.Yk⟩
  have he := divided (right p) s.hp rfl (zero_lt_one.trans hh.1) hh.1.ne' hh.2.ne
  rw [show (right p).y x=1+x from BelowData.wing_y p _] at he
  simp only [jf,incoming,ite_eq_left h₂]
  linarith only [he]

theorem increase (s : Range p) (hj : J p<0) (hc : 3/2<δ p)
    (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioc 1 t.Y) : f p x < f p y :=
  (s.regular_rise hj hc ⟨hx.1,hx.2.le⟩ ⟨zero_lt_one,le_rfl⟩ hx.2).trans
    (t.increasing s ⟨le_rfl,t.Yp.le⟩ ⟨hy.1.le,hy.2⟩ hy.1)

theorem phi_e_pos (w : Basin p) (hj : J p<0) (hc : 3/2<δ p) (l : ℝ) (hx : x ∈ Ioc 0 w.A) :
    0 < φ t.ef l x := by
  have ht := w.ep hx
  rw [t.phi_e]
  exact mul_pos (sub_pos.mpr (t.increase w.s hj hc ⟨w.g.lp.trans_le ht.1,ht.2⟩ ⟨t.Yp,le_rfl⟩)) (w.drag hx)

end Transition
end
end FourCycles.DoubleParams.Below
