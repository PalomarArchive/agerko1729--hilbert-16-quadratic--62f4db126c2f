module

public import FourCycles.BelowReadout

@[expose] public section

/-!
# Variation integrals in the common height coordinate (§6.3)

The two primitives are continuous up to their endpoints. The
chain rule is used only at positive heights before the turns.
-/
namespace FourCycles.DoubleParams.Below
open Set Shooting
noncomputable section
variable {p : DoubleParams} {t : Transition p} {x l E h A B W Z : ℝ} {F G : ℝ → ℝ}

structure Primitive (F : ℝ → ℝ) (h A : ℝ) where
  value : ℝ → ℝ
  cont : ContinuousOn value (Icc 0 h)
  first : value 0=0
  last : value h=A
  d : ∀ x ∈ Ioo 0 h, HasDerivAt value (F x) x

namespace Primitive

def sub (q : Primitive F h A) (u : Primitive G h B) (r : ℝ) :
    Primitive (fun x => F x-r*G x) h (A-r*B) where
  value x := q.value x-r*u.value x
  cont := q.cont.sub (continuousOn_const.mul u.cont)
  first := by simp [q.first,u.first]
  last := by rw [q.last,u.last]
  d x hx := (q.d x hx).sub ((u.d x hx).const_mul r)

theorem less (q : Primitive F h A) (u : Primitive G l B) (hh : 0 < h) (hl : h < l)
    (hg : ∀ x ∈ Ioo 0 h, F x < G x) (hp : ∀ x ∈ Ioo 0 l, 0 < G x) : A<B := by
  have hf : StrictMonoOn (u.value-q.value) (Icc 0 h) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) ((u.cont.mono (Icc_subset_Icc_right hl.le)).sub q.cont)
    rw [interior_Icc]
    intro x hx
    change 0 < deriv (u.value-q.value) x
    rw [((u.d x ⟨hx.1,hx.2.trans hl⟩).sub (q.d x hx)).deriv]
    exact sub_pos.mpr (hg x hx)
  have hi := hf ⟨le_rfl,hh.le⟩ ⟨hh.le,le_rfl⟩ hh
  simp only [Pi.sub_apply,u.first,q.first,sub_self,sub_pos,q.last] at hi
  have hm : StrictMonoOn u.value (Icc 0 l) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) u.cont
    rw [interior_Icc]
    exact fun x hx => (u.d _ hx).deriv.symm ▸ hp _ hx
  rw [←u.last]
  exact hi.trans (hm ⟨hh.le,hl.le⟩ ⟨(hh.trans hl).le,le_rfl⟩ hl)

end Primitive

def Axis.primitive {a s : ℝ → ℝ} (q : Axis a s h) (r : ℝ)
    (hf : ContinuousOn F (Icc 0 h)) (hg : ∀ x ∈ Ioo 0 h, r*F x=G x*a x) :
    Primitive (G ∘ q.inv.x) (s h) (r * ∫ x in 0..h, F x) := by
  let f := F ∘ fun y => (projIcc 0 h q.pos.le y : ℝ)
  have hc : Continuous f := hf.comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) (fun y => (projIcc 0 h q.pos.le y).property)
  have he : EqOn f F (Icc 0 h) := by
    intro x hx
    dsimp only [f,Function.comp_apply]
    rw [projIcc_of_mem q.pos.le hx]
  let g := fun x => r*∫ u in 0..x, f u
  have hd (x : ℝ) : HasDerivAt g (r*f x) x := (hc.integral_hasStrictDerivAt 0 x).hasDerivAt.const_mul r
  refine ⟨g ∘ q.inv.x,(continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)).comp_continuousOn q.inv.cont,
    by simp [q.first,g],?_,?_⟩
  · rw [Function.comp_apply,q.last]
    unfold g
    apply congrArg (r*·)
    apply intervalIntegral.integral_congr
    rwa [uIcc_of_le q.pos.le]
  intro x hx
  have hh := q.inv.interior hx
  apply ((hd _).comp x (q.derivative hx)).congr_deriv
  rw [he (Ioo_subset_Icc_self hh),hg _ hh,mul_assoc,mul_inv_cancel₀ (q.up _ hh).ne',mul_one]
  rfl

namespace Readout
variable (q : Readout t l E h)

def pe (x : ℝ) := f p t.Y-f p (1-x)
def pi (x : ℝ) := f p t.Y-f p (1+x)

theorem ec : ContinuousOn (φ t.ef l) (Icc 0 q.d.v.h) := by
  rw [funext (t.phi_e l)]
  intro x hx
  have hi := hx.2.trans (q.d.height.le.trans q.hh)
  have hg : 1-x ∈ Ioo 0 p.K := ⟨sub_pos.mpr (hi.trans_lt q.w.narrow),(sub_le_self _ hx.1).trans_lt q.w.s.hp.1⟩
  have hc := (f_cont hg).comp (x := x) (f := fun y : ℝ => 1-y) (continuousAt_const.sub continuousAt_id)
  exact ((continuousAt_const.sub hc).mul (q.w.cf ⟨hx.1,hi⟩).1.continuousAt).continuousWithinAt

theorem ic (l : ℝ) : ContinuousOn (φ t.jf l) (Icc 0 (t.Y-1)) := by
  rw [funext (t.phi_i l)]
  intro x hx
  have hg : 1+x ∈ Ioo 0 p.K := ⟨add_pos_of_pos_of_nonneg zero_lt_one hx.1,by linarith only [hx.2,t.Yk]⟩
  have hc := (f_cont hg).comp (x := x) (f := fun y : ℝ => 1+y) (continuousAt_const.add continuousAt_id)
  exact ((continuousAt_const.sub hc).mul (right_smooth p hx.1).1.continuousAt).continuousWithinAt

def ret (x : ℝ) := q.d.v.R 0/q.d.v.R x*pe (t := t) x
def both (x : ℝ) := q.d.v.R 0*q.d.v.kernel x*pe (t := t) x
def before {a : ℝ → ℝ} {j : Front a (t.jf l) (t.Y-1) W} (v : Front.Data (g := t.jf) j) (x : ℝ) :=
  v.label 0/v.label x*pi (t := t) x

def return_primitive :
    Primitive (q.ret ∘ q.e.inv.x) (eHeight p q.d.v.h)
      (q.d.v.R 0 * ∫ x in 0..q.d.v.h, φ t.ef l x / q.d.v.R x) :=
  q.e.primitive (q.d.v.R 0) (q.ec.div q.d.v.continuous_R (fun _ hx => (q.d.v.labels hx).2.ne'))
    (fun x _ => by simp only [t.phi_e,ret,pe]; ring)

def kernel_primitive :
    Primitive (q.both ∘ q.e.inv.x) (eHeight p q.d.v.h)
      (q.d.v.R 0 * ∫ x in 0..q.d.v.h, (1/q.d.v.R x-1/q.d.v.U x)*φ t.ef l x) :=
  q.e.primitive (q.d.v.R 0) (q.d.v.kernel_c.mul q.ec)
    (fun x _ => by simp only [t.phi_e,both,pe,Response.Traversal.kernel]; ring)

def inside {a : ℝ → ℝ} {j : Front a (t.jf l) (t.Y-1) W} (v : Front.Data (g := t.jf) j) :
    Primitive (before v ∘ q.i.inv.x) (iHeight p (t.Y-1))
      (deriv (fun s => start a (t.jf s) (t.Y-1) W) l) := by
  rw [v.variation]
  have ht : ContinuousOn v.label (Icc 0 (t.Y-1)) := fun _ hx => (v.law _ hx).label.continuousAt.continuousWithinAt
  exact q.i.primitive (v.label 0) ((ic l).div ht (fun _ hx => (v.pos _ hx).ne'))
    (fun x _ => by simp only [t.phi_i,before,pi]; ring)

end Readout
end
end FourCycles.DoubleParams.Below
