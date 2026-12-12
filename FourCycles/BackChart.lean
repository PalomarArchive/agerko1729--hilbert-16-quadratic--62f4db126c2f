module

public import FourCycles.PhysicalCurve

@[expose] public section

/-!
# Reading a decreasing crossing as a positive launch

Reversing chart time and horizontal coordinate simultaneously keeps
the restoring force fixed and negates the damping. The kinetic rows
correspond under negation of the velocity normalization.
-/

open Set Filter
open scoped Topology ContDiff

namespace FourCycles
noncomputable section

namespace Perko.Chart

def back (c : Chart) : Chart := ⟨c.q,-c.B,c.C,-c.d,c.e,c.j,-c.g⟩

def reversal : Mat := ⟨-1,0,0,1⟩
theorem reversal_nz : reversal.det ≠ 0 := by norm_num [reversal,Mat.det]

variable (c : Chart)

def backChange : Conjugacy c.field c.back.field where
  map := reversal.affine reversal_nz 0
  scale := -1
  nz := by norm_num
  df z := (reversal.affine_deriv reversal_nz 0 z).differentiableAt
  db := reversal.affine_symm_diff reversal_nz 0
  velocity z := by
    rw [(reversal.affine_deriv reversal_nz 0 z).fderiv, neg_one_smul]
    change c.back.field.eval (reversal.apply z + 0) = -reversal.apply (c.field.eval z)
    apply Prod.ext <;> dsimp [back,field,reversal,Mat.apply,Field.eval,Poly.eval] <;> ring

def backRep : c.backChange.AffineRep := ⟨reversal,0,reversal_nz,fun _ => rfl⟩

theorem back_scale : c.backChange.scale = -1 := rfl

theorem back_det : c.backRep.A.det = -1 := by norm_num [backRep,reversal,Mat.det]

theorem back_apply (z : Plane) : c.backChange.map z = (-z.1,z.2) := by
  change reversal.apply z + 0 = _
  simp [reversal,Mat.apply]

theorem back_damping (y : ℝ) : c.back.damping y = -c.damping y := by
  unfold damping back
  dsimp
  ring

theorem back_force (y : ℝ) : c.back.R y = c.R y := by
  dsimp [R,back,field,Poly.eval]
  ring

end Perko.Chart

namespace Response.Side

variable {c : Perko.Chart} (s : Side c.back)

/-- Corresponding mechanical units in the original chart. -/
def unfolded : Side c := ⟨s.m,-s.k,neg_ne_zero.mpr s.nz,s.e,s.unit⟩

theorem unfolded_weight (x : ℝ) : s.unfolded.weight x = -s.weight x := by
  dsimp [weight,unfolded,Perko.Chart.back]
  ring

theorem unfolded_y (x : ℝ) : s.unfolded.y x = s.y x := rfl

theorem unfolded_a : s.unfolded.a = s.a := by
  funext x
  rw [a,a,unfolded_weight,unfolded_y,c.back_damping]
  dsimp only [unfolded]
  ring

theorem unfolded_b : s.unfolded.b = s.b := by
  funext x
  rw [b,b,unfolded_weight,unfolded_y,c.back_force,neg_sq]
  rfl

variable {s} {M τ : ℝ → ℝ} {E h : ℝ}

def SignedTrial.unfolded (w : s.SignedTrial M τ E h) : s.unfolded.SignedTrial M τ E h :=
  ⟨w.v,w.height,w.drag.trans s.unfolded_a.symm,w.force.trans s.unfolded_b.symm,w.stop,w.simple,
    by rw [s.unfolded_b]; exact w.restoring⟩

def Data.unfolded (w : s.Data M τ E h) : s.unfolded.Data M τ E h :=
  ⟨w.v,w.height,w.drag.trans s.unfolded_a.symm,w.force.trans s.unfolded_b.symm,w.stop,w.peak,w.simple⟩

end Response.Side

end
end FourCycles
