module

public import FourCycles.FlowAlong
public import FourCycles.AffineVariation
public import FourCycles.NormalSector
public import FourCycles.PositiveRay

@[expose] public section

/-! # Signed dilations at a moving equilibrium

At zero dilation the new field is exactly the linearization. This keeps
a nondegenerate time scale all the way to a shrinking orbit.
-/

namespace FourCycles.Confinement
open Set Filter
open Retention (jac)
open scoped Topology ContDiff
noncomputable section

def dilatePoly (f : Poly) (a : Plane) (r : ℝ) : Poly :=
  ⟨r*f.xx,r*f.xy,r*f.yy,f.dx a,f.dy a,0⟩

def zoom (F : Field) (a : Plane) (r : ℝ) : Field :=
  ⟨dilatePoly F.X a r,dilatePoly F.Y a r⟩

theorem zoom_eval (F : Field) (a z : Plane) (r : ℝ) :
    F.eval (a+r • z) = F.eval a + r • (zoom F a r).eval z := by
  ext <;> simp [Field.eval,Poly.eval,zoom,dilatePoly,Poly.dx,Poly.dy] <;> ring

theorem zoom_zero (F : Field) (a z : Plane) :
    (zoom F a 0).eval z = jac F a z := by
  ext <;> simp [Field.eval,Poly.eval,zoom,dilatePoly,jac]

theorem zoom_ode {F : Field} {a : Plane} (ha : F.eval a = 0) {r : ℝ}
    {t : ℝ} {z : ℝ → Plane} (hz : HasDerivAt z ((zoom F a r).eval (z t)) t) :
    HasDerivAt (fun s => a + r • z s) (F.eval (a+r • z t)) t := by
  rw [zoom_eval,ha,zero_add]
  exact (hz.const_smul r).const_add a

def zoomCoeff (w : Flow.Data × ℝ) :=
  Flow.coefficients (zoom (Flow.field w.1.1) w.1.2 w.2)

theorem zoom_smooth : ContDiff ℝ ω zoomCoeff := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;>
    simp [zoomCoeff,Flow.coefficients,zoom,dilatePoly,Flow.field,Poly.dx,Poly.dy] <;> fun_prop

theorem slice_cont (p : Params) :
    Continuous (fun v => Flow.coefficients (slice p v).field) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [slice,sliceParams,Params.field,Flow.coefficients] <;>
    first | fun_prop | constructor <;> fun_prop

theorem zoom_data_smooth :
    ContDiff ℝ ω (fun w : (Flow.Data × ℝ) × Plane =>
      (Flow.field (zoomCoeff w.1)).eval w.2) := by
  have h : ContDiff ℝ ω (fun w : Flow.Data => (Flow.field w.1).eval w.2) := by
    unfold Field.eval Poly.eval Flow.field
    fun_prop
  exact h.comp ((zoom_smooth.comp contDiff_fst).prodMk contDiff_snd)

theorem normalized_vector (z : Plane) (hz : z ≠ 0) :
    ∃ u ∈ Metric.sphere (0 : Plane) 1, z = ‖z‖ • u := by
  have hn := norm_pos_iff.mpr hz
  refine ⟨‖z‖⁻¹ • z,?_,?_⟩
  · simp [norm_smul,hn.ne']
  · rw [smul_smul,mul_inv_cancel₀ hn.ne',one_smul]

theorem norm_sq_le (z : Plane) : ‖z‖^2 ≤ Rotation.square z := by
  change (max |z.1| |z.2|)^2 ≤ z.1^2 + z.2^2
  rcases le_total |z.1| |z.2| with h|h
  · rw [max_eq_right h,sq_abs]
    linarith [sq_nonneg z.1]
  · rw [max_eq_left h,sq_abs]
    linarith [sq_nonneg z.2]


end
end FourCycles.Confinement
