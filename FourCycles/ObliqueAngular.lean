module

public import FourCycles.NodeFlights
public import FourCycles.JacobiStage

@[expose] public section

/-!
# Common angular coordinates in the two ordinary projections

Section 14 divides the lower chart by the larger damping
root. The frame keeps track of this scale, so the kinetic
rows in Section 12 can stay in the smaller-root chart.
-/

noncomputable section
namespace FourCycles.Oblique

open Set

namespace Upper
variable {cut : ℝ} (u : Upper cut) (hb : 0 < u.b)

def angle := (1+u.a)*u.p.q/u.B

theorem angular_slope : u.angle*(1-u.angle) = slope u.p u.a := by
  unfold angle slope
  change _ = _ / u.B^2
  field_simp [u.B_pos.ne']
  unfold B Oblique.B
  ring

theorem angular_J : Jacobi.gamma u.P-u.angle*(1-u.angle) = (u.params hb).L := by
  change _ = (1-(u.params hb).q)*(u.params hb).C+(u.params hb).γ
  rw [u.angular_slope,u.gamma_eq hb,u.q_eq hb,u.C_eq hb]
  unfold slope Jacobi.gamma B
  ring

def angular : Jacobi.Angular where
  σ := -1
  H := u.a+1
  P := u.P
  j := u.b+1
  m := u.b
  v := u.angle
  B := u.b*(u.params hb).U
  S := (u.params hb).L/(u.a+1)
  V := u.b*(u.params hb).V
  sign := Or.inr rfl
  hPos := by linarith [u.a_gt]
  pPos := u.P_pos
  jPos := by linarith
  mPos := hb
  h := by unfold P; ring
  mEq := by ring
  energy := by rw [u.angular_J hb]

def frame : Jacobi.Frame (u.angular hb) (u.params hb) where
  regular := u.regular hb
  q := by rw [u.q_eq hb]; unfold Jacobi.Angular.Q angular; dsimp; ring
  L := by
    change _ = (u.a+1)*((u.params hb).L/(u.a+1))
    exact (mul_div_cancel₀ _ (by linarith [u.a_gt])).symm
  lower := by norm_num [angular]
  upper := by
    intro _
    refine ⟨?_,rfl,rfl⟩
    change _ = (u.b+1)/u.b
    rw [u.K_eq hb]; field_simp

theorem middle : (u.angular hb).middle = (u.params hb).K := by
  rw [(u.frame hb).upper rfl |>.1]
  norm_num [Jacobi.Angular.middle,Jacobi.Angular.scale,angular]

end Upper

namespace Lower
variable (u : Lower) (hb : 0 < u.b)

def angle := (u.a-1)*u.p.q/u.B

theorem angular_J : Jacobi.gamma u.P-u.angle*(1-u.angle) = (u.params hb).L := by
  change _ = (1-(u.params hb).q)*(u.params hb).C+(u.params hb).γ
  rw [DoubleParams.γ,u.q_eq hb,u.C_eq hb,show 1+2*u.a = u.P by unfold P; ring]
  unfold angle Jacobi.gamma
  field_simp [u.P_pos.ne',u.B_pos.ne']
  unfold B P
  ring

def angular : Jacobi.Angular where
  σ := 1
  H := u.a-1
  P := u.P
  j := u.b
  m := u.b+1
  v := u.angle
  B := u.b*(u.params hb).V
  S := (u.params hb).L/(u.a-1)
  V := u.b*(u.params hb).U
  sign := Or.inl rfl
  hPos := by linarith [u.a_gt]
  pPos := u.P_pos
  jPos := hb
  mPos := by linarith
  h := by unfold P; ring
  mEq := by ring
  energy := by rw [u.angular_J hb]

def frame : Jacobi.Frame (u.angular hb) (u.params hb) where
  regular := u.regular hb
  q := by rw [u.q_eq hb]; unfold Jacobi.Angular.Q angular; dsimp; ring
  L := by
    change _ = (u.a-1)*((u.params hb).L/(u.a-1))
    exact (mul_div_cancel₀ _ (by linarith [u.a_gt])).symm
  upper := by norm_num [angular]
  lower := by
    intro _
    refine ⟨?_,rfl,rfl⟩
    change _ = (u.b+1)/u.b
    rw [u.K_eq hb]; field_simp

theorem middle : (u.angular hb).middle = 1 := by
  have hp := (u.angular hb).jPos
  have hm := (u.angular hb).mPos
  rw [Jacobi.Angular.middle,Jacobi.Angular.scale,ite_eq_left (show (u.angular hb).σ = 1 from rfl)]
  field_simp

end Lower

end FourCycles.Oblique
