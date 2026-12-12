module

public import FourCycles.AffineSaddle
public import FourCycles.SlideRescale

@[expose] public section

/-!
# Coordinates near the endpoint saddle

The physical coordinate is the equilibrium plus m−J times
the new coordinate. This choice places the moving section at
ordinate one and makes the vector field polynomial in m−J.
-/
namespace FourCycles.Slide.SaddleEnd
open Set
noncomputable section

def path (c : Perko.Chart) (J A B m : ℝ) :=
  if m=J then (graph (LinearSaddle.side A B)).path
  else rescale (graph (Response.upperSide c m)).path (J-m)

variable (c : Perko.Chart) (J r : ℝ)

def X := -c.g/J
def D := 2*c.q*X c J+c.B*J+c.d
def E := c.B*X c J+2*c.C*J+c.e
def zoom : Field := ⟨⟨r*c.q,r*c.B,r*c.C,D c J,E c J,0⟩,⟨0,r,0,J,X c J,0⟩⟩
def initial (y : ℝ) : Plane := (-X c J*y/(J+r*y),y)
def lift (z : Plane) : Plane := (X c J+r*z.1,J+r*z.2)
def image (z : Plane) : Plane := ((-X c J-z.1)*z.2/J,z.2)

variable {c J r} {A B k y x : ℝ}

theorem damping : c.damping J=D c J+X c J := by
  unfold Perko.Chart.damping D X; ring

theorem restoring (hJ : 0 < J) : J*deriv c.R J=J*E c J-X c J*D c J := by
  have h : HasDerivAt (X c) (-X c J/J) J := by
    apply ((hasDerivAt_const J (-c.g)).div (hasDerivAt_id' J) hJ.ne').congr_deriv
    unfold X
    field_simp; ring
  have hi := hasDerivAt_id' J
  have ha := ((h.pow 2).const_mul c.q).add ((h.const_mul c.B).mul hi)
  have hb := ((ha.add ((hi.pow 2).const_mul c.C)).add (h.const_mul c.d)).add (hi.const_mul c.e)
  have hz := hb.add_const c.j
  change HasDerivAt c.R _ J at hz
  rw [hz.deriv]
  unfold D E
  field_simp; ring

theorem zoom_y (c : Perko.Chart) (J r : ℝ) (z : Plane) :
    ((zoom c J r).eval z).2=z.1*(J+r*z.2)+X c J*z.2 := by
  unfold zoom Field.eval Poly.eval
  dsimp only; ring

theorem initial_rest (h : J+r*y ≠ 0) : ((zoom c J r).eval (initial c J r y)).2=0 := by
  rw [zoom_y]
  change -X c J*y/(J+r*y)*(J+r*y)+X c J*y=0
  rw [div_mul_cancel₀ _ h]; ring

theorem initial_acc (hJ : 0 < J) : acc (zoom c J 0) (initial c J 0 y)=J*deriv c.R J*y := by
  rw [restoring hJ]
  dsimp [acc,zoom,initial,Poly.dx,Poly.dy,Poly.eval]
  simp only [mul_zero,zero_mul,add_zero,zero_add]
  field_simp; ring

theorem physical (hJ : 0 < J) (hz : c.R J=0) (z : Plane) :
    c.field.eval (lift c J r z)=r • (zoom c J r).eval z := by
  have he : X c J*J+c.g=0 := by unfold X; rw [div_mul_cancel₀ _ hJ.ne',neg_add_cancel]
  change c.q*(X c J)^2+c.B*X c J*J+c.C*J^2+c.d*X c J+c.e*J+c.j=0 at hz
  apply Prod.ext <;> dsimp [lift,zoom,Perko.Chart.field,Field.eval,Poly.eval,D,E]
  · linear_combination hz
  linear_combination he

theorem physical_turn (hJ : 0 < J) (h : J+r*y ≠ 0) :
    lift c J r (initial c J r y)=turn c (J+r*y) := by
  refine Prod.ext ?_ rfl
  change X c J+r*(-X c J*y/(J+r*y))= -c.g/(J+r*y)
  unfold X
  field_simp; ring

theorem image_velocity (hJ : 0 < J) (z : Plane) :
    ((zoom c J 0).eval (image c J z)).2= -z.1*z.2 := by
  rw [zoom_y,zero_mul,add_zero]
  unfold image
  dsimp only
  rw [div_mul_cancel₀ _ hJ.ne']; ring

theorem image_ode {z : ℝ → Plane} {t l : ℝ} (hJ : 0 < J)
    (ha : A= -c.damping J) (hb : B=J*deriv c.R J)
    (hk : k^2=1) (hl : l= -k)
    (h : HasDerivAt z ((oriented (LinearSaddle.chart A B).field l).eval (z t)) t) :
    HasDerivAt (image c J ∘ z) ((oriented (zoom c J 0) k).eval (image c J (z t))) t := by
  subst l
  rw [orient_eval (by rwa [neg_sq]),LinearSaddle.eval] at h
  have hf : HasDerivAt (fun u => (z u).1) (-k*(-(z t).1^2+A*(z t).1+B)) t := h.fst
  have hg : HasDerivAt (fun u => (z u).2) (-k*((z t).1*(z t).2)) t := h.snd
  have hi := (((hf.const_sub (-X c J)).mul hg).div_const J).prodMk hg
  apply hi.congr_deriv
  rw [orient_eval hk,ha,hb,damping,restoring hJ]
  apply Prod.ext <;> dsimp [image,zoom,Field.eval,Poly.eval] <;> field_simp <;> ring

theorem lift_ode {z : ℝ → Plane} {t : ℝ} (hJ : 0 < J) (hz : c.R J=0) (hk : k^2=1)
    (h : HasDerivAt z ((oriented (zoom c J r) k).eval (z t)) t) :
    HasDerivAt (lift c J r ∘ z) ((oriented c.field k).eval (lift c J r (z t))) t := by
  rw [orient_eval hk] at h
  have hp : (oriented c.field k).eval (lift c J r (z t))=r • (k • (zoom c J r).eval (z t)) := by
    rw [orient_eval hk,physical hJ hz,smul_comm]
  rw [hp]
  exact (h.const_smul r).const_add (X c J,J)

end
end FourCycles.Slide.SaddleEnd
