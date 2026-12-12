module

public import FourCycles.ParabolicResponses

@[expose] public section

/-!
# Duration equations for a normalized parabolic flight

A moving pair of equal-height cuts apportions the time
increment in inverse proportion to their absolute speeds.
-/

namespace FourCycles.Quarter

open Set Filter
open scoped Topology ContDiff

noncomputable section

namespace Parabolic

def F (u : Data) := force u.2 (height u)

variable {u : Data} (hu : u ∈ region)
include hu

theorem center_rate : HasDerivAt (fun t => center (t,u.2)) (-n u/V u) u.1 := by
  have hh := Models.direction ((positive_center hu).of_le le_top)
  have hs : (fun t => x (out (t,u.2))) =ᶠ[𝓝 u.1] (fun t => x (back (t,u.2))) :=
    ((continuousAt_id.prodMk continuousAt_const).eventually (smooth hu).2).mono fun _ h => (cuts h).hits
  have ha := (launched hu).xd.comp_of_eq u.1 hh rfl
  have hb := (returned hu).xd.comp_of_eq u.1 (hh.add (hasDerivAt_id' _)) rfl
  have he := ha.unique (hb.congr_of_eventuallyEq hs)
  rw [start_vel,end_vel] at he
  convert! hh using 1
  rw [div_eq_iff (total hu).ne',V]
  linarith only [he]

theorem other_rate : HasDerivAt (fun t => other (t,u.2)) (p u/V u) u.1 := by
  convert! (center_rate hu).add (hasDerivAt_id' _) using 1
  have h := (total hu).ne'
  field_simp
  unfold V
  ring

theorem height_rate : HasDerivAt (fun t => height (t,u.2)) (-p u*n u/V u) u.1 := by
  have he := (launched hu).xd.comp_of_eq u.1 (center_rate hu) rfl
  rw [start_vel] at he
  convert! he using 1
  ring

theorem p_rate : HasDerivAt (fun t => p (t,u.2)) ((F u+p u)*n u/V u) u.1 := by
  have he := (launched hu).vd.comp_of_eq u.1 (center_rate hu) rfl
  have hh : acc (out u) = -p u-F u := rfl
  rw [hh] at he
  convert! he using 1
  ring

theorem n_rate : HasDerivAt (fun t => n (t,u.2)) ((F u-n u)*p u/V u) u.1 := by
  have he := ((returned hu).vd.comp_of_eq u.1 (other_rate hu) rfl).neg
  have hh : acc (back u) = n u-F u := by rw [acc,end_vel,end_height hu,neg_neg]; rfl
  rw [hh] at he
  convert! he using 1
  ring

theorem V_rate : HasDerivAt (fun t => V (t,u.2)) (F u) u.1 := by
  convert! (p_rate hu).add (n_rate hu) using 1
  have hn := (total hu).ne'
  field_simp
  unfold V
  ring

theorem flux_eq : -p u*n u / V u = -V u*(1-z u^2)/4 := by
  have hn := (total hu).ne'
  unfold z
  field_simp
  unfold V
  ring

theorem F_rate : HasDerivAt (fun t => F (t,u.2)) (-V u*(1-z u^2)/4 * input u) u.1 := by
  have hd := (force_rate u.2 (height u)).comp_of_eq u.1 (height_rate hu) rfl
  rw [flux_eq hu] at hd
  convert! hd using 1
  exact mul_comm _ _

theorem z_rate : HasDerivAt (fun t => z (t,u.2))
    ((1-z u^2)/2 - 2*z u*F u/V u) u.1 := by
  have hn := (total hu).ne'
  convert! ((p_rate hu).sub (n_rate hu)).div (V_rate hu) hn using 1
  simp only [Pi.sub_apply,Prod.mk.eta,z]
  field_simp
  unfold V
  ring

theorem z_curve : HasDerivAt (fun t => z (t,u.2))
    ((1-z u^2)*(1/2 - 2*z u*σ u)) u.1 := by
  have h₁ := (positive_p hu).ne'
  have h₂ := (positive_n hu).ne'
  have h₃ := (total hu).ne'
  convert! z_rate hu using 1
  unfold z σ F
  field_simp
  unfold V
  ring

theorem companion : HasDerivAt (fun t => σ (t,u.2))
    (-(1+3*z u^2)*σ u^2 + z u*σ u - input u/4) u.1 := by
  have h₁ := (positive_p hu).ne'
  have h₂ := (positive_n hu).ne'
  have h₃ := (total hu).ne'
  have hd := ((F_rate hu).mul (V_rate hu)).div (((p_rate hu).mul (n_rate hu)).const_mul 4)
    (show 4*(p u*n u) ≠ 0 by positivity)
  convert! hd using 1
  simp only [Pi.mul_apply,Prod.mk.eta,z,σ,F]
  field_simp
  unfold V
  ring

theorem W_rate : HasDerivAt (fun t => W (t,u.2)) (W u*z u/2) u.1 := by
  convert! (((center_rate hu).add (other_rate hu)).div_const 2).exp using 1
  simp only [Pi.add_apply,Prod.mk.eta,z,W]
  ring

theorem Q_rate : HasDerivAt (fun t => Q (t,u.2)) (Q u/(2*z u)) u.1 := by
  have h₁ := (sub_pos.mpr (loss hu)).ne'
  have h₂ := (total hu).ne'
  convert! (((p_rate hu).pow 2).sub ((n_rate hu).pow 2)).mul (W_rate hu) using 1
  simp only [Pi.pow_apply,Pi.sub_apply,Prod.mk.eta,z,Q]
  field_simp
  unfold V
  ring

theorem halves : 1 + z u = 2*p u/V u ∧ 1 - z u = 2*n u/V u := by
  have hn := (total hu).ne'
  unfold z
  constructor <;> field_simp <;> unfold V <;> ring

omit hu in
theorem weights (u : Data) : Real.exp (u.1/2) = W u*Real.exp (-center u) ∧
    Real.exp (-u.1/2) = W u*Real.exp (-other u) := by
  unfold W other
  constructor <;> rw [←Real.exp_add] <;> congr 1 <;> ring

theorem B_eq : Response.B u.1 (z u) = Q u *
    (Real.exp (-center u)/p u^2 * (n u/V u) + Real.exp (-other u)/n u^2 * (p u/V u)) := by
  have h₁ := (positive_p hu).ne'
  have h₂ := (positive_n hu).ne'
  have h₃ := (total hu).ne'
  rw [Response.B,(weights u).1,(weights u).2,(halves hu).1,(halves hu).2,z,Q]
  field_simp
  unfold V
  ring

theorem C_eq : Response.C u.1 (z u) = 3*Q u^2 *
    (Real.exp (-center u)^2/p u^4 * (n u/V u) + Real.exp (-other u)^2/n u^4 * (p u/V u)) := by
  have h₁ := (positive_p hu).ne'
  have h₂ := (positive_n hu).ne'
  have h₃ := (total hu).ne'
  have he (x : ℝ) : Real.exp x = Real.exp (x/2)^2 := by
    rw [pow_two,←Real.exp_add,add_halves]
  rw [Response.C,he u.1,he (-u.1),(weights u).1,(weights u).2,(halves hu).1,(halves hu).2,z,Q]
  field_simp
  unfold V
  ring

theorem T_rate : HasDerivAt (fun t => T (t,u.2))
    (T u/(2*z u) - Response.B u.1 (z u)) u.1 := by
  have hr : v (back u) ≠ 0 := by rw [end_vel]; exact neg_ne_zero.mpr (positive_n hu).ne'
  have ha := ((launched hu).Ld rfl (positive_p hu).ne').comp_of_eq u.1 (center_rate hu) rfl
  have hb := ((returned hu).Ld rfl hr).comp_of_eq u.1 (other_rate hu) rfl
  rw [start_vel] at ha
  rw [end_vel,neg_sq] at hb
  change HasDerivAt (fun t => L (out (t,u.2))) (Real.exp (-center u)/p u^2 * (-n u/V u)) u.1 at ha
  change HasDerivAt (fun t => L (back (t,u.2))) (Real.exp (-other u)/n u^2 * (p u/V u)) u.1 at hb
  rw [B_eq hu]
  convert! (Q_rate hu).mul (ha.sub hb) using 1
  simp only [T,Pi.sub_apply,Prod.mk.eta]
  ring

theorem G_rate : HasDerivAt (fun t => G (t,u.2))
    (G u/z u + Response.C u.1 (z u)) u.1 := by
  have hr : v (back u) ≠ 0 := by rw [end_vel]; exact neg_ne_zero.mpr (positive_n hu).ne'
  have ha := ((launched hu).Dd rfl (positive_p hu).ne').comp_of_eq u.1 (center_rate hu) rfl
  have hb := ((returned hu).Dd rfl hr).comp_of_eq u.1 (other_rate hu) rfl
  rw [start_vel] at ha
  rw [end_vel,show (-n u)^4 = n u^4 by ring] at hb
  change HasDerivAt (fun t => D (out (t,u.2))) (-3*Real.exp (-center u)^2/p u^4 * (-n u/V u)) u.1 at ha
  change HasDerivAt (fun t => D (back (t,u.2))) (-3*Real.exp (-other u)^2/n u^4 * (p u/V u)) u.1 at hb
  rw [C_eq hu]
  convert! ((Q_rate hu).pow 2).mul (ha.sub hb) using 1
  simp only [G,Pi.sub_apply,Pi.pow_apply,Prod.mk.eta]
  ring

end Parabolic

end
end FourCycles.Quarter
