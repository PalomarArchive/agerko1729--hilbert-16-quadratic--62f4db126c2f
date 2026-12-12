module

public import FourCycles.ResponseSpatial

@[expose] public section

/-! # The strict barrier inequality in the high speed sector (Lemma 3.10) -/

namespace FourCycles.Response.Order
open Real Set
noncomputable section

def Kt (t v : ℝ) := 2*v^2*(exp (t/2)*left v-exp (-t/2)*right v)
def Kz (t v : ℝ) :=
  8*v*(exp (t/2)*(1-5*v)/(1+v)^4+exp (-t/2)*(1+5*v)/(1-v)^4)

variable {t v : ℝ}

theorem Kd {f g : ℝ → ℝ} {p q : ℝ} (hf : HasDerivAt f p t) (hg : HasDerivAt g q t)
    (hv : g t ∈ Ioo 0 1) :
    HasDerivAt (fun s => K (f s) (g s)) (Kt (f t) (g t)*p + Kz (f t) (g t)*q) t := by
  have hp := hv.1
  have hq := sub_pos.mpr hv.2
  have hl := ((hg.const_mul 3).const_sub 1).div ((hg.const_add 1).pow 3) (by dsimp; positivity)
  have hr := ((hg.const_mul 3).const_add 1).div ((hg.const_sub 1).pow 3) (by dsimp; positivity)
  have hd := ((((hf.div_const 2).exp.mul hl).add ((hf.neg.div_const 2).exp.mul hr)).const_mul 2)
  apply (((hg.pow 2).const_mul 2).mul hd).congr_deriv
  dsimp [Kt,Kz,Bz,left,right]
  field_simp; ring

theorem high.Kz_pos (h : high t v) (hv : v ∈ Ioo (0:ℝ) 1) : 0 < Kz t v := by
  have hp := hv.1
  have hq := sub_pos.mpr hv.2
  have hh : exp (t/2)/(1+v)^4 ≤ exp (-t/2)/(1-v)^4 := by
    have ht := h.compare hv
    rw [pow_succ (1+v) 3,pow_succ (1-v) 3,← div_div,← div_div]
    exact div_le_div₀ (by positivity) ht hq (by linarith)
  unfold Kz
  apply mul_pos (by positivity)
  have h₁ := mul_le_mul_of_nonneg_right hh (show 0 ≤ 1+5*v by positivity)
  have h₂ : 0 < exp (t/2)/(1+v)^4 := by positivity
  simp only [div_eq_mul_inv] at *
  linarith only [h₁,h₂]

theorem high.K_increasing (h : high t v) (hv : v ∈ Ioo (0:ℝ) 1) :
    StrictMonoOn (K t) (Ico v 1) := by
  have hd (y : ℝ) (hy : y ∈ Ico v 1) : HasDerivAt (K t) (Kz t y) y := by
    simpa using Kd (hasDerivAt_const y t) (hasDerivAt_id y) ⟨hv.1.trans_le hy.1,hy.2⟩
  apply strictMonoOn_of_deriv_pos (convex_Ico _ _) (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
  intro y hy'
  have hy := interior_subset hy'
  rw [(hd y hy).deriv]
  exact (h.increases hv.1 hy.2 hy.1).Kz_pos ⟨hv.1.trans_le hy.1,hy.2⟩

theorem high.defect_pos (h : high t v) (hv : v ∈ Ioo (0:ℝ) 1) :
    K t v/(2*v)+B t v < Kt t v+(1-v^2)/2*Kz t v := by
  have hp := hv.1
  have hq := sub_pos.mpr hv.2
  have he : Kt t v+(1-v^2)/2*Kz t v-(K t v/(2*v)+B t v) =
      16*v^2*(exp (-t/2)/(1-v)^3*(1+v)-exp (t/2)/(1+v)^3*(1-v)) := by
    unfold K Kt Kz B Bz left right
    field_simp; ring
  rw [← sub_pos,he]
  apply mul_pos (by positivity)
  apply sub_pos.mpr
  exact (mul_le_mul_of_nonneg_right (h.compare hv) hq.le).trans_lt
    (mul_lt_mul_of_pos_left (by linarith) (by positivity))

end
end FourCycles.Response.Order
