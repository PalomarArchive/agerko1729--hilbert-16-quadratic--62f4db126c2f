module

public import FourCycles.RawChart
public import FourCycles.DoubleRoots

@[expose] public section

/-! # Orienting the occupied half-plane -/

namespace FourCycles
open Perko
noncomputable section

/-- An upper nest with at least four hyperbolic cycles and a strong mark. -/
def Field.upperFour (F : Field) : Prop :=
  ∃ a, 0 < a.2 ∧ F.trace a ≠ 0 ∧ 4 ≤ (F.hyperbolicNest a).encard

namespace Perko.Chart

def reflect (c : Chart) : Chart := ⟨c.q,-c.B,c.C,c.d,-c.e,c.j,-c.g⟩

def reflection : Mat := ⟨1,0,0,-1⟩
theorem reflection_nz : reflection.det ≠ 0 := by norm_num [reflection,Mat.det]

variable (c : Chart)

/-- The change y ↦ −y preserves physical time. -/
def reflectionChange : Conjugacy c.field c.reflect.field where
  map := reflection.affine reflection_nz 0
  scale := 1
  nz := one_ne_zero
  df z := (reflection.affine_deriv reflection_nz 0 z).differentiableAt
  db := reflection.affine_symm_diff reflection_nz 0
  velocity z := by
    rw [(reflection.affine_deriv reflection_nz 0 z).fderiv, one_smul]
    change c.reflect.field.eval (reflection.apply z + 0) = reflection.apply (c.field.eval z)
    apply Prod.ext <;> dsimp [reflect,field,reflection,Mat.apply,Field.eval,Poly.eval] <;> ring

theorem reflect_upper (hf : c.field.strongFour) :
    c.field.upperFour ∨ c.reflect.field.upperFour := by
  obtain ⟨a,ht,h₄⟩ := hf
  obtain ⟨_,hr,_⟩ := mark_root (strong_mark h₄)
  rcases lt_or_gt_of_ne (right_ne_zero_of_mul hr.ne') with hn | hp
  · let e := c.reflectionChange
    have hxy : e.map a = (a.1,-a.2) := by
      change reflection.apply a + 0 = _
      simp [reflection,Mat.apply]
    have he : c.reflect.field.trace (e.map a) = c.field.trace a := by
      rw [hxy]
      dsimp [field,reflect,Field.trace,Poly.dx,Poly.dy]
      ring
    exact .inr ⟨e.map a,by rw [hxy]; exact neg_pos.mpr hn,by rwa [he],
      h₄.trans (e.hyperbolic_le a (reflection.linear.contDiff.add contDiff_const))⟩
  exact .inl ⟨a,hp,ht,h₄⟩

theorem reflect_useful (h : c.useful) : c.reflect.useful := by
  simpa only [useful,score,gap,reflect,neg_sq] using h

theorem reflect_regular (h : c.regularChart) : c.reflect.regularChart := by
  have hT : c.reflect.field.discT = c.field.discT := by simp [angular,reflect]
  have hH : c.reflect.field.discH = c.field.discH := by
    simp [Field.discH,Field.hXX,Field.hXY,Field.hYY,field,reflect]
  unfold regularChart at h ⊢
  rw [hT,hH]
  simpa only [reflect,neg_ne_zero,mul_neg,neg_mul,neg_neg] using h

variable {c}

theorem Roots.upperFour (w : c.Roots) (hf : c.field.upperFour) :
    w.params.field.upperFour := by
  obtain ⟨a,hy,ht,h₄⟩ := hf
  exact ⟨w.change.map a, by rw [w.ordinate]; exact div_pos hy w.hs,
    by rw [w.trace]; exact div_ne_zero ht (mul_ne_zero w.B_ne w.hs.ne'),
    h₄.trans (w.change.hyperbolic_le a (w.matrix.linear.contDiff.add contDiff_const))⟩

theorem BothRoots.upperFour (w : c.BothRoots) (hf : c.field.upperFour) :
    w.params.field.upperFour := by
  obtain ⟨a,hy,ht,h₄⟩ := hf
  exact ⟨w.change.map a, by rw [w.ordinate]; exact div_pos hy w.hr,
    by rw [w.trace]; exact div_ne_zero ht (mul_ne_zero (neg_ne_zero.mpr w.B_ne) w.hr.ne'),
    h₄.trans (w.change.hyperbolic_le a (w.matrix.linear.contDiff.add contDiff_const))⟩

end Perko.Chart
end
end FourCycles
