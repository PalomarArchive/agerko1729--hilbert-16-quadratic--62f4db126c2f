module

public import FourCycles.Degenerate

@[expose] public section

/-!
# Factor exchange at infinity (the auxiliary Perko bound)

The input is the vanishing of the homogeneous part at every real direction
where it is radial. If the residual matrix has distinct real eigenvalues,
its image lies in the kernel of the linear factor. Exchanging the factors
gives a nilpotent residual matrix. An explicit continuous perturbation
gives negative discriminant, without using Jordan form.
-/

namespace FourCycles.Perko
noncomputable section

open Set Filter
open scoped Topology

def VanishesAtInfinity (F : Field) : Prop := ∀ z, F.T z = 0 → F.quad.eval z = 0

structure Mat where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def Mat.apply (M : Mat) (z : Plane) : Plane := (M.a*z.1 + M.b*z.2, M.c*z.1 + M.d*z.2)
def Mat.trace (M : Mat) : ℝ := M.a + M.d
def Mat.det (M : Mat) : ℝ := M.a*M.d - M.b*M.c
def Mat.disc (M : Mat) : ℝ := M.trace^2 - 4*M.det

def form (e z : Plane) : ℝ := e.1*z.1 + e.2*z.2

def Factors (F : Field) (e : Plane) (M : Mat) : Prop :=
  ∀ z, F.quad.eval z = form e z • M.apply z

theorem initial_factor {F : Field} (hf : VanishesAtInfinity F) :
    ∃ e M, e ≠ 0 ∧ Factors F e M := by
  obtain ⟨B, hB⟩ := radial_frame F
  have he := hf _ hB
  have hx : F.X.quad.eval B.v = 0 := congrArg Prod.fst he
  have hy : F.Y.quad.eval B.v = 0 := congrArg Prod.snd he
  by_cases h : B.v.2 = 0
  · have hv : B.v.1 ≠ 0 := fun hv => B.nonzero (Prod.ext hv h)
    simp [Poly.eval, Poly.quad, h, hv] at hx hy
    refine ⟨(0,1), ⟨F.X.xy, F.X.yy, F.Y.xy, F.Y.yy⟩, by simp, ?_⟩
    intro z
    apply Prod.ext <;>
      simp [Field.eval, Field.quad, Poly.eval, Poly.quad, form, Mat.apply, hx, hy] <;> ring
  let r := B.v.1 / B.v.2
  have h₀ (p : Poly) (hp : p.quad.eval B.v = 0) : p.yy = -r * (p.xy + r*p.xx) := by
    dsimp [Poly.eval, Poly.quad] at hp
    dsimp [r]
    field_simp
    linarith
  refine ⟨(1,-r), ⟨F.X.xx, F.X.xy + r*F.X.xx, F.Y.xx, F.Y.xy + r*F.Y.xx⟩, by simp, ?_⟩
  intro z
  apply Prod.ext <;>
    simp [Field.eval, Field.quad, Poly.eval, Poly.quad, form, Mat.apply, h₀ _ hx, h₀ _ hy] <;> ring

private theorem eigen_annihilate {F : Field} {e : Plane} {M : Mat}
    (hf : VanishesAtInfinity F) (hm : Factors F e M) {r : ℝ} (hr : r ≠ 0)
    {v : Plane} (hv : M.apply v = r • v) : form e v = 0 := by
  have ht : F.T v = 0 := by
    change wedge v (F.quad.eval v) = 0
    rw [hm, hv]
    dsimp [wedge]
    ring
  have hz := hf v ht
  rw [hm, hv, smul_smul, smul_eq_zero] at hz
  rcases hz with h | rfl
  · exact (mul_eq_zero.mp h).resolve_right hr
  · simp [form]

/-- A nonzero real eigenvalue forces its eigenspace into the kernel of
the linear factor. Apply this to the image of `M - μI`. -/
private theorem eigen_project {F : Field} {e : Plane} {M : Mat}
    (hf : VanishesAtInfinity F) (hm : Factors F e M) {r s : ℝ}
    (htr : r + s = M.trace) (hd : r * s = M.det) (hr : r ≠ 0) (z : Plane) :
    form e (M.apply z) = s * form e z := by
  have he : M.apply (M.apply z - s • z) = r • (M.apply z - s • z) := by
    dsimp [Mat.trace] at htr
    dsimp [Mat.det] at hd
    apply Prod.ext <;> dsimp [Mat.apply]
    · linear_combination z.1 * hd - (M.a*z.1 + M.b*z.2) * htr
    · linear_combination z.2 * hd - (M.c*z.1 + M.d*z.2) * htr
  have hv := eigen_annihilate hf hm hr he
  dsimp [form] at hv ⊢
  linarith

theorem image_in_kernel {F : Field} {e : Plane} {M : Mat}
    (hf : VanishesAtInfinity F) (hm : Factors F e M) (hd : 0 < M.disc) (z : Plane) :
    form e (M.apply z) = 0 := by
  let r := (M.trace + Real.sqrt M.disc) / 2
  let s := (M.trace - Real.sqrt M.disc) / 2
  have htr : r + s = M.trace := by unfold r s; ring
  have hdet : r * s = M.det := by
    have h := Real.sq_sqrt hd.le
    change Real.sqrt M.disc ^ 2 = M.trace ^ 2 - 4*M.det at h
    unfold r s
    nlinarith only [h]
  have hne : r ≠ s := by
    have h := Real.sqrt_pos.mpr hd
    unfold r s
    linarith
  have ha (hr : r ≠ 0) := eigen_project hf hm htr hdet hr z
  have hb (hs : s ≠ 0) := eigen_project hf hm ((add_comm s r).trans htr)
    ((mul_comm s r).trans hdet) hs z
  by_cases hr : r = 0
  · have hs : s ≠ 0 := fun h => hne (hr.trans h.symm)
    rw [hb hs, hr, zero_mul]
  by_cases hs : s = 0
  · rw [ha hr, hs, zero_mul]
  have h : (r - s) * form e z = 0 := by linarith only [ha hr, hb hs]
  rw [ha hr, (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne), mul_zero]

/-- Exchange the linear factor and the rank-one matrix. -/
theorem exchange {F : Field} {e : Plane} {M : Mat}
    (hf : VanishesAtInfinity F) (hm : Factors F e M) (he : e ≠ 0) (hd : 0 < M.disc) :
    ∃ b N, Factors F b N ∧ N.disc = 0 ∧ ∀ z, N.apply (N.apply z) = 0 := by
  let v : Plane := (-e.2, e.1)
  have hker : ∃ b, ∀ z, M.apply z = form b z • v := by
    by_cases hx : e.1 = 0
    · have hy : e.2 ≠ 0 := fun h => he (Prod.ext hx h)
      refine ⟨(-M.a / e.2, -M.b / e.2), fun z => ?_⟩
      have hk := image_in_kernel hf hm hd z
      simp only [form, hx, zero_mul, zero_add, mul_eq_zero, hy, false_or] at hk
      apply Prod.ext
      · dsimp [form, Mat.apply, v]
        field_simp
        ring
      · simpa [v, hx] using hk
    · refine ⟨(M.c / e.1, M.d / e.1), fun z => ?_⟩
      have hk := image_in_kernel hf hm hd z
      dsimp [form, Mat.apply] at hk
      apply Prod.ext <;> dsimp [form, Mat.apply, v] <;> field_simp
      linarith only [hk]
  obtain ⟨b, hb⟩ := hker
  let N : Mat := ⟨-e.2*e.1, -e.2*e.2, e.1^2, e.1*e.2⟩
  have hn (z : Plane) : N.apply z = form e z • v := by
    apply Prod.ext <;> dsimp [Mat.apply, form, N, v] <;> ring
  refine ⟨b, N, ?_, ?_, ?_⟩
  · intro z
    rw [hm, hb, hn, smul_smul, smul_smul, mul_comm]
  · dsimp [N, Mat.disc, Mat.det, Mat.trace]
    ring
  · intro z
    apply Prod.ext <;> dsimp [N, Mat.apply] <;> ring

theorem factors_nonpositive {F : Field} (hf : VanishesAtInfinity F) (hn : F.cycles.Nonempty) :
    ∃ e M, e ≠ 0 ∧ Factors F e M ∧ M.disc ≤ 0 := by
  obtain ⟨e, M, he, hm⟩ := initial_factor hf
  rcases le_or_gt M.disc 0 with hd | hd
  · exact ⟨e, M, he, hm, hd⟩
  obtain ⟨b, N, hb, hd, _⟩ := exchange hf hm he hd
  refine ⟨b, N, ?_, hb, hd.le⟩
  intro h
  have hz : ∀ z, F.quad.eval z = 0 := fun z => by rw [hb, h]; simp [form]
  rw [affine_no_cycles hz] at hn
  exact not_nonempty_empty hn

/-- Perturb the off-diagonal entries continuously. For a nonscalar
matrix with repeated eigenvalues one of the entries is nonzero. -/
theorem approximate (M : Mat) (hd : M.disc ≤ 0) :
    ∃ P : ℝ → Mat, P 0 = M ∧ (∀ t, 0 < t → (P t).disc < 0) ∧
      Continuous (fun t => (P t).a) ∧ Continuous (fun t => (P t).b) ∧
      Continuous (fun t => (P t).c) ∧ Continuous (fun t => (P t).d) := by
  by_cases hb : M.b = 0
  · by_cases hc : M.c = 0
    · refine ⟨fun t => {M with b := -t, c := t}, by cases M; simp_all, ?_, by fun_prop,
        by fun_prop, by fun_prop, by fun_prop⟩
      intro t ht
      dsimp [Mat.disc, Mat.trace, Mat.det] at hd ⊢
      rw [hb, hc] at hd
      nlinarith only [hd, sq_pos_of_pos ht]
    · refine ⟨fun t => {M with b := M.b - t*M.c}, by simp, ?_, by fun_prop,
        by fun_prop, by fun_prop, by fun_prop⟩
      intro t ht
      dsimp [Mat.disc, Mat.trace, Mat.det] at hd ⊢
      nlinarith only [hd, mul_pos ht (sq_pos_of_ne_zero hc)]
  · refine ⟨fun t => {M with c := M.c - t*M.b}, by simp, ?_, by fun_prop,
      by fun_prop, by fun_prop, by fun_prop⟩
    intro t ht
    dsimp [Mat.disc, Mat.trace, Mat.det] at hd ⊢
    nlinarith only [hd, mul_pos ht (sq_pos_of_ne_zero hb)]

end
end FourCycles.Perko
