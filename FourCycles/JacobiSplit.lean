module

public import FourCycles.JacobiPhysical

@[expose] public section

/-!
# Splitting the Green identity at the ordinary turn

An alternative proof of (15.4) which uses forward time on the
outgoing leg and backward time on the returning leg. Each Wronskian
has a finite limit at its own section. The terms at the turn are
combined before integration.
-/

noncomputable section

namespace FourCycles.Jacobi

open Set Filter Response MeasureTheory
open scoped Topology

/-- Normalized Wronskian data in the projective coordinate. -/
structure SplitGreen (J Z : ℝ → ℝ) (K : ℝ) where
  l : ℝ → ℝ
  r : ℝ → ℝ
  left : Tendsto l (𝓝[>] 0) (𝓝 (-K-J 0))
  right : Tendsto r (𝓝[<] 1) (𝓝 (1+K+J 1))
  dl : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt l (-x^2*(1-x)*Z x/2) x
  dr : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt r (-(1-x)^2*x*Z x/2) x
  center : l (1/2) - r (1/2) = -K-1/2-J (1/2)+deriv (deriv J) (1/2)/8

structure Pole (Z : ℝ → ℝ) where
  C : ℝ
  positive : 0 ≤ C
  bound : ∀ x ∈ Ioo (0 : ℝ) 1, |Z x| ≤ C*min x (1-x)^(-(5/2 : ℝ))

theorem Pole.integrable {Z : ℝ → ℝ} (h : Pole Z) (hZ : ContinuousOn Z (Ioo 0 1)) :
    IntervalIntegrable (weighted Z) volume 0 1 := by
  have hc : ContinuousOn (weighted Z) (Ioo 0 1) := by
    have hv : Continuous (fun x : ℝ => min x (1-x)^2) := by fun_prop
    exact hv.continuousOn.mul hZ
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)]
  have hm := (intervalIntegrable_iff_integrableOn_Ioo_of_le
    (show (0 : ℝ) ≤ 1 by norm_num)).mp (integrable_majorant.const_mul h.C)
  refine hm.mono' (hc.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  apply majorant_bound h.positive (le_refl (0:ℝ)) hx
  simpa only [zero_add] using h.bound x hx

namespace SplitGreen

variable {J Z : ℝ → ℝ} {K : ℝ}

def prim (J : ℝ → ℝ) (u x : ℝ) :=
  (x-u)^2*deriv (deriv (gap J)) x-2*((x-u)*deriv (gap J) x)+2*gap J x

theorem deriv_prim (h : CurvatureData J Z) {x u : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (prim J u) ((x-u)^2*((1-2*x)*Z x)) x := by
  have hr := (hasDerivAt_id x).sub_const u
  convert! ((((hr.pow 2).mul (h.slope x hx)).sub ((hr.mul (h.diff₁ x hx).hasDerivAt).const_mul 2)).add
    ((h.diff₀ x hx).hasDerivAt.const_mul 2)) using 1
  simp only [Pi.pow_apply,id_eq]
  ring

theorem prim_mid (h : CurvatureData J Z) (u : ℝ) : prim J u (1/2) = 0 := by
  rw [prim,h.tangent,h.second]
  simp [gap,quadratic]

theorem limit_prim (a : Pole Z) (h : CurvatureData J Z) {u : ℝ} {l : Filter ℝ}
    (hl : l ≤ 𝓝 u) (hu : u ∈ Icc (0:ℝ) 1)
    (hn : ∀ᶠ x in l, x ∈ Ioo (0:ℝ) 1 ∧ |x-u| = min x (1-x)) :
    Tendsto (prim J u) l (𝓝 (2*gap J u)) := by
  obtain ⟨h₂,h₁⟩ := gap_poles h a.positive a.bound
  have hh₁ := pole_decay (F := deriv (gap J)) (K := 4*a.C/3) hl hn 1 (by
    convert! h₁ using 3
    norm_num)
  have hh₂ := pole_decay (F := deriv (deriv (gap J))) (K := 2*a.C/3) hl hn 2 (by
    convert! h₂ using 3
    norm_num)
  have hc : Continuous (quadratic J) := by unfold quadratic; fun_prop
  have hv : Tendsto (gap J) l (𝓝 (gap J u)) := by
    refine ((h.cont.sub hc.continuousOn) u hu).mono_left ?_
    exact le_inf hl (le_principal_iff.mpr (hn.mono fun _ hx => Ioo_subset_Icc_self hx.1))
  simpa only [pow_one,mul_zero,sub_zero,zero_add] using!
    (hh₂.sub (hh₁.const_mul 2)).add (hv.const_mul 2)

/-- The normalized single-flight identity, with the true weighted
integral and without differentiation at either endpoint. -/
theorem identity (p : SplitGreen J Z K) (a : Pole Z) (h : CurvatureData J Z)
    (hint : IntervalIntegrable (weighted Z) volume 0 1) :
    4*(1/2+K) = -2*(J 0+J 1)-deriv (deriv J) (1/2)-∫ x in (0:ℝ)..1, weighted Z x := by
  have h₀ : (0:ℝ) < 1/2 := by norm_num
  have h₁ : (1/2:ℝ) < 1 := by norm_num
  have hm : (1/2:ℝ) ∈ Ioo 0 1 := ⟨h₀,h₁⟩
  have il : IntervalIntegrable (weighted Z) volume 0 (1/2) := hint.mono_set (by
    rw [uIcc_of_le h₀.le,uIcc_of_le (h₀.trans h₁).le]
    exact Icc_subset_Icc_right h₁.le)
  have ir : IntervalIntegrable (weighted Z) volume (1/2) 1 := hint.mono_set (by
    rw [uIcc_of_le h₁.le,uIcc_of_le (h₀.trans h₁).le]
    exact Icc_subset_Icc_left h₀.le)
  have hl : Tendsto (prim J 0) (𝓝[>] 0) (𝓝 (2*gap J 0)) := by
    apply limit_prim a h nhdsWithin_le_nhds (by norm_num)
    filter_upwards [Ioo_mem_nhdsGT h₀] with x hx
    exact ⟨⟨hx.1,hx.2.trans h₁⟩,by rw [sub_zero,abs_of_pos hx.1,min_eq_left (by linarith [hx.2])]⟩
  have hr : Tendsto (prim J 1) (𝓝[<] 1) (𝓝 (2*gap J 1)) := by
    apply limit_prim a h nhdsWithin_le_nhds (by norm_num)
    filter_upwards [Ioo_mem_nhdsLT h₁] with x hx
    exact ⟨⟨h₀.trans hx.1,hx.2⟩,by rw [abs_of_neg (sub_neg.mpr hx.2),neg_sub,min_eq_right (by linarith [hx.1])]⟩
  have lv : (∫ x in (0:ℝ)..(1/2), weighted Z x) =
      (-4*p.l (1/2)-prim J 0 (1/2))-(-4*(-K-J 0)-2*gap J 0) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto h₀ ?_ il
      ((p.left.const_mul (-4)).sub hl)
      (((((p.dl _ hm).const_mul (-4)).sub (deriv_prim h (u := 0) hm)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds)
    intro x hx
    have hi : x ∈ Ioo (0:ℝ) 1 := ⟨hx.1,hx.2.trans h₁⟩
    convert! ((p.dl _ hi).const_mul (-4)).sub (deriv_prim h (u := 0) hi) using 1
    rw [weighted,min_eq_left (by linarith [hx.2])]
    ring
  have rv : (∫ x in (1/2:ℝ)..1, weighted Z x) =
      (-4*(1+K+J 1)+2*gap J 1)-(-4*p.r (1/2)+prim J 1 (1/2)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto h₁ ?_ ir
      (((((p.dr _ hm).const_mul (-4)).add (deriv_prim h (u := 1) hm)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds)
      ((p.right.const_mul (-4)).add hr)
    intro x hx
    have hi : x ∈ Ioo (0:ℝ) 1 := ⟨h₀.trans hx.1,hx.2⟩
    convert! ((p.dr _ hi).const_mul (-4)).add (deriv_prim h (u := 1) hi) using 1
    rw [weighted,min_eq_right (by linarith [hx.1])]
    ring
  rw [←intervalIntegral.integral_add_adjacent_intervals il ir,lv,rv,prim_mid h 0,prim_mid h 1]
  unfold gap quadratic
  linear_combination -4*p.center

def bounds {C : Columns} {b : ℝ → ℝ} {tE tEE : ℝ} (p : SplitGreen J Z (tEE/tE^2)) (a : Pole Z)
    (h : C.Rate J Z b) (hc : ContinuousOn J (Icc 0 1)) (hz : ContinuousOn Z (Ioo 0 1)) :
    GreenBounds J Z tE tEE := by
  have hm := hz.continuousAt (Ioo_mem_nhds (show (0:ℝ)<1/2 by norm_num) (show (1/2:ℝ)<1 by norm_num))
  have hd := curvatureData_of_slope hc hm h.diff₀ h.diff₁ h.curvature
  have hi := a.integrable hz
  exact ⟨⟨hc,h.diff₀,h.diff₁,h.curvature,hm,hi,p.identity a hd hi⟩,a.C,a.positive,a.bound⟩

end SplitGreen

namespace Columns

/-- Forward second variation and differentiated determinant. The
backward variation is the forward one plus the sum of the two
column derivatives. -/
structure Hessian (C : Columns) (b : ℝ → ℝ) (K : ℝ) where
  X : ℝ → ℝ
  Xd : ℝ → ℝ
  first : ∀ s ∈ Ioo 0 C.t, HasDerivAt X (Xd s) s
  second : ∀ s ∈ Ioo 0 C.t, HasDerivAt Xd (-Xd s-C.a s*X s-b s*C.V s^2) s
  determinant : ∀ s ∈ Ioo 0 C.t, (C.U s-C.V s)*Xd s - (deriv C.U s-deriv C.V s)*X s =
    -K*C.ρ*Real.exp (-s) - (deriv C.V s^2 + C.V s*deriv C.V s + C.a s*C.V s^2)

namespace Hessian

variable {C : Columns} {b : ℝ → ℝ} {K : ℝ} (p : C.Hessian b K)

def B (s : ℝ) := p.X s+deriv C.U s+deriv C.V s

def Bd (s : ℝ) := p.Xd s-deriv C.U s-deriv C.V s-C.a s*C.Y s

def left (s : ℝ) := Real.exp s/C.ρ * (C.U s*p.Xd s-deriv C.U s*p.X s)
def right (s : ℝ) := Real.exp s/C.ρ * (C.V s*p.Bd s-deriv C.V s*p.B s)

theorem backward {s : ℝ} (hs : s ∈ Ioo 0 C.t) : HasDerivAt p.B (p.Bd s) s := by
  convert! ((p.first s hs).add (C.uEq s hs)).add (C.vEq s hs) using 1
  unfold Bd Y
  ring

theorem backwards {s : ℝ} (hs : s ∈ Ioo 0 C.t) (h : HasDerivAt C.a (b s*(C.U s-C.V s)) s) :
    HasDerivAt p.Bd (-p.Bd s-C.a s*p.B s-b s*C.U s^2) s := by
  have hY : HasDerivAt C.Y (deriv C.U s+deriv C.V s) s :=
    (C.uDiff s hs).hasDerivAt.add (C.vDiff s hs).hasDerivAt
  convert! (((p.second s hs).sub (C.uEq s hs)).sub (C.vEq s hs)).sub (h.mul hY) using 1
  unfold Bd B Y
  ring

theorem backwards_determinant {s : ℝ} (hs : s ∈ Ioo 0 C.t) :
    (C.U s-C.V s)*p.Bd s - (deriv C.U s-deriv C.V s)*p.B s =
    -(1+K)*C.ρ*Real.exp (-s) - (deriv C.U s^2 + C.U s*deriv C.U s + C.a s*C.U s^2) := by
  have hw := C.wronskian hs
  unfold wr at hw
  have he := mul_inv_cancel₀ (Real.exp_ne_zero s)
  have hd := p.determinant _ hs
  unfold B Bd Y
  rw [Real.exp_neg] at hd ⊢
  linear_combination hd - (Real.exp s)⁻¹*hw + (C.U s*deriv C.V s-deriv C.U s*C.V s)*he

theorem dleft {s : ℝ} (hs : s ∈ Ioo 0 C.t) :
    HasDerivAt p.left (-Real.exp s/C.ρ*b s*C.U s*C.V s^2) s := by
  convert! ((Real.hasDerivAt_exp s).div_const C.ρ).mul
    (((C.uDiff s hs).hasDerivAt.mul (p.second s hs)).sub ((C.uEq s hs).mul (p.first s hs))) using 1
  simp only [Pi.sub_apply,Pi.mul_apply]
  ring

theorem dright {s : ℝ} (hs : s ∈ Ioo 0 C.t) (h : HasDerivAt C.a (b s*(C.U s-C.V s)) s) :
    HasDerivAt p.right (-Real.exp s/C.ρ*b s*C.V s*C.U s^2) s := by
  convert! ((Real.hasDerivAt_exp s).div_const C.ρ).mul
    (((C.vDiff s hs).hasDerivAt.mul (p.backwards hs h)).sub ((C.vEq s hs).mul (p.backward hs))) using 1
  simp only [Pi.sub_apply,Pi.mul_apply]
  ring

private theorem kernel {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    let s := C.time x
    (-Real.exp s/C.ρ*b s*C.U s*C.V s^2)*(C.J x)⁻¹ = -x^2*(1-x)*C.Z b x/2 ∧
    (-Real.exp s/C.ρ*b s*C.V s*C.U s^2)*(C.J x)⁻¹ = -(1-x)^2*x*C.Z b x/2 := by
  obtain ⟨s,hs,rfl⟩ : x ∈ C.r '' Ioo 0 C.t := by rwa [C.r_image_open]
  have hc := Ioo_subset_Icc_self hs
  have hy := (C.y_pos hc).ne'
  have hn : C.ρ ≠ 0 := C.positive.ne'
  simp only [Z,C.time_r hc,C.J_r hc,rate,Real.exp_neg]
  unfold r
  constructor <;> field_simp <;> unfold Y <;> ring

theorem left_deriv {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (p.left ∘ C.time) (-x^2*(1-x)*C.Z b x/2) x :=
  ((p.dleft (C.time_open hx)).comp x (C.time_deriv hx)).congr_deriv (kernel hx).1

theorem right_deriv {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1)
    (h : ∀ s ∈ Ioo 0 C.t, HasDerivAt C.a (b s*(C.U s-C.V s)) s) :
    HasDerivAt (p.right ∘ C.time) (-(1-x)^2*x*C.Z b x/2) x :=
  ((p.dright (C.time_open hx) (h _ (C.time_open hx))).comp x (C.time_deriv hx)).congr_deriv (kernel hx).2

theorem difference {s : ℝ} (hs : s ∈ Ioo 0 C.t) :
    p.left s-p.right s = -K + Real.exp s/C.ρ *
      (C.V s*deriv C.U s + C.a s*C.V s*C.U s + deriv C.V s*deriv C.U s) := by
  have hn : C.ρ ≠ 0 := C.positive.ne'
  have hh := p.determinant _ hs
  rw [Real.exp_neg] at hh
  unfold left right B Bd Y
  field_simp at hh ⊢
  linear_combination hh

theorem center : (p.left ∘ C.time) (1/2)-(p.right ∘ C.time) (1/2) =
    -K-1/2-C.J (1/2)+deriv (deriv C.J) (1/2)/8 := by
  have hc := Ioo_subset_Icc_self C.turn
  have hv : 0 < C.V C.τ := (C.columns_pos C.turn).2
  have hn : C.ρ ≠ 0 := C.positive.ne'
  have hd := C.wronskian C.turn
  unfold wr at hd
  rw [C.atTurn] at hd
  have hy := (C.y_pos hc).ne'
  rw [(C.J_second (show (1/2:ℝ) ∈ Ioo 0 1 by norm_num)).deriv,← C.r_turn,
    Function.comp_apply,Function.comp_apply,C.time_r hc,p.difference C.turn,C.J_r hc,C.r_turn]
  simp only [cRate,eRate,rate,Real.exp_neg,Y,C.atTurn]
  field_simp
  rw [← hd]
  ring

theorem time_left (C : Columns) : Tendsto C.time (𝓝[>] 0) (𝓝[>] 0) := by
  have he := C.time_r (left_mem_Icc.mpr C.t_pos.le)
  rw [C.r_start] at he
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have hm := (C.time_cont 0 (by norm_num)).tendsto
    rw [he] at hm
    refine hm.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_))
    exact Eventually.mono (Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)) (fun _ h => Ioo_subset_Icc_self h)
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with x hx
    exact (C.time_open hx).1

theorem time_right (C : Columns) : Tendsto C.time (𝓝[<] 1) (𝓝[<] C.t) := by
  have he := C.time_r (right_mem_Icc.mpr C.t_pos.le)
  rw [C.r_end] at he
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have hm := (C.time_cont 1 (by norm_num)).tendsto
    rw [he] at hm
    refine hm.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_))
    exact Eventually.mono (Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)) (fun _ h => Ioo_subset_Icc_self h)
  · filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with x hx
    exact (C.time_open hx).2

def split (h : ∀ s ∈ Ioo 0 C.t, HasDerivAt C.a (b s*(C.U s-C.V s)) s)
    (hl : Tendsto p.left (𝓝[>] 0) (𝓝 (-K-C.J 0)))
    (hr : Tendsto p.right (𝓝[<] C.t) (𝓝 (1+K+C.J 1))) : SplitGreen C.J (C.Z b) K where
  l := p.left ∘ C.time
  r := p.right ∘ C.time
  left := hl.comp (time_left C)
  right := hr.comp (time_right C)
  dl := fun _ hx => p.left_deriv hx
  dr := fun _ hx => p.right_deriv hx h
  center := p.center

end Hessian

end Columns

end FourCycles.Jacobi
