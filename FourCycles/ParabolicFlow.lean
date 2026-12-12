module

public import FourCycles.FlowAlong
public import FourCycles.ParabolicDet

@[expose] public section

/-!
# Motion in a normalized quadratic force

The parameter of the initial condition is the height of a stationary
start. Time is signed. Existence is required only on the finite
segment joining zero to the indicated time.
-/

namespace FourCycles.Quarter

open Set Filter
open scoped Topology ContDiff

noncomputable section

namespace Parabolic

abbrev Phase := ℝ × Data

def force (k : Plane) (x : ℝ) := 1+k.1*x+k.2*x^2/2
def slope (k : Plane) (x : ℝ) := k.1+k.2*x

theorem force_rate (k : Plane) (x : ℝ) : HasDerivAt (force k) (slope k x) x := by
  convert! ((((hasDerivAt_id' x).const_mul k.1).const_add 1).add
    ((((hasDerivAt_id' x).pow 2).const_mul k.2).div_const 2)) using 1
  unfold slope
  ring

def field (k : Plane) (v : ℝ) : Field :=
  ⟨⟨0,0,0,0,v,0⟩,⟨-v*k.2/2,0,0,-v*k.1,-v,-v⟩⟩

def value (k : Plane) (z : Plane) := (z.2,-z.2-force k z.1)

theorem field_value (k : Plane) (v : ℝ) (z : Plane) :
    (field k v).eval z = v • value k z := by
  ext <;> simp [field,Field.eval,Poly.eval,value,force,smul_eq_mul]
  ring

def start (v : ℝ) (b : Data) : Flow.Data := (Flow.coefficients (field b.2 v),(b.1,0))

theorem start_smooth (v : ℝ) : ContDiff ℝ ω (start v) := by
  apply ContDiff.prodMk _ (contDiff_fst.prodMk contDiff_const)
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [Flow.coefficients,field] <;> fun_prop

def Path (a : Phase) (g : ℝ → Plane) : Prop :=
  g 0 = (a.2.1,0) ∧ ∀ s ∈ uIcc 0 a.1, HasDerivAt g (value a.2.2 (g s)) s

def ExistsAt (a : Phase) := ∃ g, Path a g

def trace (a : Phase) := (Classical.epsilon (Path a)) a.1

variable {a : Phase} {b : Data} {s t : ℝ} {g : ℝ → Plane}

theorem Path.take (h : Path a g) (hs : s ∈ uIcc 0 a.1) : Path (s,a.2) g :=
  ⟨h.1,fun _ ht => h.2 _ ((uIcc_subset_uIcc left_mem_uIcc hs) ht)⟩

theorem ExistsAt.take (h : ExistsAt a) (hs : s ∈ uIcc 0 a.1) : ExistsAt (s,a.2) :=
  ⟨h.choose,h.choose_spec.take hs⟩

theorem Path.actual (h : Path a g) : trace a = g a.1 := by
  have hv := Classical.epsilon_spec (show ExistsAt a from ⟨g,h⟩)
  have hd (f : ℝ → Plane) (hf : Path a f) :
      ∀ s ∈ uIcc 0 a.1, HasDerivAt f ((field a.2.2 1).eval (f s)) s := by
    simpa only [field_value,one_smul] using hf.2
  have hw := hd _ hv
  have hx := hd _ h
  have he := hv.1.trans h.1.symm
  rcases le_total 0 a.1 with ha|ha
  · rw [uIcc_of_le ha] at hw hx
    exact Field.segment_unique hw hx he (right_mem_Icc.mpr ha)
  · rw [uIcc_of_ge ha] at hw hx
    exact Field.segment_unique_left hw hx he (left_mem_Icc.mpr ha)

theorem origin (b : Data) : ExistsAt (0,b) := by
  refine ⟨fun s => (b.1,0) + s • value b.2 (b.1,0), by simp,?_⟩
  simp only [uIcc_self,mem_singleton_iff]
  intro s hs
  subst s
  simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (value b.2 (b.1,0))).const_add (b.1,0)

@[simp] theorem trace_zero (b : Data) : trace (0,b) = (b.1,0) :=
  (origin b).choose_spec.actual.trans (origin b).choose_spec.1

private theorem oriented {v : ℝ} (h : ExistsAt a) (hv : v*v=1) (hs : 0 ≤ v*a.1) :
    (∀ᶠ p in 𝓝 a, ExistsAt p) ∧ ContDiffAt ℝ ω trace a ∧
      HasDerivAt (fun t => trace (t,a.2)) (value a.2.2 (trace a)) a.1 := by
  obtain ⟨g,hg⟩ := h
  have mul_mem (x y : ℝ) (hy : y ∈ uIcc 0 x) : v*y ∈ uIcc 0 (v*x) := by
    rw [mem_uIcc] at hy ⊢
    rcases hy with h|h <;> rcases le_total 0 v with hp|hp
    · exact Or.inl ⟨mul_nonneg hp h.1,mul_le_mul_of_nonneg_left h.2 hp⟩
    · exact Or.inr ⟨mul_le_mul_of_nonpos_left h.2 hp,mul_nonpos_of_nonpos_of_nonneg hp h.1⟩
    · exact Or.inr ⟨mul_le_mul_of_nonneg_left h.1 hp,mul_nonpos_of_nonneg_of_nonpos hp h.2⟩
    · exact Or.inl ⟨mul_nonneg_of_nonpos_of_nonpos hp h.2,mul_le_mul_of_nonpos_left h.1 hp⟩
  have key (x : ℝ) : v*(v*x) = x := by rw [←mul_assoc,hv,one_mul]
  have hz (t : ℝ) (ht : t ∈ Icc 0 (v*a.1)) : HasDerivAt (fun s => g (v*s))
      ((Flow.field (start v a.2).1).eval (g (v*t))) t := by
    have he := mul_mem _ _ (Icc_subset_uIcc ht)
    rw [key] at he
    simpa only [start,Flow.field_coefficients,field_value,mul_one,Function.comp_def] using
      (hg.2 _ he).scomp t ((hasDerivAt_id' t).const_mul v)
  obtain ⟨f,U,hU,d,hd,_,hf⟩ := Flow.analytic_along (z := fun t => g (v*t)) (start v a.2).1 hs hz
  have hu : U ∈ 𝓝 (start v a.2) := by simpa only [mul_zero,hg.1] using! hU
  let P := fun p : Phase => (start v p.2,v*p.1)
  let H := f ∘ P
  have hc : ContDiff ℝ ω P :=
    ((start_smooth v).comp contDiff_snd).prodMk (contDiff_const.mul contDiff_fst)
  have ht : v*a.1 ∈ Ioo (-d) (v*a.1+d) := ⟨by linarith,by linarith⟩
  have hh : ∀ᶠ p in 𝓝 a, Path p (fun t => H (t,p.2)) := by
    filter_upwards [hc.continuous.continuousAt.fst.eventually hu,
      hc.continuous.continuousAt.snd.eventually (isOpen_Ioo.mem_nhds ht)] with p hp hq
    obtain ⟨h0,hp⟩ := hf _ hp
    refine ⟨by simpa [H,P,start] using h0,?_⟩
    intro t h
    have he := ordConnected_Ioo.uIcc_subset (show 0 ∈ Ioo (-d) (v*a.1+d) by
      constructor <;> linarith) hq (mul_mem _ _ h)
    have hw := (hp _ he).2.scomp t ((hasDerivAt_id' t).const_mul v)
    simpa only [H,P,start,Function.comp_def,Flow.field_coefficients,field_value,mul_one,
      smul_smul,hv,one_smul] using hw
  have he : trace =ᶠ[𝓝 a] H := hh.mono fun _ h => h.actual
  have hF := ((hf _ (mem_of_mem_nhds hu)).2 _ ht).1.contDiffAt (n := ω)
  refine ⟨hh.mono (fun _ h => ⟨_,h⟩),(hF.comp a hc.contDiffAt).congr_of_eventuallyEq he,?_⟩
  rw [he.eq_of_nhds]
  exact (hh.self_of_nhds.2 _ right_mem_uIcc).congr_of_eventuallyEq
    ((continuousAt_id.prodMk continuousAt_const).eventually he)

theorem ExistsAt.germ (h : ExistsAt a) :
    (∀ᶠ p in 𝓝 a, ExistsAt p) ∧ ContDiffAt ℝ ω trace a ∧
      HasDerivAt (fun t => trace (t,a.2)) (value a.2.2 (trace a)) a.1 := by
  rcases le_total 0 a.1 with hs|hs
  · exact oriented (v := 1) h (by norm_num) (by simpa using hs)
  · exact oriented (v := -1) h (by norm_num) (by simpa using hs)

def x (p : Phase) := (trace p).1
def v (p : Phase) := (trace p).2
def acc (p : Phase) := -v p-force p.2.2 (x p)

@[simp] theorem x_zero (b : Data) : x (0,b) = b.1 := by simp [x]
@[simp] theorem v_zero (b : Data) : v (0,b) = 0 := by simp [v]
@[simp] theorem acc_zero (b : Data) : acc (0,b) = -force b.2 b.1 := by simp [acc]

def δ (d : Data) (f : Phase → ℝ) (p : Phase) := fderiv ℝ f p (0,d)

theorem δ_smooth {f : Phase → ℝ} (h : ContDiffAt ℝ ω f a) (d : Data) :
    ContDiffAt ℝ ω (δ d f) a :=
  (h.fderiv_right (m := ω) le_top).clm_apply contDiffAt_const

theorem δ_rate {f : Phase → ℝ} (h : ContDiffAt ℝ ω f a) (d : Data) :
    HasDerivAt (fun t => f (a.1,move a.2 d t)) (δ d f a) 0 :=
  (h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_const (0:ℝ) a.1).prodMk (move_rate a.2 d)) (by simp)

theorem before (a : Phase) (d : Data) :
    Tendsto (fun t => (a.1,move a.2 d t)) (𝓝 0) (𝓝 a) :=
  tendsto_const_nhds.prodMk_nhds (move_lim _ _)

theorem along {f : Phase → ℝ} (h : ContDiffAt ℝ ω f a) :
    HasDerivAt (fun t => f (t,a.2)) (fderiv ℝ f a (1,0)) a.1 :=
  (h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt a.1
    ((hasDerivAt_id' a.1).prodMk (hasDerivAt_const a.1 a.2))

theorem mixed {f g : Phase → ℝ} (d : Data) (h : ContDiffAt ℝ ω f a)
    (hg : ∀ᶠ u in 𝓝 a, HasDerivAt (fun t => f (t,u.2)) (g u) u.1) :
    HasDerivAt (fun t => δ d f (t,a.2)) (δ d g a) a.1 := by
  have he : g =ᶠ[𝓝 a] fun u => fderiv ℝ f u (1,0) := by
    filter_upwards [hg,h.eventually (by simp)] with u hu hh
    exact hu.unique (along hh)
  have hd := ((h.fderiv_right (m := ω) le_top).differentiableAt (by simp)).hasFDerivAt
  have hf (v w : Phase) : fderiv ℝ (fun u => fderiv ℝ f u v) a w = fderiv ℝ (fderiv ℝ f) a w v := by
    rw [(hd.clm_apply (hasFDerivAt_const (𝕜 := ℝ) v a)).fderiv]
    simp
  have hx : δ d g a = fderiv ℝ (δ d f) a (1,0) := by
    unfold δ
    rw [he.fderiv_eq,hf,hf,(h.isSymmSndFDerivAt le_top).eq]
  rw [hx]
  exact along (δ_smooth h d)

@[simp] theorem initial_x (d b : Data) : δ d x (0,b) = d.1 := by
  have h := δ_rate (show ContDiffAt ℝ ω x (0,b) from (origin b).germ.2.1.fst) d
  simp only [x_zero] at h
  exact h.unique (move_rate b d).fst

@[simp] theorem initial_v (d b : Data) : δ d v (0,b) = 0 := by
  have h := δ_rate (show ContDiffAt ℝ ω v (0,b) from (origin b).germ.2.1.snd) d
  simp only [v_zero] at h
  exact h.unique (hasDerivAt_const _ _)

namespace ExistsAt

variable (h : ExistsAt a)
include h

theorem near : ∀ᶠ p in 𝓝 a, ExistsAt p := h.germ.1
theorem xs : ContDiffAt ℝ ω x a := h.germ.2.1.fst
theorem vs : ContDiffAt ℝ ω v a := h.germ.2.1.snd
theorem As : ContDiffAt ℝ ω acc a := by
  have hx := h.xs
  have hv := h.vs
  unfold acc force
  fun_prop

theorem xd : HasDerivAt (fun t => x (t,a.2)) (v a) a.1 := h.germ.2.2.fst
theorem vd : HasDerivAt (fun t => v (t,a.2)) (acc a) a.1 := h.germ.2.2.snd

theorem Ad : HasDerivAt (fun t => acc (t,a.2)) (-acc a - slope a.2.2 (x a)*v a) a.1 := by
  have hh := (force_rate a.2.2 (x a)).comp_of_eq a.1 h.xd rfl
  exact h.vd.neg.sub hh

theorem xeq (d : Data) : HasDerivAt (fun t => δ d x (t,a.2)) (δ d v a) a.1 :=
  mixed d h.xs (h.near.mono fun _ p => p.xd)

theorem veq (d : Data) : HasDerivAt (fun t => δ d v (t,a.2)) (δ d acc a) a.1 :=
  mixed d h.vs (h.near.mono fun _ p => p.vd)

theorem varied (d : Data) :
    δ d acc a = -δ d v a - slope a.2.2 (x a)*δ d x a - d.2.1*x a - d.2.2*x a^2/2 := by
  have hx := δ_rate h.xs d
  have hl : HasDerivAt (fun t => (move a.2 d t).2.1) d.2.1 0 := (move_rate a.2 d).snd.fst
  have hc : HasDerivAt (fun t => (move a.2 d t).2.2) d.2.2 0 := (move_rate a.2 d).snd.snd
  have ha := (δ_rate h.vs d).neg.sub (((hl.mul hx).const_add 1).add
    ((hc.mul (hx.pow 2)).div_const 2))
  have he := (δ_rate h.As d).unique ha
  simp only [Pi.pow_apply,move_start] at he
  rw [he,slope]
  ring

end ExistsAt

def Y := δ e₀ x
def U := δ e₀ v
def Z := δ e₀ Y
def N := δ e₀ U
def B := δ e₀ acc

def det (p : Phase) := v p * U p - acc p * Y p

theorem constant {f : ℝ → ℝ} {s t : ℝ} (hd : ∀ r ∈ uIcc s t, HasDerivAt f 0 r) :
    f t = f s := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at h
  exact sub_eq_zero.mp h.symm

namespace ExistsAt

variable (h : ExistsAt a)
include h

theorem Ys : ContDiffAt ℝ ω Y a := δ_smooth h.xs _
theorem Us : ContDiffAt ℝ ω U a := δ_smooth h.vs _
theorem Zs : ContDiffAt ℝ ω Z a := δ_smooth h.Ys _

theorem Yd : HasDerivAt (fun t => Y (t,a.2)) (U a) a.1 := h.xeq _
theorem Ud : HasDerivAt (fun t => U (t,a.2)) (B a) a.1 := h.veq _
theorem Zd : HasDerivAt (fun t => Z (t,a.2)) (N a) a.1 :=
  mixed e₀ h.Ys (h.near.mono fun _ p => p.Yd)

theorem B_eq : B a = -U a-slope a.2.2 (x a)*Y a := by
  simpa [Y,U,B,e₀] using h.varied e₀

theorem det_eq : det a = force a.2.2 a.2.1 * Real.exp (-a.1) := by
  have hd : ∀ t ∈ uIcc 0 a.1, HasDerivAt (fun s => Real.exp s * det (s,a.2)) 0 t := by
    intro t ht
    have p := h.take ht
    have hw := (Real.hasDerivAt_exp t).mul ((p.vd.mul p.Ud).sub (p.Ad.mul p.Yd))
    rw [p.B_eq] at hw
    convert! hw using 1
    dsimp
    ring
  have he := constant hd
  have h₀ : det (0,a.2) = force a.2.2 a.2.1 := by simp [det,U,Y,e₀]
  rw [h₀,Real.exp_zero,one_mul] at he
  rw [Real.exp_neg,←div_eq_mul_inv,eq_div_iff (Real.exp_ne_zero _),mul_comm]
  exact he

theorem det_column : U a^2 + v a*N a - B a*Y a - acc a*Z a =
    slope a.2.2 a.2.1 * Real.exp (-a.1) := by
  let γ := fun t => (a.1, move a.2 e₀ t)
  have hk (t : ℝ) : (γ t).2.2 = a.2.2 := by simp [γ,move,e₀,Prod.ext_iff]
  have hh : HasDerivAt (fun t => (move a.2 e₀ t).1) 1 0 := (move_rate _ e₀).fst
  have hp := ((force_rate a.2.2 a.2.1).comp_of_eq 0 hh (by simp)).mul_const (Real.exp (-a.1))
  have he : det ∘ γ =ᶠ[𝓝 0] (fun t => force a.2.2 (move a.2 e₀ t).1 * Real.exp (-a.1)) := by
    filter_upwards [(before a e₀).eventually h.near] with t ht
    change ExistsAt (γ t) at ht
    rw [Function.comp_apply,ht.det_eq,hk]
  have hd := ((δ_rate h.vs e₀).mul (δ_rate h.Us e₀)).sub
    ((δ_rate h.As e₀).mul (δ_rate h.Ys e₀))
  have hw := hd.unique (hp.congr_of_eventuallyEq he)
  simp only [move_start,mul_one] at hw
  change U a * U a + v a * N a - (B a*Y a + acc a*Z a) = _ at hw
  linarith only [hw]

end ExistsAt

/-- Logarithmic and Schwarzian derivatives for one of the two
regular branches, with common terms omitted. -/
def L (a : Phase) := Y a / v a
def numerator (a : Phase) := (Z a - a.2.2.1 * Y a)*v a^2 -
  (2*Y a*U a+Y a^2/2)*v a + acc a*Y a^2
def D (a : Phase) := numerator a / v a^3

namespace ExistsAt

variable (h : ExistsAt a)
include h

theorem num_smooth : ContDiffAt ℝ ω numerator a := by
  unfold numerator
  have hx := h.vs
  have hy := h.Ys
  have hz := h.Zs
  have hu := h.Us
  have ha := h.As
  fun_prop

theorem Ld (h₀ : a.2.1 = 0) (hv : v a ≠ 0) :
    HasDerivAt (fun t => L (t,a.2)) (Real.exp (-a.1)/v a^2) a.1 := by
  have hd := h.det_eq
  simp [force,h₀] at hd
  rw [←hd,det]
  convert! h.Yd.div h.vd hv using 1
  ring

theorem Dd (h₀ : a.2.1 = 0) (hv : v a ≠ 0) :
    HasDerivAt (fun t => D (t,a.2)) (-3*Real.exp (-a.1)^2/v a^4) a.1 := by
  have hd := h.det_eq
  simp [force,h₀] at hd
  have hw := h.det_column
  rw [h₀,show slope a.2.2 0 = a.2.2.1 by simp [slope],←hd,det,h.B_eq] at hw
  have h₁ := (h.Zd.sub (h.Yd.const_mul a.2.2.1)).mul (h.vd.pow 2)
  have h₂ := (((h.Yd.const_mul 2).mul h.Ud).add ((h.Yd.pow 2).div_const 2)).mul h.vd
  have h₃ := h.Ad.mul (h.Yd.pow 2)
  have hh := ((h₁.sub h₂).add h₃).div (h.vd.pow 3) (pow_ne_zero 3 hv)
  rw [←hd,det]
  convert! hh using 1
  simp only [Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.pow_apply,Prod.mk.eta,h.B_eq]
  field_simp
  linear_combination -2 * v a^4 * hw

end ExistsAt
end Parabolic

end
end FourCycles.Quarter
