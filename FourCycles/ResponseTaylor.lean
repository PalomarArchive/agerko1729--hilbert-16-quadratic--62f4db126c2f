module

public import FourCycles.MeasuredSchwarzian
public import FourCycles.QuarterShort

@[expose] public section

/-!
# Taylor coefficients of the normalized flight equations

The coefficient is the corresponding derivative at zero divided
by its factorial. Equality on a right punctured neighborhood
suffices by analyticity.
-/

namespace FourCycles.Quarter

open Set Filter
open scoped Topology ContDiff

noncomputable section

namespace Taylor

structure Series where
  f : ℝ → ℝ
  smooth : ContDiffAt ℝ ω f 0

instance : CoeFun Series (fun _ => ℝ → ℝ) := ⟨Series.f⟩
instance : Mul Series := ⟨fun a b => ⟨a.f * b.f, a.smooth.mul b.smooth⟩⟩
instance : Add Series := ⟨fun a b => ⟨a.f + b.f, a.smooth.add b.smooth⟩⟩
instance : Sub Series := ⟨fun a b => ⟨a.f - b.f, a.smooth.sub b.smooth⟩⟩
instance : SMul ℝ Series := ⟨fun x a => ⟨fun t => x * a t,contDiffAt_const.mul a.smooth⟩⟩

def unit : Series := ⟨fun _ => 1, contDiffAt_const⟩
def D (a : Series) : Series := ⟨deriv a.f, a.smooth.derivWithin le_top⟩
def reflect (a : Series) : Series := ⟨fun t => a (-t),Response.Traversal.Profile.reflected a.smooth⟩
def coeff (a : Series) (n : ℕ) := iteratedDeriv n a.f 0 / n.factorial

variable {a b : Series}

@[simp] theorem mul_apply (a b : Series) (t : ℝ) : (a*b) t = a t*b t := rfl
@[simp] theorem add_apply (a b : Series) (t : ℝ) : (a+b) t = a t+b t := rfl
@[simp] theorem sub_apply (a b : Series) (t : ℝ) : (a-b) t = a t-b t := rfl
@[simp] theorem smul_apply (x : ℝ) (a : Series) (t : ℝ) : (x • a) t = x*a t := rfl
@[simp] theorem unit_apply (t : ℝ) : unit t = 1 := rfl

theorem same (a b : Series) (h : a.f =ᶠ[𝓝[>] 0] b.f) (n : ℕ) : coeff a n = coeff b n := by
  rw [coeff,coeff,(Response.Turn.extend a.smooth b.smooth h).iteratedDeriv_eq n]

theorem zero (a : Series) : coeff a 0 = a 0 := by simp [coeff]

theorem const (n : ℕ) : coeff unit n = if n = 0 then 1 else 0 := by
  unfold coeff unit
  by_cases hn : n = 0 <;> simp [iteratedDeriv_const,hn]

theorem scalar (c : ℝ) (a : Series) (n : ℕ) : coeff (c • a) n = c * coeff a n := by
  change iteratedDeriv n (fun t => c*a.f t) 0 / _ = _
  rw [iteratedDeriv_const_mul c (a.smooth.of_le le_top),coeff,mul_div_assoc]

theorem plus (a b : Series) (n : ℕ) : coeff (a+b) n = coeff a n + coeff b n := by
  change iteratedDeriv n (a.f+b.f) 0 / _ = _
  rw [iteratedDeriv_add (a.smooth.of_le le_top) (b.smooth.of_le le_top),coeff,coeff,add_div]

theorem minus (a b : Series) (n : ℕ) : coeff (a-b) n = coeff a n - coeff b n := by
  change iteratedDeriv n (a.f-b.f) 0 / _ = _
  rw [iteratedDeriv_sub (a.smooth.of_le le_top) (b.smooth.of_le le_top),coeff,coeff,sub_div]

theorem product (a b : Series) (n : ℕ) :
    coeff (a*b) n = ∑ j ∈ Finset.range (n+1), coeff a j * coeff b (n-j) := by
  change iteratedDeriv n (a.f*b.f) 0 / _ = _
  rw [iteratedDeriv_mul (a.smooth.of_le le_top) (b.smooth.of_le le_top),Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have h : ((n.choose i:ℕ):ℝ)*i.factorial*(n-i).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  unfold coeff
  field_simp
  linear_combination iteratedDeriv i a.f 0 * iteratedDeriv (n-i) b.f 0 * h

theorem derivative (a : Series) (n : ℕ) : coeff (D a) n = (n+1)*coeff a (n+1) := by
  unfold coeff D
  rw [iteratedDeriv_succ',Nat.factorial_succ]
  push_cast
  field_simp

theorem reflected (a : Series) (n : ℕ) : coeff (reflect a) n = (-1)^n*coeff a n := by
  unfold coeff reflect
  rw [iteratedDeriv_comp_neg,neg_zero,smul_eq_mul,mul_div_assoc]

theorem parity (h : ∀ᶠ t in 𝓝 0, a (-t) = c*a t) {n : ℕ} (hn : (-1:ℝ)^n ≠ c) : coeff a n = 0 := by
  have he := same (reflect a) (c • a) (h.filter_mono nhdsWithin_le_nhds) n
  rw [reflected,scalar] at he
  by_contra h₀
  exact hn (mul_right_cancel₀ h₀ he)

/-- The force is differentiated in normalized distance. Its value
at rest is one. Succeeding values give the turn slope, curvature,
and normalized third derivative. -/
structure Motion where
  V : Series
  z : Series
  T : Series
  G : Series
  F : ℕ → Series
  one : F 0 0 = 1
  symm : ∀ᶠ t in 𝓝 0, V (-t) = -V t ∧ z (-t) = -z t ∧ T (-t) = T t ∧ G (-t) = -G t
  force : ∀ j, ∀ᶠ t in 𝓝[>] 0, D (F j) t = -V t * (1-z t^2) / 4 * F (j+1) t
  rate : ∀ᶠ t in 𝓝[>] 0, D V t = F 0 t ∧
    V t * D z t = V t*(1-z t^2)/2 - 2*z t*F 0 t ∧
    2*z t*D T t = T t - 2*z t*Response.B t (z t) ∧
    z t*D G t = G t + z t*Response.C t (z t)

namespace Motion

variable (a : Motion)

def slope := a.F 1 0
def bend := a.F 2 0
def third := a.F 3 0

theorem at_zero : a.V 0 = 0 ∧ a.z 0 = 0 ∧ a.G 0 = 0 := by
  have he := a.symm.self_of_nhds
  rw [neg_zero] at he
  exact ⟨by linarith [he.1],by linarith [he.2.1],by linarith [he.2.2.2]⟩

def q : Series := ⟨fun t => Real.exp (t/2)/(1+a.z t)^2,
  (contDiffAt_id.div_const 2).exp.div ((contDiffAt_const.add a.z.smooth).pow 2)
    (by simp [a.at_zero.2.1])⟩

def A := a.q * (unit - a.z)
def B := a.q * a.A
def W := unit - a.z*a.z
def velocity := a.V * a.W

theorem Qlaw (n : ℕ) :
    coeff ((unit+a.z)*D a.q) n =
      coeff (a.q*((1/2:ℝ) • (unit+a.z)-(2:ℝ) • D a.z)) n := by
  apply same
  have hs := a.z.smooth
  have hn : ∀ᶠ t in 𝓝 0, 1+a.z t ≠ 0 :=
    (continuousAt_const.add hs.continuousAt).eventually_ne (by simp [a.at_zero.2.1])
  filter_upwards [hn.filter_mono nhdsWithin_le_nhds,(hs.eventually (by simp)).filter_mono
    nhdsWithin_le_nhds] with t ht hd
  have hz := (hd.differentiableAt (by simp)).hasDerivAt
  have he := ((hasDerivAt_id' t).div_const 2).exp.div ((hz.const_add 1).pow 2) (pow_ne_zero 2 ht)
  change HasDerivAt a.q.f _ t at he
  simp only [mul_apply,add_apply,unit_apply,smul_apply,sub_apply,D,he.deriv]
  simp only [q,Pi.pow_apply]
  field_simp
  ring

theorem Flaw (j n : ℕ) :
    coeff (D (a.F j)) n = coeff ((-1/4:ℝ) • (a.velocity * a.F (j+1))) n := by
  apply same
  filter_upwards [a.force j] with t ht
  simp only [velocity,W,smul_apply,mul_apply,unit_apply,sub_apply,ht]
  ring

theorem Vlaw (n : ℕ) : coeff (D a.V) n = coeff (a.F 0) n := same _ _ (a.rate.mono fun _ h => h.1) n

theorem zlaw (n : ℕ) :
    coeff (a.V*D a.z) n = coeff ((1/2:ℝ) • a.velocity - (2:ℝ) • (a.z*a.F 0)) n := by
  apply same
  filter_upwards [a.rate] with t ht
  simp only [velocity,W,smul_apply,mul_apply,unit_apply,sub_apply,ht.2.1]
  ring

def Z2 := a.z*a.z
def Z3 := a.z*a.Z2

theorem Tlaw (n : ℕ) :
    coeff ((2:ℝ) • (a.z*D a.T)) n = coeff (a.T - (4:ℝ) • (a.Z2*(a.A+reflect a.A))) n := by
  apply same
  filter_upwards [a.rate,a.symm.filter_mono nhdsWithin_le_nhds] with t ht hs
  have h := ht.2.2.1
  unfold Response.B at h
  simp only [smul_apply,mul_apply,unit_apply,sub_apply,add_apply,Z2,A,reflect,q,hs.2.1,←sub_eq_add_neg]
  linear_combination h

theorem Glaw (n : ℕ) :
    coeff (a.z*D a.G) n = coeff (a.G + (24:ℝ) • (a.Z3*(a.B+reflect a.B))) n := by
  apply same
  filter_upwards [a.rate,a.symm.filter_mono nhdsWithin_le_nhds] with t ht hs
  have he (x : ℝ) : Real.exp x = Real.exp (x/2)^2 := by
    rw [pow_two,←Real.exp_add,add_halves]
  have h := ht.2.2.2
  unfold Response.C at h
  rw [he t,he (-t)] at h
  simp only [smul_apply,mul_apply,unit_apply,sub_apply,add_apply,Z3,Z2,A,B,reflect,q,hs.2.1,←sub_eq_add_neg]
  simp only [div_eq_mul_inv,←inv_pow] at h ⊢
  linear_combination h

theorem V0 : coeff a.V 0 = 0 := (zero _).trans a.at_zero.1
theorem z0 : coeff a.z 0 = 0 := (zero _).trans a.at_zero.2.1
theorem F0 : coeff (a.F 0) 0 = 1 := (zero _).trans a.one
theorem q0 : coeff a.q 0 = 1 := by simp [zero,q,a.at_zero.2.1]
theorem T3 : coeff a.T 3 = 0 :=
  parity (c := 1) (a.symm.mono fun t h => by simpa using h.2.2.1) (by norm_num)
theorem G6 : coeff a.G 6 = 0 :=
  parity (c := -1) (a.symm.mono fun t h => by simpa using h.2.2.2) (by norm_num)

end Motion

namespace Physical

variable {M τ : ℝ → ℝ} {E : ℝ} (v : Response.Traversal M τ E)

def H := v.force v.h

def row : ℕ → ℝ → ℝ
  | 0 => fun x => v.force x / H v
  | j+1 => fun x => H v * deriv (row j) x / v.a x

theorem height (c : v.Continuation) : 0 < H v := by
  have h := c.q.square_turn
  exact div_pos (by nlinarith [c.q.p_pos]) (v.damping _ ⟨v.pos,le_rfl⟩)

theorem row_smooth (n : ℕ) {x : ℝ} (hx : x ∈ Ioc 0 v.h) : ContDiffAt ℝ ω (row v n) x := by
  induction n with
  | zero => exact (v.force_smooth hx).div_const _
  | succ j ih =>
    exact (contDiffAt_const.mul (ih.derivWithin le_top)).div
      (v.ca _ (Ioc_subset_Icc_self hx)) (v.damping _ hx).ne'

theorem one (c : v.Continuation) (x : ℝ) : row v 1 x = v.slope x := by
  change H v * deriv (fun y => v.force y / H v) x / v.a x = _
  rw [deriv_div_const,mul_div_cancel₀ _ (height v c).ne']
  rfl

theorem rates {t : ℝ} (ht : t ∈ Ioo 0 (τ E)) :
    HasDerivAt (fun y => v.p y+v.n y) (v.force (v.X t)) t ∧
    HasDerivAt v.X (-(v.p t+v.n t)*(1-v.z t^2)/(4*v.a (v.X t))) t ∧
    HasDerivAt v.z ((1-v.z t^2)/2 - 2*v.z t*v.force (v.X t)/(v.p t+v.n t)) t := by
  obtain ⟨hn,hp⟩ := v.velocities (Ioo_subset_Ioc_self ht)
  have hm := hn.trans hp
  have ha := v.damping _ (Ioo_subset_Ioc_self (v.X_interior ht))
  have hh := v.speed_derivatives ht
  refine ⟨(hh.1.fun_add hh.2).congr_deriv ?_, (v.X_deriv ht).congr_deriv ?_,
    (v.input_equations ht).1.congr_deriv ?_⟩
  · field_simp
    ring
  · change (-v.a (v.X t)*(1/v.p t+1/v.n t))⁻¹ = _
    rw [v.z_eq]
    field_simp
    ring
  · rw [v.z_eq,Response.Traversal.σ]
    field_simp
    ring

variable {v} (r : v.AnalyticResponses)

def jets (n : ℕ) : Series := ⟨row v n ∘ r.X,by
  have h := row_smooth v n ⟨v.pos,le_rfl⟩
  rw [←r.start.1] at h
  exact h.comp 0 r.position⟩

private theorem lifted : ∀ᶠ t in 𝓝[>] 0,
    (r.V =ᶠ[𝓝 t] fun y => v.p y+v.n y) ∧ (r.X =ᶠ[𝓝 t] v.X) ∧ (r.z =ᶠ[𝓝 t] v.z) ∧
    (r.T =ᶠ[𝓝 t] v.T) ∧ (r.G =ᶠ[𝓝 t] v.G) := by
  have h := (eventually_nhdsWithin_iff.mp r.actual).eventually_nhds
  filter_upwards [self_mem_nhdsWithin,h.filter_mono nhdsWithin_le_nhds] with t ht he
  have hh := (he.and (show ∀ᶠ s in 𝓝 t, 0 < s from lt_mem_nhds ht)).mono fun _ h => h.1 h.2
  exact ⟨hh.mono fun _ h => h.1,hh.mono fun _ h => h.2.1,hh.mono fun _ h => h.2.2.1,
    hh.mono fun _ h => h.2.2.2.1,hh.mono fun _ h => h.2.2.2.2⟩

def motion (h : 0 < H v) : Motion where
  V := ⟨fun t => r.V t / H v,r.speed.div_const _⟩
  z := ⟨r.z,r.ratio⟩
  T := ⟨r.T,r.first⟩
  G := ⟨r.G,r.second⟩
  F := jets r
  one := by
    change v.force (r.X 0) / H v = 1
    rw [r.start.1]
    exact div_self h.ne'
  symm := by
    filter_upwards [r.parity] with t ht
    refine ⟨?_,ht.2.2⟩
    change r.V (-t) / H v = _
    rw [ht.1,neg_div]
  force := by
    intro j
    filter_upwards [Ioo_mem_nhdsGT v.duration_pos,lifted r,r.actual] with t ht he hs
    change deriv (row v j ∘ r.X) t = -(r.V t/H v)*(1-r.z t^2)/4 *
      (H v * deriv (row v j) (r.X t) / v.a (r.X t))
    have hd := (row_smooth v j (Ioo_subset_Ioc_self (v.X_interior ht))).differentiableAt (by simp)
    have hr := (rates v ht).2.1.congr_of_eventuallyEq he.2.1
    rw [(hd.hasDerivAt.comp_of_eq t hr hs.2.1.symm).deriv,hs.1,hs.2.1,hs.2.2.1]
    field_simp
  rate := by
    filter_upwards [Ioo_mem_nhdsGT v.duration_pos,lifted r,r.actual] with t ht he hs
    obtain ⟨hv,_,hz⟩ := rates v ht
    obtain ⟨hT,hG⟩ := v.response ht
    have h₀ := ((hv.congr_of_eventuallyEq he.1).div_const (H v)).deriv
    have h₁ := (hz.congr_of_eventuallyEq he.2.2.1).deriv
    have h₂ := (hT.congr_of_eventuallyEq he.2.2.2.1).deriv
    have h₃ := (hG.congr_of_eventuallyEq he.2.2.2.2).deriv
    have hp := v.velocities (Ioo_subset_Ioc_self ht)
    have hn := (add_pos (hp.1.trans hp.2) hp.1).ne'
    have ha := (v.z_bounds (Ioo_subset_Ioc_self ht)).1.ne'
    simp only [D,jets,row,Function.comp_apply,h₀,h₁,h₂,h₃,hs.1,hs.2.1,hs.2.2.1,hs.2.2.2.1,hs.2.2.2.2,
      true_and]
    constructor
    · field_simp
    constructor <;> field_simp

end Physical
end Taylor

end
end FourCycles.Quarter
