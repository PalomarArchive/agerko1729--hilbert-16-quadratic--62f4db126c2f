module

public import FourCycles.Variation
public import FourCycles.AffineVariation
public import FourCycles.Maximum

@[expose] public section

/-!
# The two coefficient variations of Lemmas 5.12 and 5.13

The affine direction that increases `e` differs from `Y` by an
infinitesimal dilation. It contributes just a boundary term in the
determinant formula. The horizontal sign also has a direct proof
by integrating a primitive in the ordinate along a neutral tour.
-/

namespace FourCycles.Variation

open Set Filter MeasureTheory
open scoped Topology

noncomputable section

/-- Physical coefficient direction after restoration of the normalization. -/
def restored (p : Params) (z : Plane) : Plane :=
  (-p.direction.A * z.1 + p.direction.e * z.2 + p.direction.j,p.direction.A * p.t)

/-- Exact affine dependence on the two variation parameters. -/
theorem vary_eval (p : Params) (a b : ℝ) (z : Plane) :
    (p.vary (a,b)).field.eval z = p.field.eval z + a • restored p z + b • ((1,0) : Plane) := by
  rw [Params.field_eval,Params.field_eval]
  ext <;> simp [Params.vary,restored,Params.t,div_eq_mul_inv] <;> ring

theorem restored_eq (p : Params) (hA : 1 + p.A ≠ 0) (z : Plane) :
    restored p z = Y p z + (1+p.A)⁻¹ •
      (Retention.jac p.field z z - (2:ℝ) • p.field.eval z) := by
  rw [Params.field_eval]
  ext <;> simp [restored,Params.direction,Params.k,Params.field,Retention.jac,Poly.dx,Poly.dy,Y,
    Params.t,div_eq_mul_inv] <;> field_simp <;> ring

/-- Primitive chosen to vanish at the section. -/
def primitive (p : Params) (y : ℝ) := y * ((y/p.A)^(2*p.q) - 1) / (2*p.q)

theorem primitive_deriv (p : Params) (ha : 0 < p.A) (hq : 0 < p.q) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (primitive p) (1 + (1+2*p.q) / y * primitive p y) y := by
  have hp := div_pos hy ha
  have hh := (Real.hasDerivAt_rpow_const (p := 2*p.q) (Or.inl hp.ne')).comp y
    ((hasDerivAt_id y).div_const p.A)
  have hd := ((hasDerivAt_id y).mul (hh.sub_const 1)).div_const (2*p.q)
  convert! hd using 1
  simp only [Function.comp_apply,id_eq,primitive,Real.rpow_sub hp,Real.rpow_one]
  field_simp
  ring

theorem primitive_sign (p : Params) (ha : 0 < p.A) (hq : 0 < p.q) {y : ℝ} (hy : 0 < y)
    (hne : y ≠ p.A) : 0 < p.h y * primitive p y := by
  have hyA := div_pos hy ha
  have hqq : 0 < 2*p.q := by positivity
  rcases lt_or_gt_of_ne hne with h|h
  · have hl := Real.rpow_lt_one hyA.le ((div_lt_one ha).mpr h) hqq
    apply mul_pos_of_neg_of_neg
    · exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr h) (by linarith)) hy
    · exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hy (sub_neg.mpr hl)) hqq
  · have hl := Real.one_lt_rpow ((one_lt_div ha).mpr h) hqq
    apply mul_pos
    · exact div_pos (mul_pos (sub_pos.mpr h) (by linarith)) hy
    · exact div_pos (mul_pos hy (sub_pos.mpr hl)) hqq

/-- A closed, upper-half-plane segment and its integrating factor. -/
structure Trajectory (p : Params) where
  T : ℝ
  pos : 0 < T
  z : ℝ → Plane
  w : ℝ → ℝ
  closed : z T = z 0
  solution : ∀ t ∈ Icc 0 T, HasDerivAt z (p.field.eval (z t)) t
  upper : ∀ t ∈ Icc 0 T, 0 < (z t).2
  start : w 0 = 1
  weight : ∀ t ∈ Icc 0 T, HasDerivAt w (-p.field.trace (z t) * w t) t
  positive : ∀ t ∈ Icc 0 T, 0 < w t

namespace Trajectory

variable {p : Params} (h : Trajectory p)

def x (t : ℝ) := (h.z t).1
def y (t : ℝ) := (h.z t).2
def P (t : ℝ) := (p.field.eval (h.z t)).1
def Q (t : ℝ) := (p.field.eval (h.z t)).2
def horizontal := ∫ t in 0..h.T, h.w t * h.Q t
def numerator := ∫ t in 0..h.T, h.w t * h.y t * (1+h.y t)
def S := h.numerator / h.horizontal

theorem x_rate (t : ℝ) (ht : t ∈ Icc 0 h.T) : HasDerivAt h.x (h.P t) t :=
  (hasFDerivAt_fst (𝕜 := ℝ) (p := h.z t)).comp_hasDerivAt t (h.solution t ht)

theorem y_rate (t : ℝ) (ht : t ∈ Icc 0 h.T) : HasDerivAt h.y (h.Q t) t :=
  (hasFDerivAt_snd (𝕜 := ℝ) (p := h.z t)).comp_hasDerivAt t (h.solution t ht)

private lemma Q_eq (t : ℝ) : h.Q t = h.x t * h.y t + p.A*p.t := by
  simp only [Q,Params.field_eval,x,y,Params.t,div_eq_mul_inv]

theorem trace_eq_general (ha : 0 < p.A ∧ 0 < p.q) (t : ℝ) (ht : t ∈ Icc 0 h.T) :
    p.field.trace (h.z t) = (1+2*p.q) * h.Q t / h.y t + p.h (h.y t) := by
  rw [h.Q_eq,←p.divergence (h.x t) (y := h.y t) (h.upper t ht).ne' (by linarith [ha.2])]
  dsimp only [Field.trace, Params.field, Poly.dx, Poly.dy, x,y]
  ring

theorem trace_eq (ha : p.admissible) (t : ℝ) (ht : t ∈ Icc 0 h.T) :
    p.field.trace (h.z t) = (1+2*p.q) * h.Q t / h.y t + p.h (h.y t) :=
  h.trace_eq_general ⟨ha.1,ha.2.1.1⟩ t ht

private lemma exists_off (ha : p.admissible) : ∃ t ∈ Icc 0 h.T, h.y t ≠ p.A := by
  by_contra! hh
  have hv (t : ℝ) (ht : t ∈ Ioo 0 h.T) : h.x t = p.xNull p.A := by
    have he : h.y =ᶠ[𝓝 t] (fun _ => p.A) :=
      (show ∀ᶠ s in 𝓝 t, s ∈ Ioo 0 h.T from isOpen_Ioo.mem_nhds ht).mono
        fun s hs => hh s (Ioo_subset_Icc_self hs)
    have hq := (h.y_rate t (Ioo_subset_Icc_self ht)).unique ((hasDerivAt_const t p.A).congr_of_eventuallyEq he)
    rw [h.Q_eq,hh t (Ioo_subset_Icc_self ht)] at hq
    rw [p.xNull_eq,eq_div_iff ha.1.ne']
    linarith
  obtain ⟨t,ht,hu⟩ := exists_between h.pos
  have he : h.x =ᶠ[𝓝 t] (fun _ => p.xNull p.A) :=
    (show ∀ᶠ s in 𝓝 t, s ∈ Ioo 0 h.T from Ioo_mem_nhds ht hu).mono hv
  have hp := (h.x_rate t ⟨ht.le,hu.le⟩).unique ((hasDerivAt_const t _).congr_of_eventuallyEq he)
  have hz : h.z t = (p.xNull p.A,p.A) := Prod.ext (hv t ⟨ht,hu⟩) (hh t ⟨ht.le,hu.le⟩)
  rw [P,hz,p.field_nullcline ha.1.ne'] at hp
  have hpos := coefficient_pos ha
  change p.R p.A = 0 at hp
  simp [hp] at hpos

theorem continuous_Q : ContinuousOn (fun t => h.w t * h.Q t) (Icc 0 h.T) := by
  intro t ht
  have hc := (Retention.field_rate p.field (h.solution t ht)).continuousAt
  exact ((h.weight t ht).continuousAt.mul hc.snd).continuousWithinAt

theorem continuous_num : ContinuousOn (fun t => h.w t * h.y t * (1+h.y t)) (Icc 0 h.T) := by
  intro t ht
  have hc := (h.y_rate t ht).continuousAt
  exact (((h.weight t ht).continuousAt.mul hc).mul (continuousAt_const.add hc)).continuousWithinAt

theorem primitiveI_general (ha : 0 < p.A ∧ 0 < p.q) (t : ℝ) (ht : t ∈ Icc 0 h.T) :
    HasDerivAt (fun s => h.w s * primitive p (h.y s))
      (h.w t * h.Q t - h.w t * (p.h (h.y t) * primitive p (h.y t))) t := by
  have hv := (primitive_deriv p ha.1 ha.2 (h.upper t ht)).comp t (h.y_rate t ht)
  convert! (h.weight t ht).mul hv using 1
  rw [h.trace_eq_general ha t ht]
  dsimp only [Function.comp_apply,y]
  ring

theorem primitiveI (ha : p.admissible) (t : ℝ) (ht : t ∈ Icc 0 h.T) :
    HasDerivAt (fun s => h.w s * primitive p (h.y s))
      (h.w t * h.Q t - h.w t * (p.h (h.y t) * primitive p (h.y t))) t :=
  h.primitiveI_general ⟨ha.1,ha.2.1.1⟩ t ht

/-- A primitive with the sign of the damping turns the signed
horizontal integral into a strictly positive integral at neutrality. -/
theorem horizontal_pos_general (ha : 0 < p.A ∧ 0 < p.q)
    (hoff : ∃ t ∈ Icc 0 h.T, h.y t ≠ p.A) (hn : h.w h.T = 1) : 0 < h.horizontal := by
  let k := fun t => h.w t * (p.h (h.y t) * primitive p (h.y t))
  have hc : ContinuousOn k (Icc 0 h.T) := by
    intro t ht
    have hv := (h.y_rate t ht).continuousAt
    have hm := (primitive_deriv p ha.1 ha.2 (h.upper t ht)).continuousAt.comp_of_eq hv rfl
    have hd : ContinuousAt (p.h ∘ h.y) t := by
      exact ((hv.sub continuousAt_const).mul (continuousAt_const.add hv)).div hv (h.upper t ht).ne'
    exact ((h.weight t ht).continuousAt.mul (hd.mul hm)).continuousWithinAt
  have hp : 0 < ∫ t in 0..h.T, k t := by
    have hk (t : ℝ) (ht : t ∈ Icc 0 h.T) (hn : h.y t ≠ p.A) : 0 < k t :=
      mul_pos (h.positive t ht) (primitive_sign p ha.1 ha.2 (h.upper t ht) hn)
    refine intervalIntegral.integral_pos h.pos hc ?_ ?_
    · intro t ht
      by_cases he : h.y t = p.A
      · simp [k,he,Params.h]
      exact (hk _ (Ioc_subset_Icc_self ht) he).le
    · obtain ⟨s,hs,hne⟩ := hoff
      exact ⟨s,hs,hk s hs hne⟩
  have hi := h.continuous_Q
  rw [←uIcc_of_le h.pos.le] at hi hc
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => h.primitiveI_general ha t (by rwa [uIcc_of_le h.pos.le] at ht))
    (hi.intervalIntegrable.sub hc.intervalIntegrable)
  rw [intervalIntegral.integral_sub hi.intervalIntegrable hc.intervalIntegrable] at he
  have hy : h.y h.T = h.y 0 := congrArg Prod.snd h.closed
  rw [hn,h.start,hy,sub_self] at he
  rw [horizontal,sub_eq_zero.mp he]
  exact hp

theorem horizontal_pos (ha : p.admissible) (hn : h.w h.T = 1) : 0 < h.horizontal :=
  h.horizontal_pos_general ⟨ha.1,ha.2.1.1⟩ (h.exists_off ha) hn

end Trajectory

def dilated (p : Params) (z : Plane) := (B p).eval z + (1+p.A)⁻¹ * wedge (p.field.eval z) z

def κ (p : Params) := -p.R p.A / p.A

/-- The dilation contributes the derivative of a determinant and
thus only an endpoint correction on multiplication by the weight. -/
theorem dilated_rate_general {p : Params} (hp : 0 < p.A ∧ 0 < p.q) {z : ℝ → Plane} {t : ℝ}
    (h : HasDerivAt z (p.field.eval (z t)) t) :
    HasDerivAt (fun s => dilated p (z s))
      (p.field.trace (z t) * dilated p (z t) - wedge (p.field.eval (z t)) (restored p (z t))
        - b₀ p * (p.field.eval (z t)).2 - κ p * (z t).2 * (1+(z t).2)) t := by
  have hd := Retention.field_rate ⟨B p,B p⟩ h
  have hu := (hasFDerivAt_fst (𝕜 := ℝ) (p := ((B p).eval (z t),(B p).eval (z t)))).comp_hasDerivAt t hd
  have h₁ : HasDerivAt (fun s => (B p).eval (z s))
      ((B p).dx (z t) * (p.field.eval (z t)).1 + (B p).dy (z t) * (p.field.eval (z t)).2) t := hu
  have h₂ := Retention.variation_rate (Y := p.field.eval (z t)-Retention.jac p.field (z t) (z t))
    p.field h (show HasDerivAt z _ t by rw [add_sub_cancel]; exact h)
  have h₃ := h₁.add (h₂.const_mul (1+p.A)⁻¹)
  have ha := determinant p hp.1.ne' (by linarith [hp.2]) (z t)
  convert! h₃ using 1
  rw [restored_eq p (by linarith [hp.1])]
  simp only [dilated,wedge,κ,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul,neg_div] at *
  linear_combination ha

theorem dilated_rate {p : Params} (hp : p.admissible) {z : ℝ → Plane} {t : ℝ}
    (h : HasDerivAt z (p.field.eval (z t)) t) :
    HasDerivAt (fun s => dilated p (z s))
      (p.field.trace (z t) * dilated p (z t) - wedge (p.field.eval (z t)) (restored p (z t))
        - b₀ p * (p.field.eval (z t)).2 - κ p * (z t).2 * (1+(z t).2)) t :=
  dilated_rate_general ⟨hp.1,hp.2.1.1⟩ h

/-- One variation column. The point of the section itself may vary,
with initial velocity `ξ 0`. -/
structure Column {p : Params} (h : Trajectory p) (s : Plane) (a b d : ℝ) where
  ξ : ℝ → Plane
  dt : ℝ
  ode : ∀ t ∈ Icc 0 h.T, HasDerivAt ξ (Retention.jac p.field (h.z t) (ξ t) +
    (a • restored p (h.z t) + b • ((1,0) : Plane))) t
  terminal : ξ h.T = ξ 0 + d • s + dt • p.field.eval (h.z 0)

namespace Column

variable {p : Params} {h : Trajectory p} {s : Plane} {a b d : ℝ} (v : Column h s a b d)

def endpoint := wedge (p.field.eval (h.z 0)) (v.ξ 0) + a * dilated p (h.z 0)

/-- Exact period identity. The last term records the moving section and
the dilation of the affine coefficient change at a nonneutral orbit. -/
theorem integrated_general (hp : 0 < p.A ∧ 0 < p.q) :
    h.w h.T * (-wedge (p.field.eval (h.z 0)) s) * d =
      (a * b₀ p + b) * h.horizontal + a * κ p * h.numerator + (h.w h.T - 1) * v.endpoint := by
  let k := fun t => h.w t * (wedge (p.field.eval (h.z t)) (v.ξ t) + a * dilated p (h.z t))
  have hd (t : ℝ) (ht : t ∈ uIcc 0 h.T) :
      HasDerivAt k (-(a*b₀ p+b) * (h.w t * h.Q t) - (a * κ p) * (h.w t*h.y t*(1+h.y t))) t := by
    rw [uIcc_of_le h.pos.le] at ht
    have h₁ := Retention.variation_rate p.field (h.solution t ht) (v.ode t ht)
    have h₂ := (dilated_rate_general hp (h.solution t ht)).const_mul a
    convert! (h.weight t ht).mul (h₁.add h₂) using 1
    simp only [Pi.add_apply,wedge,Trajectory.Q,Trajectory.y,Prod.fst_add,Prod.snd_add,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  have hh := h.continuous_Q
  have hn := h.continuous_num
  rw [←uIcc_of_le h.pos.le] at hh hn
  have h₁ := hh.intervalIntegrable (μ := volume) |>.const_mul (-(a*b₀ p+b))
  have h₂ := hn.intervalIntegrable (μ := volume) |>.const_mul (a*κ p)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (h₁.sub h₂)
  rw [intervalIntegral.integral_sub h₁ h₂,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at he
  change -(a*b₀ p+b)*h.horizontal-(a*κ p)*h.numerator = k h.T-k 0 at he
  simp only [k,h.start,h.closed,v.terminal,wedge,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at he
  unfold endpoint wedge
  linear_combination he

theorem integrated (hp : p.admissible) :
    h.w h.T * (-wedge (p.field.eval (h.z 0)) s) * d =
      (a * b₀ p + b) * h.horizontal + a * κ p * h.numerator + (h.w h.T - 1) * v.endpoint :=
  v.integrated_general ⟨hp.1,hp.2.1.1⟩

end Column

/-- A pair of columns in the two physical coefficient directions. -/
structure Columns (p : Params) (a b : ℝ) where
  path : Trajectory p
  sec : Plane
  orientation : wedge (p.field.eval (path.z 0)) sec < 0
  first : Column path sec 1 0 a
  second : Column path sec 0 1 b

namespace Columns
variable {p : Params} {a b : ℝ} (v : Columns p a b)

def normal := -wedge (p.field.eval (v.path.z 0)) v.sec

theorem values (hp : p.admissible) (hn : v.path.w v.path.T = 1) :
    0 < b ∧ a / b = b₀ p + κ p * v.path.S := by
  have hpos := v.path.horizontal_pos hp hn
  have hr : 0 < v.normal := neg_pos.mpr v.orientation
  have ha : v.normal * a = b₀ p * v.path.horizontal + κ p * v.path.numerator := by
    simpa only [normal,hn,one_mul,add_zero,sub_self,zero_mul] using v.first.integrated hp
  have hb : v.normal * b = v.path.horizontal := by
    simpa only [normal,hn,one_mul,zero_add,zero_mul,add_zero,sub_self] using v.second.integrated hp
  have hb' : 0 < b := pos_of_mul_pos_right (hb.symm ▸ hpos) hr.le
  refine ⟨hb',?_⟩
  rw [←mul_div_mul_left a b hr.ne',ha,hb,Trajectory.S]
  field_simp

/-- The defect in the ratio away from neutrality is proportional to the
defect of the reciprocal multiplier. -/
theorem defect (hp : p.admissible) (hb : b ≠ 0) (hm : v.path.horizontal ≠ 0) :
    a / b = b₀ p + κ p * v.path.S + (v.path.w v.path.T - 1) *
      ((v.first.endpoint - a / b * v.second.endpoint) / v.path.horizontal) := by
  have ha := v.first.integrated hp
  have hc := v.second.integrated hp
  unfold Trajectory.S
  field_simp
  linear_combination b * ha - a * hc

end Columns

end
end FourCycles.Variation
