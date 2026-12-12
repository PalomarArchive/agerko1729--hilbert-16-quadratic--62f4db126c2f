module

public import FourCycles.JacobiDepth

@[expose] public section

/-!
# Force restoration at an interior stationary point (§14.6)

A projective change of position maps the continuation past the
turn to a bounded interval. The resulting majorant controls the
potential between the minimum and the physical turn.
-/

noncomputable section
namespace FourCycles.Jacobi
open Set Filter
open scoped Topology

theorem primitive_derivative {f : ℝ → ℝ} {I : Set ℝ} (hi : IsOpen I) (h : I.OrdConnected)
    (hf : ∀ x ∈ I, ContinuousAt f x) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    HasDerivAt (fun y => ∫ t in a..y, f t) (f b) b := by
  have hc : ContinuousOn f I := fun x hx => (hf x hx).continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right ((hc.mono (h.uIcc_subset ha hb)).intervalIntegrable)
    (hc.stronglyMeasurableAtFilter hi b hb) (hf b hb)

namespace Angular.Regular

variable {a : Angular} (g : a.Regular) {x y : ℝ}
include g

theorem T₁_pos (hx : a.j < x) : 1 < a.T₁ x := by
  have hb := g.cubic
  have hV := g.pole
  have h := a.mPos
  have h' := sub_pos.mpr hx
  exact lt_add_of_pos_right _ (by positivity)

theorem T_bound (hx : a.j < x) (hy : x ≤ y) :
    a.T x ≤ a.T y ∧ a.T y ≤ a.T x+a.T₁ x*(y-x) := by
  have hb := g.cubic
  have hV := g.pole
  have h := a.mPos
  have hu := sub_pos.mpr hx
  have hv := sub_pos.mpr (hx.trans_le hy)
  have hw := sub_nonneg.mpr hy
  have ha : a.T y-a.T x = (y-x)*(1+a.m^2*a.V/(a.B*(y-a.j)*(x-a.j))) := by
    unfold T
    field_simp
    rw [a.mEq]
    ring
  have he : a.T x+a.T₁ x*(y-x)-a.T y = a.m^2*a.V*(y-x)^2/(a.B*(y-a.j)*(x-a.j)^2) := by
    unfold T T₁
    field_simp
    rw [a.mEq]
    ring
  constructor
  · rw [←sub_nonneg,ha]; positivity
  · rw [←sub_nonneg,he]; positivity

end Angular.Regular

/-- Data intrinsic to a stationary slope below the reference. -/
structure Bottom (a : Angular) (p : DoubleParams) where
  frame : Frame a p
  reg : a.Regular
  z : ℝ
  high : a.j < z
  station : a.lam₁ z = 0
  below : a.lam z < gamma a.P

namespace Bottom

variable {a : Angular} {p : DoubleParams} (r : Bottom a p)

def α := a.B*r.z^2*a.depth r.z
def chart := r.reg.chart r.high r.station r.below
def X (v : ℝ) := r.z/(1-v)
def v (x : ℝ) := 1-r.z/x
def G (v : ℝ) := a.B*a.K₁ p (r.X v)*a.T (r.X v)/r.α
def Φ (v : ℝ) := a.Φ p (r.X v)
def L (v : ℝ) := a.L p (r.X v)*r.z/(1-v)^2
def F (v : ℝ) := ∫ t in (0:ℝ)..v, r.G t*r.L t

theorem pos : 0 < r.z := a.jPos.trans r.high
theorem αpos : 0 < r.α := by
  have h := r.below
  change gamma a.P-r.α < gamma a.P at h
  linarith only [h]

theorem T_eq : a.T r.z = (a.T₁ r.z*r.z*(r.z+a.σ)+(r.z-a.j)*a.depth r.z)/a.H := by
  have hb := r.reg.cubic
  have hk := a.Kpos p r.high
  have hn := a.Npos r.high
  have hz := r.pos
  have hp := a.hPos
  have he : a.G p =ᶠ[𝓝 r.z] fun t => gamma a.P*a.Φ p t+a.B*a.K₁ p t*a.T t := by
    filter_upwards [eventually_gt_nhds r.high] with y hy
    exact r.frame.restored hb hy
  have h₁ := ((r.frame.dK r.high).const_mul a.B).mul (a.dT hb r.high)
  have hd := (r.frame.dG hb r.high).unique ((((r.frame.dΦ r.high).const_mul (gamma a.P)).add h₁).congr_of_eventuallyEq he)
  unfold Angular.lam Angular.L at hd
  field_simp at hd ⊢
  apply mul_left_cancel₀ (mul_ne_zero hb.ne' (sq_pos_of_pos hz).ne')
  linear_combination hd

theorem Tpos : 0 < a.T r.z := by
  have hm := (r.reg.bounds r.high r.station r.below).1
  have hu := zero_lt_one.trans (r.reg.T₁_pos r.high)
  have hz := r.pos
  have hs := sub_pos.mpr r.high
  have hh := a.hPos
  have hn := a.Npos r.high
  rw [r.T_eq]
  positivity

theorem X_zero : r.X 0 = r.z := by simp [X]

variable {v y : ℝ}

theorem X_mem (hv : v ∈ Ico (0:ℝ) 1) : r.z ≤ r.X v := by
  apply (le_div_iff₀ (sub_pos.mpr hv.2)).mpr
  linarith only [mul_nonneg r.pos.le hv.1]
theorem v_mem (hy : r.z ≤ y) : r.v y ∈ Ico (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr ((div_le_one (r.pos.trans_le hy)).mpr hy),sub_lt_self _ (div_pos r.pos (r.pos.trans_le hy))⟩
theorem X_v (hy : r.z ≤ y) : r.X (r.v y) = y := by
  have hz := r.pos
  have hh := hz.trans_le hy
  rw [X,Bottom.v,sub_sub_cancel]
  field_simp

theorem Gpos (hv : v ∈ Ico (0:ℝ) 1) : 0 < r.G v :=
  div_pos (mul_pos (mul_pos r.reg.cubic (a.Kpos p (r.high.trans_le (r.X_mem hv))))
    (r.Tpos.trans_le (r.reg.T_bound r.high (r.X_mem hv)).1)) r.αpos

theorem Lpos (hv : v ∈ Ico (0:ℝ) 1) : 0 < r.L v :=
  div_pos (mul_pos (a.Lpos p (r.high.trans_le (r.X_mem hv))) r.pos) (sq_pos_of_pos (sub_pos.mpr hv.2))

theorem dX (hv : v < 1) : HasDerivAt r.X (r.z/(1-v)^2) v := by
  convert! (hasDerivAt_const v r.z).div ((hasDerivAt_id' v).const_sub 1) (sub_pos.mpr hv).ne' using 1
  ring

theorem hd (hv : v < 1) (h : a.j < r.X v) : HasDerivAt r.Φ (r.L v) v := by
  apply ((r.frame.dΦ h).comp v (r.dX hv)).congr_deriv
  unfold L
  ring

theorem gd (hv : v < 1) (h : a.j < r.X v) :
    HasDerivAt r.G ((a.lam (r.X v)-gamma a.P)*r.L v/r.α) v := by
  have hh := ((r.frame.dG r.reg.cubic h).sub ((r.frame.dΦ h).const_mul (gamma a.P))).div_const r.α
  have he : r.G =ᶠ[𝓝 v] (fun x => (a.G p x - gamma a.P*a.Φ p x)/r.α) ∘ r.X := by
    filter_upwards [(r.dX hv).continuousAt.eventually_const_lt h] with w hw
    rw [G,Function.comp_apply,r.frame.restored r.reg.cubic hw,add_sub_cancel_left]
  apply ((hh.comp v (r.dX hv)).congr_of_eventuallyEq he).congr_deriv
  unfold L
  ring

theorem L_cont (hv : v < 1) (h : a.j < r.X v) : ContinuousAt r.L v := by
  have hu := sub_pos.mpr hv
  have hx := (r.dX hv).continuousAt
  have ht := (r.frame.dK h).continuousAt.comp hx
  have hn := a.Npos h
  have hs := a.jPos.trans h
  unfold L Angular.L
  fun_prop (disch := positivity)

theorem fd (hv : v ∈ Ico (0:ℝ) 1) : HasDerivAt r.F (r.G v*r.L v) v := by
  have hc (x : ℝ) (hx : x < 1) (h : a.j < r.X x) : ContinuousAt (fun t => r.G t*r.L t) x :=
    (r.gd hx h).continuousAt.mul (r.L_cont hx h)
  have hh := r.high.trans_le (r.X_mem hv)
  have he : ∀ᶠ z in 𝓝 v, ContinuousAt (fun t => r.G t*r.L t) z :=
    ((eventually_lt_nhds hv.2).and ((r.dX hv.2).continuousAt.eventually_const_lt hh)).mono
      (fun _ h => hc _ h.1 h.2)
  obtain ⟨u,hu,ho,hm⟩ := mem_nhds_iff.mp he
  apply intervalIntegral.integral_hasDerivAt_right
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hv.1]
    intro x hx
    have hz := hx.2.trans_lt hv.2
    exact (hc x hz (r.high.trans_le (r.X_mem ⟨hx.1,hz⟩))).continuousWithinAt
  · have h' : ContinuousOn (fun t => r.G t*r.L t) u := by
      intro x hx
      have h₁ : ContinuousAt (fun t => r.G t*r.L t) x := hu hx
      exact h₁.continuousWithinAt
    exact h'.stronglyMeasurableAtFilter ho v hm
  · exact hc _ hv.2 hh

theorem tangent (hv : v ∈ Ico (0:ℝ) 1) : r.G 0+r.Φ 0 ≤ r.G v+r.Φ v := by
  have hd (x : ℝ) (hx : x ∈ Icc 0 v) :
      HasDerivAt (r.G+r.Φ) ((a.lam (r.X x)-a.lam r.z)*r.L x/r.α) x := by
    have hz := hx.2.trans_lt hv.2
    have hh := r.high.trans_le (r.X_mem ⟨hx.1,hz⟩)
    apply ((r.gd hz hh).add (r.hd hz hh)).congr_deriv
    have hp := r.αpos
    change _ = (a.lam (r.X x)-(gamma a.P-r.α))*r.L x/r.α
    field_simp
    ring
  have ht : MonotoneOn (r.G+r.Φ) (Icc 0 v) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun _ hx => (hd _ hx).continuousAt.continuousWithinAt)
    · exact fun _ hx => (hd _ (interior_subset hx)).differentiableAt.differentiableWithinAt
    intro x hx
    have hh := interior_subset hx
    have hz : x ∈ Ico (0:ℝ) 1 := ⟨hh.1,hh.2.trans_lt hv.2⟩
    rw [(hd _ hh).deriv]
    have hm := r.reg.minimum r.high r.station r.below (r.high.trans_le (r.X_mem hz))
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hm) (r.Lpos hz).le) r.αpos.le
  exact ht (left_mem_Icc.mpr hv.1) (right_mem_Icc.mpr hv.1) hv.1

def restoration {b : ℝ} (hb : b ∈ Ioo (0:ℝ) 1) (he : 0 < r.Φ b) : Restoration where
  b := b
  G := r.G
  Φ := r.Φ
  L := r.L
  F := r.F
  range := hb.1
  pos := fun _ hx => r.Gpos ⟨hx.1,hx.2.trans_lt hb.2⟩
  density := fun _ hx => (r.Lpos ⟨hx.1.le,hx.2.trans hb.2⟩).le
  height := fun _ hx => (r.hd (hx.2.trans_lt hb.2) (r.high.trans_le
    (r.X_mem ⟨hx.1,hx.2.trans_lt hb.2⟩))).continuousAt.continuousWithinAt
  hd := fun _ hx => r.hd (hx.2.trans hb.2) (r.high.trans_le (r.X_mem ⟨hx.1.le,hx.2.trans hb.2⟩))
  primitive := fun _ hx => (r.fd ⟨hx.1,hx.2.trans_lt hb.2⟩).continuousAt.continuousWithinAt
  eqArea := fun _ hx => r.fd ⟨hx.1.le,hx.2.trans hb.2⟩
  initial := by simp [F]
  last := he
  tangent := fun _ hx => r.tangent ⟨hx.1,hx.2.trans_lt hb.2⟩

theorem limit_y (hv : v ∈ Ico (0:ℝ) 1) :
    a.y (r.X v) = a.scale*r.z/(r.z+a.σ*(1-v)) := by
  have hx := sub_pos.mpr hv.2
  have hn := a.Npos (r.high.trans_le (r.X_mem hv))
  have hp : 0 < r.z+a.σ*(1-v) := by
    unfold X at hn
    field_simp at hn
    linarith only [hn]
  unfold Angular.y X
  field_simp

/-- A finite continuation with positive terminal height is enough
for the majorant. -/
theorem extend (hv : v ∈ Ico (0:ℝ) 1) : ∃ b ∈ Ioo v 1, 0 < r.Φ b := by
  let f := fun x : ℝ => a.scale*r.z/(r.z+a.σ*(1-x))
  have he : f 1 = a.scale := by simp [f,r.pos.ne']
  have hf : ContinuousAt f 1 := by
    have hz : r.z + a.σ*(1-1) ≠ 0 := by simpa using r.pos.ne'
    unfold f
    fun_prop
  have hm : ContinuousAt (fun x : ℝ => -a.σ*p.F (f x)) 1 := by
    have hp : 0 < f 1 := he.symm ▸ a.scale_pos
    exact continuousAt_const.mul ((p.F_deriv r.frame.regular hp).continuousAt.comp hf)
  have hp : 0 < -a.σ*p.F (f 1) := by rw [he]; exact r.frame.terminal r.reg
  have hu : ∀ᶠ x in 𝓝[<] (1:ℝ), 0 < -a.σ*p.F (f x) := nhdsWithin_le_nhds (hm.eventually_const_lt hp)
  obtain ⟨y,hy,hv'⟩ := (hu.and (Ioo_mem_nhdsLT hv.2)).exists
  refine ⟨y,hv',?_⟩
  rw [Φ,Angular.Φ,r.limit_y ⟨hv.1.trans hv'.1.le,hv'.2⟩]
  exact hy

def base (v : ℝ) := 1-a.σ*(v/(r.z+a.σ))

theorem H : r.chart.H = a.H := by change a.D+a.σ = _; unfold Angular.D; ring
theorem A : r.chart.A = a.H/(r.z+a.σ) := by rw [Restoration.Chart.A,r.H]; rfl

theorem base_pos (hv : v ∈ Ioo (0:ℝ) 1) : 0 < r.base v := r.chart.base_pos hv

theorem base_eq (hv : v ∈ Ioo (0:ℝ) 1) :
    r.X v+a.σ = (r.z+a.σ)*r.base v/(1-v) := by
  have ht := sub_pos.mpr hv.2
  have hn := a.Npos r.high
  unfold X base
  field_simp
  ring

theorem K_ratio (hv : v ∈ Ioo (0:ℝ) 1) :
    a.K₁ p (r.X v) = a.K₁ p r.z * r.base v^(a.σ*a.H) := by
  have ht := sub_pos.mpr hv.2
  have hn := a.Npos r.high
  have hb := r.base_pos hv
  have hy := a.ypos r.high
  have he : a.y (r.X v) = a.y r.z/r.base v := by
    unfold Angular.y
    rw [r.base_eq hv,X]
    field_simp
  have hk : p.k = -(a.σ*a.H) := by rw [DoubleParams.k,r.frame.q,Angular.Q]; ring
  unfold Angular.K₁ DoubleParams.S
  rw [he,Real.div_rpow hy.le hb.le,hk,Real.rpow_neg hb.le,div_inv_eq_mul]
  ring

theorem initial : r.L 0*(1+r.chart.r/r.chart.q)/r.chart.A ≤ r.G 0 := by
  have he := r.T_eq
  have hp := a.hPos
  have hb := r.reg.cubic
  have hz := r.pos
  have hc := (r.reg.bounds r.high r.station r.below).1
  have ht := sub_pos.mpr r.high
  have hu := r.chart.qmem.1
  have hn := a.Npos r.high
  have hk := a.Kpos p r.high
  have hq : r.chart.q = (r.z-a.j)/r.z := by change 1-a.j/r.z = _; field_simp
  have hr : r.chart.r = (r.z+a.σ)/a.depth r.z := rfl
  rw [L,G,r.X_zero,Angular.L,he,α,r.A,hr,hq]
  simp only [sub_zero,one_pow,div_one]
  field_simp
  linarith only [mul_lt_mul_of_pos_right (r.reg.T₁_pos r.high) (mul_pos hz hn)]

theorem G_ratio (hv : v ∈ Ioo (0:ℝ) 1) :
    r.G v/r.G 0 ≤ r.base v^(a.σ*a.H)*(1+r.chart.A*v/(1-v)) := by
  have hb := r.reg.cubic
  have hk := a.Kpos p r.high
  have ht := r.αpos
  have hu := r.Tpos
  have hi := sub_pos.mpr hv.2
  have hn := a.Npos r.high
  have hh := a.hPos
  have hp := r.base_pos hv
  have hg : r.G v/r.G 0 = r.base v^(a.σ*a.H)*(a.T (r.X v)/a.T r.z) := by
    rw [G,G,r.X_zero,r.K_ratio hv]
    field_simp
  rw [hg]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hp.le _)
  rw [div_le_iff₀ hu]
  refine (r.reg.T_bound r.high (r.X_mem (Ioo_subset_Ico_self hv))).2.trans ?_
  rw [r.T_eq,r.A,X]
  field_simp
  have hs := (r.reg.bounds r.high r.station r.below).1
  linarith only [mul_pos hh (mul_pos hv.1 (mul_pos (sub_pos.mpr r.high) hs))]

theorem L_ratio (hv : v ∈ Ioo (0:ℝ) 1) :
    r.chart.q*r.L v/r.L 0 = (1-v)*(r.chart.q*(1-v)+v)*r.base v^(a.σ*a.D) := by
  have he : a.σ*a.D = a.σ*a.H-1 := by unfold Angular.D; linear_combination -a.unit
  have ht := sub_pos.mpr hv.2
  have hn := a.Npos r.high
  have hz := r.pos
  have hh := sub_pos.mpr r.high
  have hk := a.Kpos p r.high
  have hp := r.base_pos hv
  have hq : r.chart.q = (r.z-a.j)/r.z := by change 1-a.j/r.z = _; field_simp
  rw [he,Real.rpow_sub hp,Real.rpow_one,hq,L,L,r.X_zero,Angular.L,Angular.L,r.K_ratio hv,r.base_eq hv,X]
  simp only [sub_zero,one_pow,div_one]
  field_simp
  ring

theorem bound {b : ℝ} (hb : b ∈ Ioo (0:ℝ) 1) (he : 0 < r.Φ b) : 2*r.F b < r.G 0^2 := by
  let t := r.restoration hb he
  have hm (x : ℝ) (hx : x ∈ Ioo 0 t.b) : x ∈ Ioo (0:ℝ) 1 := ⟨hx.1,hx.2.trans hb.2⟩
  have w := r.chart.tangent (p := t) hb.2.le (r.Lpos (by norm_num)) r.initial
    (by intro x hx; rw [r.H]; exact r.G_ratio (hm _ hx)) (fun _ hx => (r.L_ratio (hm _ hx)).le)
  exact w.bound

def ρ := gamma a.P/r.α

theorem fraction (h : a.lam r.z < 0) : r.ρ ∈ Ioo (0:ℝ) 1 :=
  ⟨div_pos r.reg.gamma_pos r.αpos,(div_lt_one r.αpos).mpr (sub_neg.mp h)⟩

theorem restored (hy : r.z ≤ y) :
    a.G p y = r.α*(r.G (r.v y)+r.ρ*r.Φ (r.v y)) := by
  have hp := r.αpos
  rw [r.frame.restored r.reg.cubic (r.high.trans_le hy),G,Φ,ρ,r.X_v hy]
  field_simp
  ring

def primitive (v : ℝ) := r.α*(r.F v + r.ρ*(r.Φ v^2-r.Φ 0^2)/2)

theorem area (hv : v ∈ Ico (0:ℝ) 1) :
    HasDerivAt r.primitive (a.G p (r.X v)*r.L v) v := by
  have hh := r.high.trans_le (r.X_mem hv)
  have hd := (((((r.hd hv.2 hh).pow 2).sub_const (r.Φ 0^2)).const_mul r.ρ).div_const 2)
  apply (((r.fd hv).add hd).const_mul r.α).congr_deriv
  have hp := r.αpos
  rw [r.frame.restored r.reg.cubic hh,G,Φ,ρ]
  field_simp
  ring

theorem v_deriv (hy : r.z ≤ y) : HasDerivAt r.v (r.z/y^2) y := by
  convert! ((hasDerivAt_const y r.z).div (hasDerivAt_id' y) (r.pos.trans_le hy).ne').const_sub 1 using 1
  ring

theorem primitive_deriv (hy : r.z ≤ y) :
    HasDerivAt (r.primitive ∘ r.v) (a.G p y*a.L p y) y := by
  apply ((r.area (r.v_mem hy)).comp y (r.v_deriv hy)).congr_deriv
  rw [L,r.X_v hy,Bottom.v,sub_sub_cancel]
  have hz := r.pos
  have hp := hz.trans_le hy
  field_simp

theorem v_zero : r.v r.z = 0 := by simp [Bottom.v,r.pos.ne']
theorem primitive_zero : r.primitive 0 = 0 := by simp [primitive,F]

/-- Positivity at the minimum, for any finite choice
of the interior turning position. -/
theorem test (hm : a.lam r.z < 0) (hy : r.z ≤ y) :
    0 < a.G p r.z^2+2*a.lam r.z*r.primitive (r.v y) := by
  have hv := r.v_mem hy
  obtain ⟨b,hb,he⟩ := r.extend hv
  have hb' : b ∈ Ioo (0:ℝ) 1 := ⟨hv.1.trans_lt hb.1,hb.2⟩
  let q := r.restoration hb' he
  have h := q.strict (r.bound hb' he) (r.fraction hm) ⟨hv.1,hb.1.le⟩
  have he' : a.lam r.z = -r.α*(1-r.ρ) := by
    have hp := r.αpos
    change gamma a.P-r.α = _
    unfold ρ
    field_simp
    ring
  rw [r.restored le_rfl,r.v_zero,he']
  change 0 < (r.α*(q.G 0+r.ρ*q.Φ 0))^2 + 2*(-r.α*(1-r.ρ))*(r.α*q.restored r.ρ (r.v y))
  linarith only [mul_lt_mul_of_pos_left h (sq_pos_of_pos r.αpos)]

end Bottom
end FourCycles.Jacobi
