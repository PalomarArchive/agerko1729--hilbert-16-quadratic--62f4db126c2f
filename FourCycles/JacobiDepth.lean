module

public import FourCycles.JacobiStage

@[expose] public section

/-!
# Interior deficit as a pole sum in the common ordinate

The smooth cubic and the three negative powers are kept
separate. At a negative stationary slope the cubic upper
tangent proves global minimality, even past the physical turn.
-/

noncomputable section
namespace FourCycles.Jacobi
open Set Filter
open scoped Topology

namespace Angular
variable (a : Angular)

def c₁ := a.m*(a.c+a.V*(a.H+a.m))/a.B
def c₂ := a.m^2*a.V*(a.j+a.H+a.m)/a.B
def c₃ := a.m^3*a.j*a.V/a.B

def R (s : ℝ) := a.c₁/s + a.c₂/s^2 + a.c₃/s^3
def R₁ (s : ℝ) := -(a.c₁/s^2+2*a.c₂/s^3+3*a.c₃/s^4)
def R₂ (s : ℝ) := 2*a.c₁/s^3+6*a.c₂/s^4+12*a.c₃/s^5
def R₃ (s : ℝ) := -(6*a.c₁/s^4+24*a.c₂/s^5+60*a.c₃/s^6)

def depth (z : ℝ) := a.D-a.j-z-a.R (z-a.j)
def lam (z : ℝ) := gamma a.P-a.B*z^2*a.depth z
def lam₁ (z : ℝ) := a.B*z*(z*(1+a.R₁ (z-a.j))-2*a.depth z)
def lam₂ (z : ℝ) := a.B*(4*z*(1+a.R₁ (z-a.j))-2*a.depth z+z^2*a.R₂ (z-a.j))
def lam₃ (z : ℝ) := a.B*(6*(1+a.R₁ (z-a.j))+6*z*a.R₂ (z-a.j)+z^2*a.R₃ (z-a.j))

variable {s z : ℝ}

theorem dR (hs : s ≠ 0) : HasDerivAt a.R (a.R₁ s) s := by
  have h := hasDerivAt_id' s
  convert! (((hasDerivAt_const _ a.c₁).div h hs).add
    ((hasDerivAt_const _ a.c₂).div (h.pow 2) (pow_ne_zero _ hs))).add
      ((hasDerivAt_const _ a.c₃).div (h.pow 3) (pow_ne_zero _ hs)) using 1
  simp only [R₁,Pi.pow_apply]
  field_simp
  ring

theorem dR₁ (hs : s ≠ 0) : HasDerivAt a.R₁ (a.R₂ s) s := by
  have h := hasDerivAt_id' s
  have h₁ := (hasDerivAt_const s a.c₁).div (h.pow 2) (pow_ne_zero _ hs)
  have h₂ := (hasDerivAt_const s (2*a.c₂)).div (h.pow 3) (pow_ne_zero _ hs)
  have h₃ := (hasDerivAt_const s (3*a.c₃)).div (h.pow 4) (pow_ne_zero _ hs)
  convert! ((h₁.add h₂).add h₃).neg using 1
  simp only [R₂,Pi.pow_apply]
  field_simp
  ring

theorem dR₂ (hs : s ≠ 0) : HasDerivAt a.R₂ (a.R₃ s) s := by
  have h := hasDerivAt_id' s
  have h₁ := (hasDerivAt_const s (2*a.c₁)).div (h.pow 3) (pow_ne_zero _ hs)
  have h₂ := (hasDerivAt_const s (6*a.c₂)).div (h.pow 4) (pow_ne_zero _ hs)
  have h₃ := (hasDerivAt_const s (12*a.c₃)).div (h.pow 5) (pow_ne_zero _ hs)
  convert! (h₁.add h₂).add h₃ using 1
  simp only [R₃,Pi.pow_apply]
  field_simp
  ring

theorem ddepth (hz : a.j < z) : HasDerivAt a.depth (-1-a.R₁ (z-a.j)) z := by
  have h := hasDerivAt_id' z
  convert! (h.const_sub (a.D-a.j)).sub ((a.dR (sub_pos.mpr hz).ne').comp z (h.sub_const a.j)) using 1
  ring

theorem dl (hz : a.j < z) : HasDerivAt a.lam (a.lam₁ z) z := by
  have h := hasDerivAt_id' z
  convert! ((((h.pow 2).const_mul a.B).mul (a.ddepth hz)).const_sub (gamma a.P)) using 1
  simp only [lam₁,Pi.pow_apply]
  ring

theorem dl₁ (hz : a.j < z) : HasDerivAt a.lam₁ (a.lam₂ z) z := by
  have h := hasDerivAt_id' z
  have hh := ((a.dR₁ (sub_pos.mpr hz).ne').comp z (h.sub_const a.j)).const_add 1
  convert! (h.const_mul a.B).mul ((h.mul hh).sub ((a.ddepth hz).const_mul 2)) using 1
  simp only [lam₂,Pi.mul_apply,Pi.sub_apply,Function.comp_apply]
  ring

theorem dl₂ (hz : a.j < z) : HasDerivAt a.lam₂ (a.lam₃ z) z := by
  have h := hasDerivAt_id' z
  have hh := ((a.dR₁ (sub_pos.mpr hz).ne').comp z (h.sub_const a.j)).const_add 1
  have hv := (a.dR₂ (sub_pos.mpr hz).ne').comp z (h.sub_const a.j)
  convert! (((((h.const_mul 4).mul hh).sub ((a.ddepth hz).const_mul 2)).add ((h.pow 2).mul hv)).const_mul a.B) using 1
  simp only [lam₃,Pi.pow_apply,Function.comp_apply]
  ring

theorem L_eq (hB : a.B ≠ 0) (hz : a.j < z) : a.slope (1-z/a.j) = a.lam z := by
  have hp := a.jPos
  have hs := sub_pos.mpr hz
  have hs' := (sub_neg.mpr hz).ne
  unfold slope loss Z N lam depth R c₁ c₂ c₃
  rw [show a.j*(1-z/a.j) = -(z-a.j) by field_simp; ring]
  field_simp
  ring

namespace Regular
variable {a} (g : a.Regular)
include g

theorem coeff_pos : 0 < a.c₁ ∧ 0 < a.c₂ ∧ 0 < a.c₃ := by
  have hm := a.mPos
  have hh := a.hPos
  have hj := a.jPos
  have hb := g.cubic
  have hv := g.pole
  have hc := g.c_pos
  unfold c₁ c₂ c₃
  exact ⟨by positivity,by positivity,by positivity⟩

theorem pole_signs (hs : 0 < s) : 0 < a.R s ∧ a.R₁ s < 0 ∧ 0 < a.R₂ s ∧ a.R s < -s*a.R₁ s := by
  obtain ⟨h₁,h₂,h₃⟩ := g.coeff_pos
  unfold R R₁ R₂
  refine ⟨by positivity,neg_neg_of_pos (by positivity),by positivity,?_⟩
  field_simp
  linarith only [mul_pos hs h₂,h₃]

theorem gamma_pos : 0 < gamma a.P := by
  have hp : 1 < a.P := by
    rcases a.sign with h|h
    · linarith only [h,a.h,a.hPos]
    · linarith only [h,a.h,(g.upper h).1]
  unfold gamma
  field_simp
  nlinarith only [hp]

theorem range : (a.σ=1 ∧ 0 < a.D) ∨ (a.σ = -1 ∧ 4 < a.D ∧ 3/2 < a.j) := by
  rcases g.domain.side with ⟨h,h',_⟩|⟨h,h',_⟩
  · exact Or.inl ⟨h,h'⟩
  right
  have hh := g.upper_floor h
  have hm : 1/2 < a.P/(a.H+3) := (lt_div_iff₀ (by linarith only [a.hPos])).mpr
    (by linarith only [a.h,h,(g.upper h).1])
  exact ⟨h,h',by linarith only [hm,hh,h,a.mEq]⟩

theorem tangent {t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    a.R t+(s-t)*a.R₁ t ≤ a.R s := by
  have h : a.R s-(a.R t+(s-t)*a.R₁ t) = (s-t)^2*
      (a.c₁/(s*t^2)+a.c₂*(2*s+t)/(s^2*t^3)+a.c₃*(3*s^2+2*s*t+t^2)/(s^3*t^4)) := by
    unfold R R₁
    field_simp
    ring
  obtain ⟨h₁,h₂,h₃⟩ := g.coeff_pos
  rw [←sub_nonneg,h]
  positivity

theorem depth_tangent {y : ℝ} (hz : a.j < z) (hy : a.j < y) :
    a.depth y ≤ a.depth z-(y-z)*(1+a.R₁ (z-a.j)) := by
  unfold depth
  linarith only [g.tangent (sub_pos.mpr hy) (sub_pos.mpr hz)]

theorem stationary (hz : a.j < z) (h₀ : a.lam₁ z = 0) :
    z*(1+a.R₁ (z-a.j)) = 2*a.depth z :=
  sub_eq_zero.mp ((mul_eq_zero.mp h₀).resolve_left (mul_pos g.cubic (a.jPos.trans hz)).ne')

theorem bounds (hz : a.j < z) (h₀ : a.lam₁ z = 0) (hl : a.lam z < gamma a.P) :
    0 < a.depth z ∧ a.depth z < z/2 ∧ a.D < 5*z/2 := by
  have hp := a.jPos.trans hz
  have he := g.stationary hz h₀
  have hn := g.pole_signs (sub_pos.mpr hz)
  change gamma a.P-a.B*z^2*a.depth z < gamma a.P at hl
  have ht : 0 < a.depth z := pos_of_mul_pos_right (by linarith only [hl])
    (mul_nonneg g.cubic.le (sq_nonneg z))
  have hv : 0 < 1+a.R₁ (z-a.j) := pos_of_mul_pos_right (by rw [he]; positivity) hp.le
  have hh : a.depth z < z/2 := by linarith only [he,mul_neg_of_pos_of_neg hp hn.2.1]
  refine ⟨ht,hh,?_⟩
  unfold depth at hh
  linarith only [hh,hn.2.2.2,mul_pos (sub_pos.mpr hz) hv]

def chart (hz : a.j < z) (h₀ : a.lam₁ z = 0) (hl : a.lam z < gamma a.P) : Restoration.Chart :=
  let h := g.bounds hz h₀ hl
  ⟨a.σ,a.D,z,a.j,a.depth z,g.range,a.jPos,hz,h.1,h.2.1,h.2.2⟩

theorem minimum {y : ℝ} (hz : a.j < z) (h₀ : a.lam₁ z = 0)
    (hl : a.lam z < gamma a.P) (hy : a.j < y) : a.lam z ≤ a.lam y := by
  have hp := a.jPos.trans hz
  have hp' := a.jPos.trans hy
  have hc := (g.bounds hz h₀ hl).1
  have he := g.stationary hz h₀
  have hh : z*a.depth y ≤ (3*z-2*y)*a.depth z := by
    linarith only [mul_le_mul_of_nonneg_left (g.depth_tangent hz hy) hp.le,
      congrArg (fun x => (y-z)*x) he]
  have ht : y^2*a.depth y ≤ z^2*a.depth z := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg y),
      show 0 ≤ (z+2*y)*(z-y)^2*a.depth z by positivity]
  unfold lam
  linarith only [mul_le_mul_of_nonneg_left ht g.cubic.le]

end Regular
end Angular

namespace Angular
variable (a : Angular) {z : ℝ}

def wZ (z : ℝ) := 1-z/a.j
def y (z : ℝ) := a.scale*z/(z+a.σ)
def G (p : DoubleParams) (z : ℝ) := a.σ*p.D (a.y z)
def K₁ (p : DoubleParams) (z : ℝ) := p.S (a.y z)/a.m
def L (p : DoubleParams) (z : ℝ) := (z-a.j)*a.K₁ p z/((z+a.σ)*z^3)
def Φ (p : DoubleParams) (z : ℝ) := -a.σ*p.F (a.y z)
def T (z : ℝ) := z+a.σ-a.m*a.S/a.B - a.m*a.V*(z+a.σ)/(a.B*(z-a.j))
def T₁ (z : ℝ) := 1+a.m^2*a.V/(a.B*(z-a.j)^2)

theorem Z_wZ (z : ℝ) : a.Z (a.wZ z) = z := by rw [Z,wZ,sub_sub_cancel,mul_div_cancel₀ _ a.jPos.ne']
theorem wZ_Z (w : ℝ) : a.wZ (a.Z w) = w := by rw [wZ,Z,mul_div_cancel_left₀ _ a.jPos.ne',sub_sub_cancel]
theorem N_wZ (z : ℝ) : a.N (a.wZ z) = z+a.σ := by rw [offset,Z_wZ]
theorem y_wZ (z : ℝ) : a.ordinate (a.wZ z) = a.y z := by rw [ordinate,Z_wZ,N_wZ]; rfl
theorem zw (z : ℝ) : a.j*a.wZ z = -(z-a.j) := by unfold wZ; have := a.jPos; field_simp; ring

theorem Npos (hz : a.j < z) : 0 < z+a.σ := by linarith only [a.mPos,a.mEq,hz]
theorem w_neg (hz : a.j < z) : a.wZ z < 0 := by rw [wZ,sub_neg,one_lt_div a.jPos]; exact hz
theorem ypos (hz : a.j < z) : 0 < a.y z := div_pos (mul_pos a.scale_pos (a.jPos.trans hz)) (a.Npos hz)
theorem Kpos (p : DoubleParams) (hz : a.j < z) : 0 < a.K₁ p z := div_pos (p.S_pos (a.ypos hz)) a.mPos
theorem Lpos (p : DoubleParams) (hz : a.j < z) : 0 < a.L p z :=
  div_pos (mul_pos (sub_pos.mpr hz) (a.Kpos p hz)) (mul_pos (a.Npos hz) (pow_pos (a.jPos.trans hz) _))

theorem dy (hz : a.j < z) : HasDerivAt a.y (a.scale*a.σ/(z+a.σ)^2) z := by
  have h := hasDerivAt_id' z
  apply ((h.const_mul a.scale).div (h.add_const a.σ) (a.Npos hz).ne').congr_deriv
  ring

theorem dT (hB : 0 < a.B) (hz : a.j < z) : HasDerivAt a.T (a.T₁ z) z := by
  have h := hasDerivAt_id' z
  have hs := sub_pos.mpr hz
  have he := h.add_const a.σ
  have hh := (he.const_mul (a.m*a.V)).div ((h.sub_const a.j).const_mul a.B) (by positivity)
  apply ((he.sub_const (a.m*a.S/a.B)).sub hh).congr_deriv
  unfold T₁
  field_simp
  rw [a.mEq]
  ring

theorem densityZ (p : DoubleParams) (hz : a.j < z) : a.density p (a.wZ z) = -z*a.L p z := by
  have hm := a.mPos
  have hj := a.jPos
  have hn := a.Npos hz
  have hp := hj.trans hz
  rw [density,N_wZ,y_wZ,wZ,sub_sub_cancel,L,K₁]
  field_simp
  ring

end Angular

namespace Frame

variable {a : Angular} {p : DoubleParams} (f : Frame a p) {z : ℝ}
include f

theorem away (hz : a.j < z) : a.y z ≠ 1 ∧ a.y z ≠ p.K := by
  have he := f.damping ((a.N_wZ z).symm ▸ (a.Npos hz).ne')
  rw [a.y_wZ,a.N_wZ] at he
  have h₁ := a.scale_pos
  have h₂ := a.mPos
  have h₃ := a.jPos
  have h₄ := a.Npos hz
  have h₅ := (a.w_neg hz).ne
  apply p.away
  rw [he]
  positivity

theorem dK (hz : a.j < z) :
    HasDerivAt (a.K₁ p) (-a.H/(z*(z+a.σ))*a.K₁ p z) z := by
  have hm := a.mPos
  have hs := a.scale_pos
  have hn := a.Npos hz
  have hp := a.jPos.trans hz
  apply (((p.S_deriv (a.ypos hz)).comp z (a.dy hz)).div_const a.m).congr_deriv
  rw [Angular.K₁,DoubleParams.k,f.q,Angular.Q]
  generalize p.S (a.y z) = u
  unfold Angular.y
  field_simp
  linear_combination -a.H*u*a.unit

theorem heightZ (hz : a.j < z) :
    -a.σ*(p.Fd (a.y z)*(a.scale*a.σ/(z+a.σ)^2)) = a.L p z := by
  have hn : 0 < a.N (a.wZ z) := (a.N_wZ z).symm ▸ a.Npos hz
  have he := f.density ((a.w_neg hz).trans zero_lt_one) hn
  rw [a.y_wZ,a.N_wZ,a.densityZ p hz] at he
  generalize p.Fd (a.y z) = u at he ⊢
  have hh := a.Npos hz
  have hj := a.jPos.trans hz
  unfold Angular.y at he
  field_simp at he ⊢
  rw [a.unit]
  linarith only [he]

theorem dΦ (hz : a.j < z) : HasDerivAt (a.Φ p) (a.L p z) z :=
  ((((p.F_deriv f.regular (a.ypos hz)).comp z (a.dy hz)).const_mul (-a.σ)).congr_deriv (f.heightZ hz))

theorem dG (hB : 0 < a.B) (hz : a.j < z) : HasDerivAt (a.G p) (a.lam z*a.L p z) z := by
  have hl := f.slope (a.w_neg hz).ne ((a.N_wZ z).symm ▸ (a.Npos hz).ne')
  rw [a.y_wZ,Angular.wZ,a.L_eq hB.ne' hz] at hl
  obtain ⟨h₁,h₂⟩ := f.away hz
  apply (((p.D_deriv f.regular (a.ypos hz) h₁ h₂).comp z (a.dy hz)).const_mul a.σ).congr_deriv
  rw [hl,←f.heightZ hz]
  ring

theorem restored (hB : 0 < a.B) (hz : a.j < z) :
    a.G p z = gamma a.P*a.Φ p z+a.B*a.K₁ p z*a.T z := by
  have hh := a.hPos
  have hm := a.mPos
  have hj := a.jPos
  have hv := a.Npos hz
  have h' := sub_pos.mpr hz
  have hn : 0 < a.N (a.wZ z) := (a.N_wZ z).symm ▸ hv
  have hw := (a.w_neg hz).ne
  obtain ⟨h₁,h₂⟩ := f.away hz
  unfold Angular.G Angular.Φ Angular.K₁ Angular.T
  rw [p.D_eq f.regular (a.ypos hz).ne' h₁ h₂,f.L,f.gamma_eq,DoubleParams.k,f.q,Angular.Q]
  rw [show 1-(1+a.σ*a.H) = -a.σ*a.H by ring]
  generalize p.F (a.y z) = t
  generalize p.S (a.y z) = u
  have hs : a.wZ z = -(z-a.j)/a.j := (eq_div_iff hj.ne').mpr (by rw [mul_comm,a.zw])
  rcases a.sign with hr|hr
  · obtain ⟨ha,hb⟩ := f.lower_row hr hn.ne'
    rw [a.y_wZ,a.N_wZ,hs] at ha
    rw [a.y_wZ,a.N_wZ] at hb
    rw [ha,hb,hr]
    rw [hr] at hv
    field_simp
    rw [(f.lower hr).2.1,(f.lower hr).2.2]
    ring
  · obtain ⟨ha,hb⟩ := f.upper_row hr hn.ne'
    rw [a.y_wZ,a.N_wZ] at ha
    rw [a.y_wZ,a.N_wZ,hs] at hb
    rw [ha,hb,hr]
    rw [hr] at hv
    field_simp
    rw [(f.upper hr).2.1,(f.upper hr).2.2]
    ring

theorem terminal (g : a.Regular) : 0 < -a.σ*p.F a.scale := by
  have hk := a.scale_pos
  have hv := p.S_pos hk
  have hh := g.H
  have hj := a.jPos
  have hm := a.mPos
  have hu := a.hPos
  unfold DoubleParams.F
  rw [DoubleParams.k,f.q,Angular.Q]
  rcases a.sign with h|h
  · rw [h,one_mul,neg_one_mul,neg_pos]
    apply mul_neg_of_pos_of_neg hv
    rw [Angular.scale,ite_eq_left h,(f.lower h).1]
    have he : a.m = a.j+1 := by rw [a.mEq,h]
    rw [show 1-(1+a.H) = -a.H by ring]
    field_simp
    rw [he]
    linarith only [hj,hu]
  · rw [h,neg_one_mul,neg_neg,one_mul]
    have hp := (g.upper h).1
    apply mul_pos hv
    have h₁ := sub_pos.mpr (show 1 < a.H by linarith)
    have h₂ := sub_pos.mpr (show 2 < a.H by linarith)
    rw [Angular.scale,ite_eq_right (by linarith only [h]),(f.upper h).1,
      show 1+ -a.H = -(a.H-1) by ring,
      show 1- -(a.H-1) = a.H by ring,show 1+ -(a.H-1) = -(a.H-2) by ring]
    field_simp
    rw [show a.j = a.m+1 by linarith only [h,a.mEq]]
    linarith only [hu,hm]

end Frame

namespace Band
variable {a : Angular} {p : DoubleParams} {s : Response.Side p.chart} {B : ℝ}
  (q : Band a s (-1) B) (g : a.Regular) {y : ℝ}

def z := a.Z ∘ q.w

theorem w_in (hy : y ∈ Ioo 0 (q.ω B)) : q.w y < 0 := by
  rw [w,neg_one_mul]
  exact neg_neg_of_pos (q.rev.interior hy).1

theorem z_in (hy : y ∈ Ioo 0 (q.ω B)) : a.j < q.z y := by
  have h := mul_neg_of_pos_of_neg a.jPos (q.w_in hy)
  unfold z Function.comp Angular.Z
  linarith only [h]

theorem wz (y : ℝ) : a.wZ (q.z y) = q.w y := a.wZ_Z _

theorem z_deriv (hy : y ∈ Ioo 0 (q.ω B)) :
    HasDerivAt q.z (a.L p (q.z y))⁻¹ y := by
  have hz := q.z_in hy
  have hp := a.Lpos p hz
  have hh := a.jPos.trans hz
  have he : q.A y = -q.z y*a.L p (q.z y) := by rw [A,←q.wz,a.densityZ p hz]
  apply (((q.wd hy).const_sub 1).const_mul a.j).congr_deriv
  rw [he]
  field_simp
  rfl

theorem z_mono : StrictMonoOn q.z (Ioo 0 (q.ω B)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun _ hy => (q.z_deriv hy).continuousAt.continuousWithinAt)
  rw [interior_Ioo]
  intro y hy
  rw [(q.z_deriv hy).deriv]
  exact inv_pos.mpr (a.Lpos p (q.z_in hy))

theorem W_eq (y : ℝ) : q.W y = a.G p (q.z y) := by
  rw [W,Angular.G,←a.y_wZ,q.wz]

include g in
theorem l_eq (hy : y ∈ Ioo 0 (q.ω B)) : q.l y = a.lam (q.z y) := by
  rw [l,←q.wz]
  exact a.L_eq g.cubic.ne' (q.z_in hy)

include g in
theorem ld (hy : y ∈ Ioo 0 (q.ω B)) :
    HasDerivAt q.l (a.lam₁ (q.z y)/a.L p (q.z y)) y := by
  rw [div_eq_mul_inv]
  apply ((a.dl (q.z_in hy)).comp y (q.z_deriv hy)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
  exact q.l_eq g hz

theorem z_smooth (n : ℕ) (hy : y ∈ Ioo 0 (q.ω B)) : ContDiffAt ℝ n q.z y := by
  induction n with
  | zero =>
    exact contDiffAt_zero.mpr ⟨_,isOpen_Ioo.mem_nhds hy,fun _ hx => (q.z_deriv hx).continuousAt.continuousWithinAt⟩
  | succ n ih =>
    rw [Nat.cast_succ,contDiffAt_succ_iff_hasFDerivAt]
    let u := fun x => (a.L p (q.z x))⁻¹
    have hz := q.z_in hy
    have hh := a.ypos hz
    have hm := a.mPos
    have hn := a.Npos hz
    have hi := a.jPos.trans hz
    have hp : ContDiffAt ℝ n a.y (q.z y) := by unfold Angular.y; fun_prop (disch := positivity)
    have hS : ContDiffAt ℝ n (a.K₁ p) (q.z y) := (hp.rpow_const_of_ne hh.ne').div_const _
    have hL : ContDiffAt ℝ n (a.L p) (q.z y) := by unfold Angular.L; fun_prop (disch := positivity)
    have hc : ContDiffAt ℝ n u y := (hL.comp y ih).inv (a.Lpos p hz).ne'
    refine ⟨fun x => u x • ContinuousLinearMap.id ℝ ℝ,⟨_,isOpen_Ioo.mem_nhds hy,?_⟩,hc.smul contDiffAt_const⟩
    intro x hx
    convert! (q.z_deriv hx).hasFDerivAt using 1
    ext
    simp [u,smul_eq_mul,mul_comm]

include g in
theorem smooth (n : ℕ) (hy : y ∈ Ioo 0 (q.ω B)) : ContDiffAt ℝ n q.l y := by
  have hs := sub_pos.mpr (q.z_in hy)
  have hc : ContDiffAt ℝ n a.lam (q.z y) := by
    unfold Angular.lam Angular.depth Angular.R
    fun_prop (disch := positivity)
  apply (hc.comp y (q.z_smooth n hy)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
  exact q.l_eq g hz

end Band

end FourCycles.Jacobi
