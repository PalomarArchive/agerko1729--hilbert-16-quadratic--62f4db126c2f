module

public import FourCycles.JacobiLowerChart
public import FourCycles.JacobiPreReference

@[expose] public section

/-!
# The three lower parameter ranges below reference

The homogeneous parametrization includes the shared faces.
The small range uses the strict clip inequality.
-/

noncomputable section
namespace FourCycles.Jacobi.Inner
open Set

namespace Chart
variable (t : Chart ℝ)

structure Fit (Z q τ v : ℝ) : Prop extends t.Bounds where
  pos : t.z=Z
  weight : t.v=v
  ratio : t.b=t.a*q
  W : t.W*τ=3*(1+v)
  J : t.J=t.D*Z*(1-q)
  delta : 2*t.d=t.D*Z*(1-τ)
  R : t.R*(1+v)=t.D*Z*q*τ*v
  L : t.L=t.b*max 0 (4-3/q)

end Chart

variable {z q τ v : ℝ} (hz : 0 < z) (hq : q ∈ Ioo 0 1) (ht : τ ∈ Ioo 0 1) (hv : 0 < v)
include hz hq ht hv

theorem fit_small (hl : q*(3+5*v) ≤ 1+v)
    (hclip : τ*(1+v-2*q*v)<3*q*(1+v)) :
    ∃ t : Chart ℝ, t.Fit z q τ v := by
  let x := (1+v)/q-3-5*v
  let y := 3*(1+v)/τ-3*(1+v)-x
  have hp := hq.1
  have hu := ht.1
  have hx : 0 ≤ x := by unfold x; field_simp; linarith only [hl]
  have hy : 0 ≤ y := by unfold y x; field_simp; linarith only [hclip]
  let b := 1+v
  let a := 3*b+2*v+x
  let T := 3*b+x+y
  have hb : 0 < b := by unfold b; positivity
  have ha : 0 < a := by unfold a; positivity
  have he : 0 < T := by unfold T; positivity
  have hi : 3*b ≤ a := by unfold a; linarith only [hv,hx]
  have hr : b=a*q := by unfold a b x; field_simp; ring
  have hT : T*τ=3*b := by unfold T y b; field_simp; ring
  have hU : 0 < a-b := by linarith only [hi,hb]
  have hV : 0 < 3*a-b := by linarith only [hi,hb]
  have hL : 4-3/q ≤ 0 := by
    apply nonpos_of_mul_nonpos_left _ hb
    rw [hr,sub_mul,div_mul_eq_mul_div,mul_div_assoc,mul_div_cancel_right₀ _ hp.ne']
    linarith only [hi,hr,hb]
  let t := chart .small z x y v
  have heq : t=⟨z,v,b,a,2*a*T,2*z*T*(a-b),2*z*(3*b)*v,z*a*(T-3*b),T,
    5*(1+z)*a*(a-b)-z*b*(3*a-b),5*(1+z)*a*(3*a-b),0⟩ := rfl
  have hc : t.Bounds := by
    have hs := positive .small hz hx hy hv.le
    change Tests (values t) at hs
    rw [heq] at hs ⊢
    refine ⟨ha,hb,by positivity,hU,?_,?_,hz,?_,hs⟩
    · have hu : 0 < 5*a*(a-b)-b*(3*a-b) := by
        linarith only [mul_le_mul_of_nonneg_left hi ha.le,sq_nonneg b,mul_pos ha hb]
      linarith only [mul_pos hz hu,mul_pos ha hU]
    · linarith only [mul_pos (mul_pos hz hb) hV,mul_pos (add_pos zero_lt_one hz) (sq_pos_of_pos ha)]
    · have hh : 0 ≤ T-3*b := by unfold T; linarith only [hx,hy]
      dsimp [Chart.h,Chart.n]
      positivity
  refine ⟨t,⟨hc,rfl,rfl,hr,hT,?_,?_,?_,?_⟩⟩
  · change 2*z*T*(a-b)=2*a*T*z*(1-q)
    rw [hr]
    ring
  · change 2*(z*a*(T-3*b))=2*a*T*z*(1-τ)
    rw [←hT]
    ring
  · change 2*z*(3*b)*v*b=2*a*T*z*q*τ*v
    rw [←hT,hr]
    ring
  · rw [max_eq_left hL,mul_zero]
    rfl

theorem fit_standard {a b A B L T : ℝ} (hb : 0 < b) (ha : 0 < a)
    (hA : 0 < A) (hB : A < B) (hL : L=b*max 0 (4-3/q)) (hr : b=a*q)
    (hT : T*τ=1)
    (hs : Tests (values (⟨z,v,b,a,2*a*T*(1+v),2*z*T*(1+v)*(a-b),2*z*b*v,
      z*a*(1+v)*(T-1),3*T*(1+v),A,B,L⟩ : Chart ℝ))) :
    ∃ t : Chart ℝ, t.Fit z q τ v := by
  have he : 0 < T := pos_of_mul_pos_left (hT.symm ▸ zero_lt_one) ht.1.le
  have hj : 0 < a-b := by linarith only [hr,mul_lt_mul_of_pos_left hq.2 ha]
  have hu : 0 ≤ T-1 := by linarith only [hT,mul_lt_mul_of_pos_left ht.2 he]
  let t : Chart ℝ := ⟨z,v,b,a,2*a*T*(1+v),2*z*T*(1+v)*(a-b),2*z*b*v,
    z*a*(1+v)*(T-1),3*T*(1+v),A,B,L⟩
  have hc : t.Bounds := ⟨ha,hb,by dsimp [t]; positivity,hj,hA,hB,hz,
    by dsimp [t,Chart.h,Chart.n]; positivity,hs⟩
  refine ⟨t,⟨hc,rfl,rfl,hr,?_,?_,?_,?_,hL⟩⟩
  · change 3*T*(1+v)*τ=_
    linear_combination 3*(1+v)*hT
  · dsimp only [t]
    rw [hr]
    ring
  · dsimp only [t]
    linear_combination 2*z*a*(1+v)*hT
  · dsimp only [t]
    rw [hr]
    linear_combination -2*z*a*q*v*(1+v)*hT

theorem fit (hclip : τ*(1+v-2*q*v)<3*q*(1+v)) :
    ∃ t : Chart ℝ, t.Fit z q τ v := by
  rcases le_or_gt (q*(3+5*v)) (1+v) with hh|hh
  · exact fit_small hz hq ht hv hh hclip
  have hp := hq.1
  have hτ := ht.1
  let y := 1/τ-1
  have hy : 0 ≤ y := by unfold y; field_simp; linarith only [ht.2]
  have hT : (1+y)*τ=1 := by unfold y; field_simp; ring
  have huv : 1+y-1=y := by ring
  rcases lt_or_ge (4*q) 3 with hl|hl
  · let V := 3*(1+v)+2*v
    let x := 4*(V*q-(1+v))/(V*(3-4*q))
    have hv' : 0 < V := by unfold V; positivity
    have hr : 0 < 3-4*q := sub_pos.mpr hl
    have hx : 0 ≤ x := by
      have he : 0 < V*q-(1+v) := by unfold V; linarith only [hh]
      unfold x
      positivity
    have hq' : 4*(1+v)+3*V*x=4*V*(1+x)*q := by unfold x; field_simp; ring
    have hL : max 0 (4-3/q)=0 := max_eq_left (by field_simp; linarith only [hl])
    apply fit_standard hz hq ht hv (A := 15*(1+z)-4*z) (B := 60*(1+z)) (L := 0)
      (by positivity) (by positivity) (by linarith only [hz]) (by linarith only [hz])
      (by rw [hL,mul_zero]) hq' hT
    rw [huv]
    exact positive .middle hz hx hy hv.le
  · let x := (4*q-3)/(4*(1-q))
    have hr := sub_pos.mpr hq.2
    have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr hl) (mul_nonneg (by norm_num) hr.le)
    have hq' : 3+4*x=4*(1+x)*q := by unfold x; field_simp; ring
    have hL : max 0 (4-3/q)=4-3/q := max_eq_right (by field_simp; linarith only [hl])
    have he : 4*(3+4*x)-3*(4*(1+x))=(3+4*x)*max 0 (4-3/q) := by rw [hL,hq']; field_simp
    apply fit_standard hz hq ht hv (A := 1) (B := 4) (by positivity) (by positivity)
      (by norm_num) (by norm_num) he hq' hT
    rw [huv]
    exact positive .large hz hx hy hv.le

end FourCycles.Jacobi.Inner
