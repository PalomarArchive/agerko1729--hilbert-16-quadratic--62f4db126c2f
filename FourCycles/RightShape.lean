module

public import FourCycles.RightMap
public import FourCycles.LeftAnalytic

@[expose] public section

/-!
# The right slope and its critical points (§7.2)

The position derivative is strictly negative between B and the
threshold 2C / (3+C) if this interval is nonempty. At every
later stationary point it crosses upwards. This locates the
minimum without taking logarithms of the slope itself.
-/

namespace FourCycles.Source.Right
open Set Filter
open scoped Topology
noncomputable section

structure Shape where
  m : ℝ
  A : ℝ
  B : ℝ
  C : ℝ
  bounds : Range m A B C

namespace Shape
variable (a : Shape) {x : ℝ}

def k := a.m+1
def l (x : ℝ) := x-a.A
def w (_ : Shape) (x : ℝ) := 1+x
def cut := 2*a.C/(3+a.C)
def M (x : ℝ) := x^2*(x-a.B)*(x-a.C)/(a.l x*(a.w x)^3)
def N (x : ℝ) := x^2*(x+a.m*a.A)/((a.l x)^3*a.w x)
def data (x : ℝ) := jet a.m 1 a.A 1 a.B 1 a.C 1 x 1
def part (x : ℝ) := cluster a.m 1 a.A 1 a.B 1 a.C 1 x 1 (a.data x)
def Z (x : ℝ) := (a.data x).Z
def J (x : ℝ) := (a.data x).J
def Md (x : ℝ) := x*a.Z x/((a.l x)^2*(a.w x)^4)
def Nd (x : ℝ) := -x*a.J x/((a.l x)^4*(a.w x)^2)
def R (x : ℝ) := (a.l x/a.w x)^2*(a.Z x/a.J x)
def slope (e x : ℝ) := a.M x+e*a.N x
def sd (e x : ℝ) := a.Md x+e*a.Nd x

theorem k_pos : 0 < a.k := by unfold k; linarith only [a.bounds.lower]
theorem l_pos (hx : a.A < x) : 0 < a.l x := sub_pos.mpr hx
theorem w_pos (hx : a.A < x) : 0 < a.w x := by unfold w; linarith only [hx,a.bounds.pos]
theorem J_pos (hx : a.A < x) : 0 < a.J x := by
  have ha := a.bounds.pos
  have hm := a.bounds.lower
  have hu := ha.trans hx
  unfold J data jet; dsimp only; positivity
theorem N_pos (hx : a.A < x) : 0 < a.N x := by
  have ha := a.bounds.pos
  have hm := a.bounds.lower
  have hu := ha.trans hx
  have hl := a.l_pos hx
  have hw := a.w_pos hx
  unfold N; positivity
theorem Nd_neg (hx : a.A < x) : a.Nd x < 0 := by
  have hl := a.l_pos hx
  have hw := a.w_pos hx
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos (a.bounds.pos.trans hx))
    (a.J_pos hx)) (by positivity)

theorem l_deriv (x : ℝ) : HasDerivAt a.l 1 x := (hasDerivAt_id x).sub_const _
theorem w_deriv (x : ℝ) : HasDerivAt a.w 1 x := (hasDerivAt_id x).const_add _

theorem M_deriv (hx : a.A < x) : HasDerivAt a.M (a.Md x) x := by
  have h := hasDerivAt_id x
  have hl := a.l_pos hx
  have hw := a.w_pos hx
  have hn := ((h.pow 2).mul (h.sub_const a.B)).mul (h.sub_const a.C)
  have hd := (a.l_deriv x).mul ((a.w_deriv x).pow 3)
  convert! hn.div hd (show a.l x*(a.w x)^3 ≠ 0 by positivity) using 1
  simp only [Md,id_eq,Nat.cast_ofNat,Nat.reduceSub,Pi.mul_apply,Pi.pow_apply]
  field_simp
  unfold Z data jet l w
  dsimp only; ring

theorem N_deriv (hx : a.A < x) : HasDerivAt a.N (a.Nd x) x := by
  have h := hasDerivAt_id x
  have hl := a.l_pos hx
  have hw := a.w_pos hx
  have hn := (h.pow 2).mul (h.add_const (a.m*a.A))
  have hd := ((a.l_deriv x).pow 3).mul (a.w_deriv x)
  convert! hn.div hd (show (a.l x)^3*a.w x ≠ 0 by positivity) using 1
  simp only [Nd,id_eq,Nat.cast_ofNat,Nat.reduceSub,Pi.mul_apply,Pi.pow_apply]
  field_simp
  unfold J data jet l w
  dsimp only; ring

theorem slope_deriv (e : ℝ) (hx : a.A < x) : HasDerivAt (a.slope e) (a.sd e x) x :=
  (a.M_deriv hx).add ((a.N_deriv hx).const_mul e)

theorem sd_eq (e : ℝ) (hx : a.A < x) : a.sd e x= -a.Nd x*(a.R x-e) := by
  have hl := a.l_pos hx
  have hw := a.w_pos hx
  have hj := a.J_pos hx
  unfold sd Md Nd R; field_simp; ring

private theorem cubic_deriv (a b c d x : ℝ) :
    HasDerivAt (fun x => a*x^3+b*x^2+c*x+d) (3*a*x^2+2*b*x+c) x := by
  have h := hasDerivAt_id x
  convert! ((((h.pow 3).const_mul a).add ((h.pow 2).const_mul b)).add (h.const_mul c)).add_const d using 1
  simp only [id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one]; ring

theorem Z_deriv (x : ℝ) : HasDerivAt a.Z (a.data x).Z₁ x := by
  have he := cubic_deriv (a.B+a.C+3-a.A) (-2*(2*a.A+a.B*a.C+a.B+a.C))
    (a.A*a.B*a.C+3*a.A*a.B+3*a.A*a.C+a.B*a.C) (-2*a.A*a.B*a.C) x
  convert! he using 1
  · funext t; unfold Z data jet; dsimp only; ring
  unfold data jet; dsimp only; ring

theorem J_deriv (x : ℝ) : HasDerivAt a.J (a.data x).J₁ x := by
  have he := cubic_deriv 1 (2*a.A*(a.m+1)) (a.A*(a.A*a.m+a.m+3)) (2*a.A^2*a.m) x
  convert! he using 1
  · funext t; unfold J data jet; dsimp only; ring
  unfold data jet; dsimp only; ring

theorem Z_early (hx : a.B < x) (hcut : x ≤ a.cut) : a.Z x < 0 := by
  have hc := a.bounds.C_pos
  have hb := a.bounds.B_pos
  have hx' := hb.trans hx
  have he : x*(3+a.C) ≤ 2*a.C := (le_div_iff₀ (by positivity)).mp hcut
  have hxc : x < a.C := by linarith only [he,mul_pos hc hx',hc]
  have ha := a.bounds.slope
  have hax := ha.trans hx
  rw [show a.Z x=(x-a.B)*(x-a.A)*(x*(3+a.C)-2*a.C) - x*(a.B-a.A)*(a.C-x)*(1+x) by
    unfold Z data jet; dsimp only; ring]
  exact sub_neg.mpr ((mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr he)).trans_lt (by positivity))

theorem Z_rises (hx : a.B < x) (hcut : a.cut < x) : 3*a.Z x < x*(a.data x).Z₁ := by
  let B := a.B
  let C := a.C
  let A := a.A
  let Y := fun u => (2*u+B*C+B+C)*x^2-(u*B*C+3*u*B+3*u*C+B*C)*x+3*u*B*C
  have hB : 0 < B := a.bounds.B_pos
  have hC : 0 < C := a.bounds.C_pos
  have hA : 0 < A := a.bounds.pos
  have hAB : A < B := a.bounds.slope
  have hu : B < x := hx
  have hv := hB.trans hu
  have he : 2*C < x*(3+C) := (div_lt_iff₀ (by positivity)).mp hcut
  have hy : 0 < Y 0 := by
    rw [show Y 0=x*(B*C*x+B*x+C*(x-B)) by unfold Y; ring]
    positivity
  have hz : 0 < Y B := by
    rw [show Y B=(x-B)*(B*(x*(3+C)-2*C)+C*(x-B)) by unfold Y; ring]
    positivity
  have hh : 0 < Y A := by
    apply pos_of_mul_pos_right _ hB.le
    rw [show B*Y A=(B-A)*Y 0+A*Y B by unfold Y; ring]
    positivity
  have hi : x*(a.data x).Z₁-3*a.Z x=2*Y A := by
    unfold Z data jet Y A B C; dsimp only; ring
  linarith only [hi,hh]

theorem J_falls (hx : a.A < x) : x*(a.data x).J₁ < 3*a.J x := by
  have hm := a.bounds.lower
  have ha := a.bounds.pos
  have ht := ha.trans hx
  apply sub_pos.mp
  rw [show 3*a.J x-x*(a.data x).J₁ =
    2*a.A*((a.m+1)*x^2+(a.A*a.m+a.m+3)*x+3*a.A*a.m) by
      unfold J data jet; dsimp only; ring]
  positivity

theorem R_rises (hx : a.B < x) (hc : a.cut < x) (hZ : 0 ≤ a.Z x) :
    ∃ r, 0 < r ∧ HasDerivAt a.R r x := by
  have ha := a.bounds.slope.trans hx
  have hl := a.l_pos ha
  have hw := a.w_pos ha
  have hj := a.J_pos ha
  have hu := a.bounds.pos.trans ha
  have he : 0 < (a.data x).Z₁*a.J x-a.Z x*(a.data x).J₁ := by
    apply pos_of_mul_pos_left _ hu.le
    linarith only [mul_lt_mul_of_pos_right (a.Z_rises hx hc) hj,
      mul_le_mul_of_nonneg_left (a.J_falls ha).le hZ]
  have hf : 0 < 1*a.w x-a.l x*1 := by unfold w l; linarith only [a.bounds.pos]
  have hd := ((((a.l_deriv x).div (a.w_deriv x) hw.ne').pow 2).mul
    ((a.Z_deriv x).div (a.J_deriv x) hj.ne'))
  refine ⟨_,?_,hd⟩
  simp only [Pi.div_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  positivity

theorem R_diff (hx : a.A < x) : DifferentiableAt ℝ a.R x :=
  (((((a.l_deriv x).div (a.w_deriv x) (a.w_pos hx).ne').pow 2).mul
    ((a.Z_deriv x).div (a.J_deriv x) (a.J_pos hx).ne'))).differentiableAt

theorem Z_nonneg (hx : a.A < x) (he : 0 ≤ a.R x) : 0 ≤ a.Z x := by
  have hl := a.l_pos hx
  have hw := a.w_pos hx
  have hj := a.J_pos hx
  have hv : 0 ≤ a.Z x/a.J x := nonneg_of_mul_nonneg_right he (sq_pos_of_pos (div_pos hl hw))
  rwa [le_div_iff₀ hj,zero_mul] at hv

theorem cut_lt (hx : a.B < x) (he : 0 ≤ a.R x) : a.cut < x :=
  lt_of_not_ge (fun hc => (a.Z_early hx hc).not_ge (a.Z_nonneg (a.bounds.slope.trans hx) he))

theorem R_grows {y : ℝ} (hx : a.B < x) (hr : 0 ≤ a.R x) (hy : x < y) : a.R x < a.R y := by
  have ha := a.bounds.slope.trans hx
  have hh : 0 < (fun t => a.R t-a.R x) y := by
    apply Excursion.upcross hy (fun _ h => (a.R_diff (ha.trans_le h.1)).sub_const _) _ (by simp)
    intro t ht he
    have hR := hr.trans_eq (sub_eq_zero.mp he).symm
    have hu := hx.trans_le ht.1
    obtain ⟨v,hv,hv'⟩ := a.R_rises hu (a.cut_lt hu hR) (a.Z_nonneg (ha.trans_le ht.1) hR)
    rw [(hv'.sub_const (a.R x)).deriv]
    exact hv
  exact sub_pos.mp hh

theorem sd_neg {e : ℝ} (hx : a.A < x) (he : a.R x < e) : a.sd e x < 0 := by
  rw [a.sd_eq e hx]
  exact mul_neg_of_pos_of_neg (neg_pos.mpr (a.Nd_neg hx)) (sub_neg.mpr he)

theorem sd_pos {e : ℝ} (hx : a.A < x) (he : e < a.R x) : 0 < a.sd e x := by
  rw [a.sd_eq e hx]
  exact mul_pos (neg_pos.mpr (a.Nd_neg hx)) (sub_pos.mpr he)

theorem slope_after {e : ℝ} (hx : a.B < x) (he : 0 ≤ e) (hr : e ≤ a.R x) :
    StrictMonoOn (a.slope e) (Ici x) := by
  have ha := a.bounds.slope.trans hx
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
    (fun _ ht => (a.slope_deriv e (ha.trans_le ht)).continuousAt.continuousWithinAt)
  rw [interior_Ici]
  intro t ht
  rw [(a.slope_deriv e (ha.trans ht)).deriv]
  exact a.sd_pos (ha.trans ht) (hr.trans_lt (a.R_grows hx (he.trans hr) ht))

theorem slope_before {e θ : ℝ} (_hθ : a.B < θ) (he : 0 < e) (hr : a.R θ=e) :
    StrictAntiOn (a.slope e) (Icc a.B θ) := by
  have ha := a.bounds.slope
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun _ ht => (a.slope_deriv e (ha.trans_le ht.1)).continuousAt.continuousWithinAt)
  rw [interior_Icc]
  intro t ht
  rw [(a.slope_deriv e (ha.trans ht.1)).deriv]
  apply a.sd_neg (ha.trans ht.1)
  by_contra! hh
  exact ((a.R_grows ht.1 (he.le.trans hh) ht.2).trans_eq hr).not_ge hh

theorem slope_outside {e : ℝ} (hx : a.A < x) (he : 0 < e) (houter : x ≤ a.B ∨ a.C ≤ x) :
    0 < a.slope e x := by
  have hg := a.bounds.gap
  have hl := a.l_pos hx
  have hw := a.w_pos hx
  have hu : 0 ≤ (x-a.B)*(x-a.C) := by
    rcases houter with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (h.trans hg.le))
    exact mul_nonneg (sub_nonneg.mpr (hg.le.trans h)) (sub_nonneg.mpr h)
  have hM : 0 ≤ a.M x := by unfold M; rw [mul_assoc]; positivity
  exact add_pos_of_nonneg_of_pos hM (mul_pos he (a.N_pos hx))

structure Dip (e : ℝ) where
  low : ℝ
  turn : ℝ
  high : ℝ
  first : a.B < low
  before : low < turn
  after : turn < high
  last : high < a.C
  lo : a.slope e low=0
  mid : a.R turn=e
  hi : a.slope e high=0

theorem dip {e : ℝ} (he : 0 < e) (hx : a.A < x) (hn : a.slope e x < 0) :
    Nonempty (a.Dip e) := by
  have hlo : a.B < x := lt_of_not_ge (fun hu => (a.slope_outside hx he (.inl hu)).not_ge hn.le)
  have hhi : x < a.C := lt_of_not_ge (fun hu => (a.slope_outside hx he (.inr hu)).not_ge hn.le)
  have hAB := a.bounds.slope
  have hAC := hAB.trans a.bounds.gap
  have hb := a.slope_outside hAB he (.inl le_rfl)
  have hc := a.slope_outside hAC he (.inr le_rfl)
  have hcont : ContinuousOn (a.slope e) (Icc a.B a.C) :=
    fun _ ht => (a.slope_deriv e (hAB.trans_le ht.1)).continuousAt.continuousWithinAt
  obtain ⟨t,ht,ht'⟩ := isCompact_Icc.exists_isMinOn ⟨x,hlo.le,hhi.le⟩ hcont
  have hmin : a.slope e t < 0 := (ht' ⟨hlo.le,hhi.le⟩).trans_lt hn
  have ht₁ : a.B < t := lt_of_le_of_ne ht.1 (by rintro rfl; exact hb.not_ge hmin.le)
  have ht₂ : t < a.C := lt_of_le_of_ne ht.2 (by rintro rfl; exact hc.not_ge hmin.le)
  have hv := hAB.trans ht₁
  have hs := (ht'.isLocalMin (Icc_mem_nhds ht₁ ht₂)).hasDerivAt_eq_zero (a.slope_deriv e hv)
  rw [a.sd_eq e hv] at hs
  have hR := sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left (neg_pos.mpr (a.Nd_neg hv)).ne')
  obtain ⟨l,hl,hl'⟩ := intermediate_value_Icc' ht₁.le
    (hcont.mono (Icc_subset_Icc_right ht₂.le)) ⟨hmin.le,hb.le⟩
  obtain ⟨r,hr,hr'⟩ := intermediate_value_Icc ht₂.le
    (hcont.mono (Icc_subset_Icc_left ht₁.le)) ⟨hmin.le,hc.le⟩
  refine ⟨⟨l,t,r,lt_of_le_of_ne hl.1 ?_,lt_of_le_of_ne hl.2 ?_,
    lt_of_le_of_ne hr.1 ?_,lt_of_le_of_ne hr.2 ?_,hl',hR,hr'⟩⟩
  · rintro rfl; exact hb.ne' hl'
  · rintro rfl; exact hmin.ne hl'
  · rintro rfl; exact hmin.ne hr'
  · rintro rfl; exact hc.ne' hr'

end Shape

end
end FourCycles.Source.Right
