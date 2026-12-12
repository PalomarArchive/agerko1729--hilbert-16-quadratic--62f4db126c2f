module

public import FourCycles.Maximum
public import FourCycles.Projection

@[expose] public section

/-!
# A coercive modified divergence for Lemma 5.10

A direct affine-plane argument can replace the length estimate on the
projected hemisphere. Write W=M+s y−x with s>1. For the choice of λ and s
below, W div X−λ W′ is positive definite to leading order. The weight W
is bounded below by 1 on every upper orbit of nearby fields.
-/

namespace FourCycles.Confinement
open Set Filter
open scoped Topology
noncomputable section

def slice (p : Params) (v : AffineCoeffs) := sliceParams p.q p.C v

@[simp] theorem slice_self (p : Params) : slice p p.affine = p := rfl
@[simp] theorem slice_q (p : Params) (v : AffineCoeffs) : (slice p v).q = p.q := rfl
@[simp] theorem slice_C (p : Params) (v : AffineCoeffs) : (slice p v).C = p.C := rfl

theorem angular_bound (p : Params) (h : p.angular) : 0 < p.q + p.C := by
  obtain ⟨hq,hq',_,ht⟩ := h
  have hk : 0 < 1-p.q := by linarith
  have he : 1+p.q < (1-p.q)*(1+2*p.q)^2 := by
    have h1 : 2*p.q^2 < 1 := by nlinarith
    nlinarith only [mul_pos hq (sub_pos.mpr h1)]
  have hh := (div_lt_iff₀ (show 0 < (1-p.q)*(1+2*p.q)^2 by positivity)).mpr
    (mul_lt_mul_of_pos_left he hq)
  unfold Params.θ Params.k at ht
  linarith

theorem weights (p : Params) (h : p.angular) :
    ∃ s l : ℝ, 1 < s ∧ 0 < l*p.q-(1+2*p.q) ∧
      0 < s+l*p.C ∧ (1+2*p.q)*s-1-l*(s-1) = 0 := by
  obtain ⟨hq,hq',_,ht⟩ := h
  have hk : 0 < 1-p.q := by linarith
  have ht' : 0 < 1+2*p.q := by linarith
  let l₀ := (1+2*p.q)/p.q
  let S (l : ℝ) := (l-1)/(l-1-2*p.q)
  have hden : l₀-1-2*p.q = (1-p.q)*(1+2*p.q)/p.q := by
    unfold l₀
    field_simp
    ring
  have hd : 0 < l₀-1-2*p.q := by rw [hden]; positivity
  have hS : S l₀ + l₀*p.C = l₀*p.θ := by
    unfold S
    rw [hden]
    unfold l₀ Params.θ Params.k
    field_simp
    ring
  have hc : ContinuousAt (fun l => S l+l*p.C) l₀ := by
    unfold S
    fun_prop (disch := exact hd.ne')
  have hs : 0 < S l₀+l₀*p.C := by rw [hS]; exact mul_pos (div_pos ht' hq) ht
  obtain ⟨l,hl,hs'⟩ := ((show ∀ᶠ l in 𝓝[>] l₀, l₀ < l from self_mem_nhdsWithin).and
    ((continuousAt_const.eventually_lt hc hs).filter_mono nhdsWithin_le_nhds)).exists
  have hd' : 0 < l-1-2*p.q := by linarith
  refine ⟨S l,l,(lt_div_iff₀ hd').mpr (by linarith),?_,hs',?_⟩
  · exact sub_pos.mpr ((div_lt_iff₀ hq).mp hl)
  · have he : S l * (l-1-2*p.q) = l-1 := div_mul_cancel₀ _ hd'.ne'
    linarith only [he]

def mass (z : Plane) := 1+|z.1|+|z.2|
def W (s M : ℝ) (z : Plane) := M+s*z.2-z.1
def W' (p : Params) (s : ℝ) (z : Plane) := s*(p.field.eval z).2 - (p.field.eval z).1
def P (p : Params) (s l M : ℝ) (z : Plane) := p.field.trace z * W s M z - l*W' p s z

theorem mass_ge (z : Plane) : 1 ≤ mass z := by
  unfold mass
  linarith [abs_nonneg z.1, abs_nonneg z.2]

theorem eventual_bound {α : Type*} [TopologicalSpace α] {f : α → ℝ} {x : α}
    (hc : ContinuousAt f x) : ∃ B > (0:ℝ), ∀ᶠ y in 𝓝 x, |f y| ≤ B := by
  exact ⟨|f x|+1,by positivity,(hc.abs.eventually_lt continuousAt_const
    (lt_add_one _)).mono fun _ hy => hy.le⟩

/-- An affine expression is bounded by its coefficient norm times mass. -/
theorem affine_bound {a b c B : ℝ} (hb : |a|+|b|+|c| ≤ B) (z : Plane) :
    |a*z.1+b*z.2+c| ≤ B*mass z := by
  have h1 : |a| ≤ B := by linarith [abs_nonneg b,abs_nonneg c]
  have h2 : |b| ≤ B := by linarith [abs_nonneg a,abs_nonneg c]
  have h3 : |c| ≤ B := by linarith [abs_nonneg a,abs_nonneg b]
  have h := (abs_add_le (a*z.1+b*z.2) c).trans (add_le_add (abs_add_le (a*z.1) (b*z.2)) le_rfl)
  simp only [abs_mul] at h
  unfold mass
  linarith only [h,mul_le_mul_of_nonneg_right h1 (abs_nonneg z.1),
    mul_le_mul_of_nonneg_right h2 (abs_nonneg z.2),h3]

theorem sector (p : Params) (h : p.angular) (s : ℝ) :
    ∃ M > (0:ℝ), ∀ᶠ v in 𝓝 p.affine, ∀ (L : Loop (slice p v).field),
      (∀ t, 0 < (L.z t).2) → ∀ t, 1 + (s-1)*(L.z t).2 ≤ W s M (L.z t) := by
  let d := min p.q (p.q+p.C)
  have hd : 0 < d := lt_min h.1 (angular_bound p h)
  let j (v : AffineCoeffs) := v.2.2-v.1/(1+2*p.q)
  let e (v : AffineCoeffs) := |1-v.1|+|v.2.1|+|j v|
  have hc : Continuous e := by unfold e j; fun_prop
  obtain ⟨B,hB,hb⟩ := eventual_bound (hc.continuousAt (x := p.affine))
  refine ⟨3*B/d+2, by positivity,?_⟩
  filter_upwards [hb] with v hv L hpos t
  obtain ⟨a,ha⟩ := Frame.Loop_max L (fun z => z.1-z.2) (continuous_fst.sub continuous_snd)
  let x := (L.z a).1
  let y := (L.z a).2
  have hxy : x-y ≤ 3*B/d+1 := by
    by_contra! hn
    have hy : 0 < y := hpos a
    have hr : 0 ≤ 3*B/d := by positivity
    have hx : 1 < x := by linarith
    have hm : IsLocalMax (fun t => (L.z t).1-(L.z t).2) a := Eventually.of_forall ha
    have hx' : HasDerivAt (fun t => (L.z t).1) ((slice p v).field.eval (L.z a)).1 a := (L.ode a).fst
    have hy' : HasDerivAt (fun t => (L.z t).2) ((slice p v).field.eval (L.z a)).2 a := (L.ode a).snd
    have hz := hm.hasDerivAt_eq_zero (hx'.fun_sub hy')
    rw [Params.field_eval] at hz
    change p.q*x^2+(1-v.1+y)*x+p.C*y^2+v.2.1*y+v.2.2-(x*y+v.1/(1+2*p.q)) = 0 at hz
    have hl := (abs_le.mp (affine_bound ((le_abs_self (e v)).trans hv) (x,y))).1
    simp only [mass, abs_of_pos hy, abs_of_pos (show 0 < x by linarith)] at hl
    have hq : d*x^2 ≤ p.q*x^2+p.C*y^2 := by
      have h1 := mul_nonneg (sub_nonneg.mpr (min_le_left p.q (p.q+p.C)))
        (show 0 ≤ x^2-y^2 by nlinarith)
      have h2 := mul_nonneg (sub_nonneg.mpr (min_le_right p.q (p.q+p.C))) (sq_nonneg y)
      unfold d
      linarith only [h1,h2]
    have he := (div_lt_iff₀ hd).mp (show 3*B/d < x by linarith)
    unfold j at hl
    linarith only [hz,hl,hq,mul_lt_mul_of_pos_right he (show 0 < x by linarith),
      mul_lt_mul_of_pos_left (show 1+x+y < 3*x by linarith) hB]
  unfold W
  have : (L.z t).1-(L.z t).2 ≤ x-y := ha t
  linarith

theorem mass_sq (z : Plane) : mass z ^ 2 ≤ 3 * (1 + z.1^2 + z.2^2) := by
  unfold mass
  nlinarith only [sq_abs z.1,sq_abs z.2,sq_nonneg (|z.1|-1),
    sq_nonneg (|z.2|-1),sq_nonneg (|z.1|-|z.2|)]

theorem coercive (p : Params) {s l M : ℝ}
    (hx : 0 < l*p.q-(1+2*p.q)) (hy : 0 < s+l*p.C) (hm : (1+2*p.q)*s-1-l*(s-1)=0) :
    ∃ d > (0:ℝ), ∃ R > (0:ℝ), ∀ᶠ v in 𝓝 p.affine, ∀ z,
      R ≤ mass z → d * mass z ^ 2 ≤ P (slice p v) s l M z := by
  let X := l*p.q-(1+2*p.q)
  let Y := s+l*p.C
  let a (v : AffineCoeffs) := (1+2*p.q)*M+(l-1)*(1-v.1)
  let b (v : AffineCoeffs) := M+s*(1-v.1)+l*v.2.1
  let c (v : AffineCoeffs) := M*(1-v.1)+l*(v.2.2-s*(v.1/(1+2*p.q)))
  have hp (v : AffineCoeffs) (z : Plane) :
      P (slice p v) s l M z =
        X*z.1^2+Y*z.2^2+(a v*z.1+b v*z.2+c v) := by
    unfold P W W' X Y a b c
    rw [Params.field_eval]
    simp only [Field.trace,Params.field,Poly.dx,Poly.dy,slice,sliceParams]
    linear_combination z.1*z.2*hm
  let d := min X Y
  have hd : 0 < d := lt_min hx hy
  have hc : Continuous (fun v => |a v|+|b v|+|c v|) := by unfold a b c; fun_prop
  obtain ⟨B,hB,hb⟩ := eventual_bound (hc.continuousAt (x := p.affine))
  refine ⟨d/6,by positivity,6*(B+d)/d,by positivity,?_⟩
  filter_upwards [hb] with v hv z hz
  rw [hp]
  have he : d * (z.1^2+z.2^2) ≤ X*z.1^2+Y*z.2^2 := by
    rw [mul_add]; exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
  have hl := (abs_le.mp (affine_bound ((le_abs_self _).trans hv) z)).1
  have hz' := (div_le_iff₀ hd).mp hz
  have h1 := mass_ge z
  linarith only [he,hl,mul_le_mul_of_nonneg_right hz' (zero_le_one.trans h1),
    mul_le_mul_of_nonneg_left h1 hd.le,mul_le_mul_of_nonneg_left (mass_sq z) hd.le]

def Q (p : Params) (s M : ℝ) (z : Plane) := W s M z + |W' p s z|

theorem growth (p : Params) (s M : ℝ) :
    ∃ B > (0:ℝ), ∀ᶠ v in 𝓝 p.affine, ∀ z, Q (slice p v) s M z ≤ B * mass z ^ 2 := by
  let a (v : AffineCoeffs) := v.1-1
  let b (v : AffineCoeffs) := -v.2.1
  let c (v : AffineCoeffs) := s*(v.1/(1+2*p.q))-v.2.2
  have hc : Continuous (fun v => |a v|+|b v|+|c v|) := by unfold a b c; fun_prop
  obtain ⟨B,hB,hb⟩ := eventual_bound (hc.continuousAt (x := p.affine))
  refine ⟨|p.q|+|p.C|+|s-1|+B+(1+|s|+|M|),by positivity,?_⟩
  filter_upwards [hb] with v hv z
  have h1 := mass_ge z
  have h2 : mass z ≤ mass z^2 := by nlinarith
  have H (k u w : ℝ) (hu : |u| ≤ mass z) (hw : |w| ≤ mass z) :
      |k*u*w| ≤ |k| *mass z^2 := by
    rw [abs_mul,abs_mul,mul_assoc,pow_two]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hu hw (abs_nonneg _) (zero_le_one.trans h1)) (abs_nonneg _)
  have hx : |z.1| ≤ mass z := by unfold mass; linarith [abs_nonneg z.2]
  have hy : |z.2| ≤ mass z := by unfold mass; linarith [abs_nonneg z.1]
  have hw : W s M z ≤ (1+|s|+|M|)*mass z^2 := by
    have := (le_abs_self _).trans (affine_bound (a := -1) (b := s) (c := M) le_rfl z)
    norm_num at this
    unfold W
    linarith only [this,mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1+|s|+|M| by positivity)]
  have he : W' (slice p v) s z =
      -p.q*z.1*z.1 + (-p.C*z.2*z.2) + (s-1)*z.1*z.2 + (a v*z.1+b v*z.2+c v) := by
    unfold W' a b c
    rw [Params.field_eval]
    simp only [slice,sliceParams]
    ring
  have hh := affine_bound ((le_abs_self _).trans hv) z
  have ht : |W' (slice p v) s z| ≤ (|p.q| + |p.C| + |s-1| + B)*mass z^2 := by
    rw [he]
    simp only [add_mul]
    have hq := H (-p.q) _ _ hx hx
    have hC := H (-p.C) _ _ hy hy
    rw [abs_neg] at hq hC
    exact (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hq hC))
        (H (s-1) _ _ hx hy))) (hh.trans (mul_le_mul_of_nonneg_left h2 hB.le)))
  unfold Q
  linarith only [hw,ht]

end
end FourCycles.Confinement
