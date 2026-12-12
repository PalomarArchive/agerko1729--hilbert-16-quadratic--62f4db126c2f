module

public import FourCycles.SourceProfile

@[expose] public section

/-!
# Curvature on the right of a source (Lemma 11.2)

Beyond the maximum of the cubic, its tangent and the tangent
of the ratio both majorize their values at one. The cross term
has negative sign. This gives the endpoint comparison directly.
-/
noncomputable section
open Set Filter
open scoped Topology
namespace FourCycles.Saddle.Source

variable {p : Params} (s : Source p)

theorem Z_one : s.Z 1 = s.N := by
  have := (sub_pos.mpr s.one).ne'
  unfold Z H ratio N Shape.c
  field_simp
  ring

theorem past_peak {x : ℝ} (hx : x ∈ Ioo p.p 1) (hz : 0 < s.Z x) (hd : s.Zd x < 0) :
    s.w.b < x ∧ 2*s.w.c < 3*x ∧ s.N < s.Z x := by
  have hx' := s.pos.trans hx.1
  have hp := sub_pos.mpr s.one
  have hu := sub_pos.mpr hx.2
  have hv := sub_pos.mpr hx.1
  have hh := s.H_pos ⟨hx',hx.2⟩
  have hr : 0 < s.ratio x := pos_of_mul_pos_right hz (mul_pos hp hh).le
  have hr' := s.rd_pos hx.1.ne'
  have h₁ : s.Hd x*s.ratio x+s.H x*s.rd x < 0 := neg_of_mul_neg_right hd hp.le
  have h₂ : s.Hd x < 0 := neg_of_mul_neg_left (by linarith only [h₁,mul_pos hh hr']) hr.le
  have hc : 2*s.w.c < 3*x := sub_neg.mp (neg_of_mul_neg_right h₂ hx'.le)
  refine ⟨sub_pos.mp ((div_pos_iff_of_pos_right hv).mp hr),hc,?_⟩
  have hH : s.H 1 < s.H x+(1-x)*s.Hd x := by
    have ht : 0 < 1+2*x-s.w.c := by linarith
    unfold H Hd
    linarith only [mul_pos (sq_pos_of_pos hu) ht]
  have hR : s.ratio 1 < s.ratio x+(1-x)*s.rd x := by
    have he : s.ratio x+(1-x)*s.rd x-s.ratio 1 =
        (1-x)^2*(s.w.b-p.p)/((1-p.p)*(x-p.p)^2) := by
      unfold ratio rd
      field_simp
      ring
    rw [←sub_pos,he]
    have := sub_pos.mpr s.below
    positivity
  have hh' : 0 < s.H 1 := by unfold H; simpa using s.c
  have hr'' : 0 < s.ratio 1 := div_pos (sub_pos.mpr s.w.one) hp
  have ht := mul_lt_mul hH hR.le hr'' (hh'.trans hH).le
  have ht' : s.H 1*s.ratio 1 < s.H x*s.ratio x := by
    linarith only [ht,mul_neg_of_pos_of_neg hu h₁,
      mul_neg_of_pos_of_neg (mul_pos (sq_pos_of_pos hu) hr') h₂]
  rw [←s.Z_one,Z,Z,mul_assoc,mul_assoc]
  exact mul_lt_mul_of_pos_left ht' hp

def B (x : ℝ) := (1-p.p)*x^2*(x-p.k)-s.N*((1-p.p)*x-p.p)
def Bd (x : ℝ) := (1-p.p)*(x*(3*x-2*p.k)-s.N)

theorem B_deriv (x : ℝ) : HasDerivAt s.B (s.Bd x) x := by
  have h := hasDerivAt_id x
  convert! ((((h.pow 2).const_mul (1-p.p)).mul (h.sub_const p.k)).sub
    (((h.const_mul (1-p.p)).sub_const p.p).const_mul s.N)) using 1
  simp [Bd]
  ring

theorem B_eq {x : ℝ} (hx : x ≠ p.p) :
    (x-p.p)*(s.Z x-s.N) = (1-x)*s.B x := by
  unfold Z H ratio B N Shape.c
  field_simp
  ring

theorem Bd_pos {x : ℝ} (hx : 2*s.w.c < 3*x) : 0 < s.Bd x := by
  have hx' : 2/3 < x := by linarith [s.c]
  have hk : p.k < 1 := by unfold Params.k; linarith [s.hq]
  have hv : p.k-s.w.b < 2*x := by linarith [s.w.pos]
  have hh : 2*(1-s.w.b) < 3*x-2*p.k := by unfold Shape.c at hx; linarith
  apply mul_pos (sub_pos.mpr s.one)
  unfold N
  linarith only [mul_lt_mul_of_pos_left hv (sub_pos.mpr s.w.one),
    mul_lt_mul_of_pos_left hh (show 0 < x by linarith)]

include s in
theorem small_product (hq : p.p < p.q) : p.p*(p.k-p.p) ≤ 1/8 := by
  by_cases h : 2/3 < p.k
  · unfold Params.k at h ⊢
    linarith only [mul_pos (sub_pos.mpr hq) (show 0 < 1-2*p.q-p.p by linarith),
      sq_nonneg (p.q-1/4)]
  have h' := mul_le_mul_of_nonneg_left (le_of_not_gt h) s.pos.le
  linarith only [h',sq_nonneg (p.p-1/3)]

theorem B_fast {x : ℝ} (hx : 2*s.w.c < 3*x) (hq : p.p < p.q) : s.B x < x*s.Bd x := by
  have hx' : 2/3 < x := by linarith [s.c]
  have hk : p.k < 1 := by unfold Params.k; linarith [s.hq]
  have hquad : 4/9 < x^2 := by nlinarith only [hx']
  have hc : 4/27 < x^2*(2*x-p.k) := by
    linarith only [mul_lt_mul_of_pos_left (show 1/3 < 2*x-p.k by linarith)
      (show 0 < x^2 by linarith),hquad]
  have hs : p.p*(p.k-p.p) < x^2*(2*x-p.k) := by linarith only [s.small_product hq,hc]
  unfold B Bd
  linarith only [mul_lt_mul_of_pos_right s.N_upper s.pos,mul_lt_mul_of_pos_left hs (sub_pos.mpr s.one)]

theorem B_ratio {x : ℝ} (hx : x ∈ Ioo p.p 1) (hc : 2*s.w.c < 3*x) (hb : 0 < s.B x) :
    0 < s.Bd x*D p x-s.B x*(p.q-p.p) := by
  have ht := s.Bd_pos hc
  rcases le_or_gt p.q p.p with h | h
  · linarith only [mul_pos ht (s.D_pos ⟨s.pos.trans hx.1,hx.2⟩),
      mul_nonpos_of_nonneg_of_nonpos hb.le (sub_nonpos.mpr h)]
  unfold D
  linarith only [mul_pos ht (mul_pos s.hk s.pos),mul_lt_mul_of_pos_right (s.B_fast hc h) (sub_pos.mpr h)]

theorem residual_ratio {x : ℝ} (hx : x ∈ Ioo p.p 1) (hc : 2*s.w.c < 3*x) (hz : s.N < s.Z x) :
    (s.Z x-s.N)*Md p x < s.Zd x*M p x := by
  have hp := sub_pos.mpr s.one
  have hv := sub_pos.mpr hx.1
  have hx' := s.pos.trans hx.1
  have hM := s.M_right hx
  have hD := s.D_pos ⟨hx',hx.2⟩
  have hb : 0 < s.B x := pos_of_mul_pos_right
    (s.B_eq hx.1.ne' ▸ mul_pos hv (sub_pos.mpr hz)) (sub_pos.mpr hx.2).le
  let f := fun u : ℝ => (1-p.p/u)/(1-p.p)
  have he : (fun u => (s.Z u-s.N)/M p u) =ᶠ[𝓝 x] fun u => (f u)^2*(s.B u/D p u) := by
    filter_upwards [eventually_gt_nhds hx.1,eventually_lt_nhds hx.2] with u hu hu'
    have := s.pos.trans hu
    have := sub_pos.mpr hu
    have := sub_pos.mpr hu'
    have := s.D_pos ⟨s.pos.trans hu,hu'⟩
    unfold f M
    field_simp
    linarith only [s.B_eq hu.ne']
  have hd := ((s.Z_deriv hx.1.ne').sub_const s.N).div
    (s.M_deriv ⟨hx',hx.2⟩ hx.1.ne') hM.ne'
  have hd' : HasDerivAt (D p) (p.q-p.p) x := by
    simpa only [mul_one] using! ((hasDerivAt_id x).const_mul (p.q-p.p)).const_add (p.k*p.p)
  have ht := (s.B_deriv x).div hd' hD.ne'
  have hf : HasDerivAt f (p.p/x^2/(1-p.p)) x := by
    convert! ((((hasDerivAt_const x p.p).div (hasDerivAt_id x) hx'.ne').const_sub 1).div_const (1-p.p)) using 1
    simp [neg_div]
  have hf' : 0 < f x := div_pos (sub_pos.mpr ((div_lt_one hx').mpr hx.1)) hp
  have heq := hd.unique (((hf.pow 2).mul ht).congr_of_eventuallyEq he)
  have := s.B_ratio hx hc hb
  have := s.pos
  have hpos : 0 < (s.Zd x*M p x-(s.Z x-s.N)*Md p x)/M p x^2 := by
    rw [heq]
    simp only [Pi.pow_apply,Pi.div_apply]
    positivity
  exact sub_pos.mp ((div_pos_iff_of_pos_right (sq_pos_of_pos hM)).mp hpos)

theorem right {y : ℝ} (hy : p.A < y) (hq : slope p y ≤ p.γ) (hd : 0 ≤ s.curvature y) :
    slope p y < -p.k*p.C ∧ 2 < y := by
  let x := z y
  have hy' := s.hp.1.trans hy
  have hx : x ∈ Ioo p.p 1 := ⟨z_order s.hp.1 hy,(z_mem hy').2⟩
  have hM := s.M_right hx
  have hMd := s.Md_neg ⟨s.pos.trans hx.1,hx.2⟩ hx.1.ne'
  have hβ := s.hβ
  rw [s.slope_eq hy' hy.ne'] at hq ⊢
  change p.γ-p.β*s.Z x-p.α*M p x ≤ p.γ at hq
  have hz : 0 < s.Z x := pos_of_mul_pos_right (by linarith only [hq,mul_neg_of_neg_of_pos s.α hM]) hβ.le
  have hu : 0 ≤ -p.β*s.Zd x-p.α*Md p x := by
    have hh := (le_div_iff₀ (mul_pos (sq_pos_of_pos (show 0 < 1+y by linarith))
      (heightD_right p hy' hy))).mp hd
    simpa only [zero_mul,Qd] using hh
  have hz' : s.Zd x < 0 :=
    neg_of_mul_neg_right (by linarith only [hu,mul_pos_of_neg_of_neg s.α hMd]) hβ.le
  obtain ⟨_,hc,he⟩ := s.past_peak hx hz hz'
  have hh := s.residual_ratio hx hc he
  constructor
  · have hs : 0 < p.β*(s.Z x-s.N)+p.α*M p x := by
      apply pos_of_mul_neg_left _ hMd.le
      linarith only [mul_lt_mul_of_pos_left hh hβ,mul_nonneg hu hM.le]
    change p.γ-p.β*s.Z x-p.α*M p x < -p.k*p.C
    linarith only [hs,s.N_eq]
  have ht := (lt_div_iff₀ (show 0 < 1+y by linarith)).mp (show 2/3 < x by linarith [s.c])
  linarith only [ht]

theorem right_concave {y : ℝ} (hy : p.A < y) (hs : slope p y ∈ Icc 0 p.γ) :
    s.curvature y < 0 := by
  by_contra! hn
  linarith only [(s.right hy hs.2 hn).1,hs.1,mul_pos s.hk s.hp.2.1]

end FourCycles.Saddle.Source
