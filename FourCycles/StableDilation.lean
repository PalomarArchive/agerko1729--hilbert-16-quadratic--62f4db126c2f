module

public import FourCycles.Dilation
public import FourCycles.WaveLast
public import FourCycles.WaveRescale
public import FourCycles.AfterCrossing

@[expose] public section

/-! # Last equality and dilation for attracting profiles (§§8–9)

If the truncated forces cross only upwards, equal durations are
impossible. The left slope need only decrease above a threshold.
The right force is tested against an affine lower bound.
-/

namespace FourCycles.Response.Order
open Set Excursion
noncomputable section

def UpperFalls (U : ℝ → ℝ) (γ b : ℝ) : Prop :=
  ∀ a t, 0 < a → a < t → t ≤ b → γ ≤ U t → U t ≤ U a

private theorem scale_from_above {W U : ℝ → ℝ} {b c x k γ B : ℝ}
    (hc : 0 < c) (hcx : c < x) (hk : 1 < k) (hy : stretch c k x ≤ b)
    (hd : ∀ t ∈ Ioc 0 b, HasDerivAt W (U t) t) (hm : UpperFalls U γ b)
    (hw : 0 < W c) (hle : W x ≤ B) (hb : γ*(x-c) < B) :
    scaledForce c k W x < B := by
  let y := stretch c k x
  have hh : y-x = (k-1)*(x-c) := by unfold y stretch; ring
  have hxy : x < y := sub_pos.mp (hh.symm ▸ mul_pos (sub_pos.mpr hk) (sub_pos.mpr hcx))
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope W U hxy
    (fun t ht => (hd t ⟨(hc.trans hcx).trans_le ht.1,ht.2.trans hy⟩).continuousAt.continuousWithinAt)
    (fun t ht => hd t ⟨(hc.trans hcx).trans ht.1,ht.2.le.trans hy⟩)
  have ht' : U t*(x-c)< B := by
    rcases le_total (U t) γ with h | h
    · exact (mul_le_mul_of_nonneg_right h (sub_pos.mpr hcx).le).trans_lt hb
    obtain ⟨s,hs,he'⟩ := exists_hasDerivAt_eq_slope W U hcx
      (fun s hs => (hd s ⟨hc.trans_le hs.1,hs.2.trans (hxy.le.trans hy)⟩).continuousAt.continuousWithinAt)
      (fun s hs => hd s ⟨hc.trans hs.1,hs.2.le.trans (hxy.le.trans hy)⟩)
    have hst := hm _ _ (hc.trans hs.1) (hs.2.trans ht.1) (ht.2.le.trans hy) h
    rw [he',le_div_iff₀ (sub_pos.mpr hcx)] at hst
    linarith only [hst,hw,hle]
  rw [eq_div_iff (sub_pos.mpr hxy).ne',hh] at he
  change W y/k < B
  rw [div_lt_iff₀ (zero_lt_one.trans hk)]
  linarith only [he,mul_lt_mul_of_pos_left ht' (sub_pos.mpr hk),hle]

namespace Wave
variable {r l ν γ : ℝ} {p q : Wave r}

theorem Last.down {γ : ℝ} (h : p.Last q l ν) (hg : 0 ≤ γ)
    (hu : UpperFalls p.S γ (p.U 0))
    (hv : ∀ y ∈ Ioc (q.U l) (q.U 0), γ*(y-q.U l) < q.W y) :
    ∃ u, 0 < u ∧ p.U l+u ≤ p.U 0 ∧ q.U l+u/ν ≤ q.U 0 ∧
      p.W (p.U l+u) = ν*q.W (q.U l+u/ν) ∧ q.S (q.U l+u/ν) ≤ p.S (p.U l+u) := by
  let I : Cut (r := r) := ⟨l,h.mem,1,one_pos⟩
  let E : Cut (r := r) := ⟨l,h.mem,ν,h.nu⟩
  have hm : (I.flight p).Match (E.flight q) := by
    obtain ⟨ha,hb⟩ := q.match_speed p (Ioo_subset_Ioc_self h.mem) h.join h.scale
    constructor
    · rw [Cut.p_start,Cut.p_start]; simpa only [E,I,one_mul] using ha
    · rw [Cut.n_start,Cut.n_start]; simpa only [E,I,one_mul] using hb
  by_contra! hn
  have hcross : Crossings (I.flight p) (E.flight q) := by
    refine ⟨fun _ ht => (I.fd (Ioc_subset_Icc_self ht)).differentiableAt,
      fun _ ht => (E.fd (Ioc_subset_Icc_self ht)).differentiableAt,?_⟩
    intro x hx he
    have hi : x ∈ Icc 0 (I.h p) := ⟨hx.1.le,hx.2.trans (min_le_left _ _)⟩
    have hr : x ∈ Icc 0 (E.h q) := ⟨hx.1.le,hx.2.trans (min_le_right _ _)⟩
    rw [(I.fd hi).deriv,(E.fd hr).deriv]
    have ht := (I.inside hi).2
    simp only [Cut.force,Cut.x,I,E,one_mul,div_one] at he ht ⊢
    exact hn x hx.1 ht (E.inside hr).2 he
  obtain ⟨s,_⟩ := hcross.single_switch hm
  let k := (I.h p-s.c)/(E.h q-s.c)
  have hi : E.h q < I.h p := s.higher hm
  have hr : s.c < E.h q := s.right
  have hk : 1 < k := (lt_div_iff₀ (sub_pos.mpr hr)).mpr (by linarith only [hi])
  have ht := s.weak.dilation hm (by
    intro x hx
    change x ∈ Ioo s.c (E.h q) at hx
    have hy : stretch s.c k x ≤ I.h p :=
      ((stretch_mono (c := s.c) (zero_lt_one.trans hk)) hx.2).le.trans_eq (stretch_turn hr)
    have hc : s.c ∈ Icc 0 (I.h p) := ⟨s.pos.le,s.left.le⟩
    have he : x ∈ Icc 0 (E.h q) := ⟨(s.pos.trans hx.1).le,hx.2.le⟩
    have hlt : I.force p x < E.force q x :=
      s.after _ ⟨hx.1,(lt_min (hx.2.trans hi) hx.2).le⟩
    apply scale_from_above (U := p.S ∘ I.x p) (γ := γ) s.pos hx.1 hk hy
      (fun t ht => I.fd (Ioc_subset_Icc_self ht)) _ _ hlt.le
    · have hx' : q.U l < E.x q x := by
        change q.U l < q.U l+x/ν
        exact lt_add_of_pos_right _ (div_pos (s.pos.trans hx.1) h.nu)
      have hh := mul_lt_mul_of_pos_left (hv _ ⟨hx',(E.inside he).2⟩) h.nu
      have hf : ν*(γ*(E.x q x-q.U l)) = γ*x := by
        change ν*(γ*(q.U l+x/ν-q.U l)) = _
        field_simp [h.nu.ne']; ring
      rw [hf] at hh
      exact (mul_le_mul_of_nonneg_left (sub_le_self _ s.pos.le) hg).trans_lt hh
    · intro a t ha hat hb hs
      exact hu _ _ (I.inside ⟨ha.le,hat.le.trans hb⟩).1 ((I.mono p) hat)
        (I.inside ⟨(ha.trans hat).le,hb⟩).2 hs
    have he' : p.U l ≤ I.x p s.c := by simp only [I,Cut.x,div_one]; linarith [s.pos]
    exact mul_pos I.pos (h.positive_after ⟨he',(I.inside hc).2⟩))
  rw [I.duration,E.duration] at ht
  exact lt_irrefl l ht

/-- A nonnegative maximum before a crossing with nonpositive derivative. -/
structure Crest (p q : Wave r) (l ν i j : ℝ) : Prop extends p.Last q l ν where
  left : i ∈ Ioc (p.U l) (p.U 0)
  right : j ∈ Ioc (q.U l) (q.U 0)
  aligned : i-p.U l = ν*(j-q.U l)
  ordering : p.W i ≤ ν*q.W j
  eqn : p.S i = q.S j
  curvature : deriv q.S j ≤ ν*deriv p.S i
  later : ∃ b ≥ 0, i+b ≤ p.U 0 ∧ j+b/ν ≤ q.U 0 ∧
    p.W (i+b) = ν*q.W (j+b/ν) ∧ q.S (j+b/ν) ≤ p.S (i+b)
  before : ∀ t ∈ Icc 0 (i-p.U l),
    ν*q.W (q.U l+t/ν)-p.W (p.U l+t) ≤ ν*q.W j-p.W i

private theorem crest_point {W U : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hd : ∀ t ∈ Icc 0 b, HasDerivAt W (U t) t)
    (hc : ∀ t ∈ Icc 0 b, DifferentiableAt ℝ U t)
    (ha : W 0 ≤ W b) (he : U b ≤ 0) :
    ∃ t ∈ Ioc 0 b, U t = 0 ∧ deriv U t ≤ 0 ∧ ∀ x ∈ Icc 0 b, W x ≤ W t := by
  obtain ⟨x,hx,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hb.le)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
  have hl : b ∈ Icc 0 b := right_mem_Icc.mpr hb.le
  by_cases hg : W x ≤ W b
  · have hh : ∀ y ∈ Icc 0 b, W y ≤ W b := fun _ h => (hmax h).trans hg
    obtain ⟨hu,hv⟩ := left_second hb hd (hc _ hl).hasDerivAt hh he
    exact ⟨b,⟨hb,le_rfl⟩,hu,hv,hh⟩
  have hp : 0 < x := lt_of_le_of_ne hx.1 (by rintro rfl; exact hg ha)
  have hr : x < b := lt_of_le_of_ne hx.2 (by rintro rfl; exact hg le_rfl)
  have hv := (hmax.isLocalMax (Icc_mem_nhds hp hr)).hasDerivAt_eq_zero (hd _ hx)
  have ht : Icc 0 x ⊆ Icc 0 b := Icc_subset_Icc_right hr.le
  exact ⟨x,⟨hp,hr.le⟩,hv,(left_second hp (fun _ h => hd _ (ht h)) (hc _ hx).hasDerivAt
    (fun _ h => hmax (ht h)) hv.le).2,fun _ h => hmax h⟩

theorem Last.crest (h : p.Last q l ν) (hg : 0 ≤ γ) (hu : UpperFalls p.S γ (p.U 0))
    (hv : ∀ y ∈ Ioc (q.U l) (q.U 0), γ*(y-q.U l) < q.W y)
    (hp : ∀ u ∈ Ioc 0 (p.U 0), DifferentiableAt ℝ p.S u)
    (hq : ∀ u ∈ Ioc 0 (q.U 0), DifferentiableAt ℝ q.S u) :
    ∃ i j, p.Crest q l ν i j := by
  obtain ⟨b,hb,hi,hj,he,hd⟩ := h.down hg hu hv
  have hν := h.nu
  let X := fun t => p.U l+t
  let Y := fun t => q.U l+t/ν
  have hX (t : ℝ) : HasDerivAt X 1 t := (hasDerivAt_id' t).const_add _
  have hY (t : ℝ) : HasDerivAt Y (1/ν) t := ((hasDerivAt_id' t).div_const _).const_add _
  have hx (t : ℝ) (ht : t ∈ Icc 0 b) : X t ∈ Ioc 0 (p.U 0) :=
    ⟨add_pos_of_pos_of_nonneg (p.Umem h.mem).1 ht.1,(add_le_add_right ht.2 _).trans hi⟩
  have hy (t : ℝ) (ht : t ∈ Icc 0 b) : Y t ∈ Ioc 0 (q.U 0) :=
    ⟨add_pos_of_pos_of_nonneg (q.Umem h.mem).1 (div_nonneg ht.1 hν.le),
      (add_le_add_right (div_le_div_of_nonneg_right ht.2 hν.le) _).trans hj⟩
  let W := fun t => ν*q.W (Y t)-p.W (X t)
  let U := fun t => q.S (Y t)-p.S (X t)
  have hf (t : ℝ) (ht : t ∈ Icc 0 b) : HasDerivAt W (U t) t := by
    apply ((((q.slope _ (hy _ ht)).comp t (hY t)).const_mul ν).sub
      ((p.slope _ (hx _ ht)).comp t (hX t))).congr_deriv
    unfold U; field_simp
  have hf' (t : ℝ) (ht : t ∈ Icc 0 b) :
      HasDerivAt U (deriv q.S (Y t)/ν-deriv p.S (X t)) t := by
    apply (((hq _ (hy _ ht)).hasDerivAt.comp t (hY t)).sub
      ((hp _ (hx _ ht)).hasDerivAt.comp t (hX t))).congr_deriv
    ring
  have hb' : W b = 0 := sub_eq_zero.mpr he.symm
  have hh : W 0 ≤ W b := by
    rw [hb']
    simpa only [W,X,Y,zero_div,add_zero,sub_nonpos] using h.force
  obtain ⟨t,ht,hs,hu',hw⟩ := crest_point hb hf (fun t ht => (hf' t ht).differentiableAt)
    hh (sub_nonpos.mpr hd)
  have hz := Ioc_subset_Icc_self ht
  have hpos : 0 ≤ W t := hb'.symm.trans_le (hw _ (right_mem_Icc.mpr hb.le))
  rw [(hf' t hz).deriv,sub_nonpos,div_le_iff₀ hν,mul_comm] at hu'
  refine ⟨X t,Y t,h,⟨lt_add_of_pos_right _ ht.1,(hx t hz).2⟩,
    ⟨lt_add_of_pos_right _ (div_pos ht.1 hν),(hy t hz).2⟩,?_,sub_nonneg.mp hpos,
    (sub_eq_zero.mp hs).symm,hu',?_,?_⟩
  · unfold X Y; field_simp; ring
  · refine ⟨b-t,sub_nonneg.mpr ht.2,?_⟩
    rw [show X t+(b-t) = p.U l+b by unfold X; ring,
      show Y t+(b-t)/ν = q.U l+b/ν by unfold Y; ring]
    exact ⟨hi,hj,he,hd⟩
  intro x hx'
  exact hw x ⟨hx'.1,(by unfold X at hx'; linarith [ht.2,hx'.2])⟩

variable {i j : ℝ}

theorem Crest.height (h : p.Crest q l ν i j) : ν*j < i := by
  linarith only [h.aligned,h.toLast.offset]

theorem Crest.witness (h : p.Crest q l ν i j)
    {K L : ℝ → ℝ} (hp : p.Primitive K) (hq : q.Primitive L) :
    ν^2*L j - K i < (i-p.U l)*(ν*q.W j-p.W i) := by
  let b := i-p.U l
  have hb : 0 < b := sub_pos.mpr h.left.1
  have hν := h.nu
  let X := fun t => p.U l+t
  let Y := fun t => q.U l+t/ν
  have hX : X b = i := by unfold X b; ring
  have hY : Y b = j := by unfold Y b; rw [h.aligned,mul_div_cancel_left₀ _ hν.ne']; ring
  have hd (t : ℝ) : HasDerivAt X 1 t := (hasDerivAt_id' t).const_add _
  have hd' (t : ℝ) : HasDerivAt Y (1/ν) t := ((hasDerivAt_id' t).div_const _).const_add _
  have hx : StrictMono X := fun _ _ h => add_lt_add_right h _
  have hy : StrictMono Y := fun _ _ h => add_lt_add_right (div_lt_div_of_pos_right h hν) _
  have hlo : 0 < X 0 := by simpa [X] using (p.Umem h.mem).1
  have hhi : 0 < Y 0 := by simpa [Y] using (q.Umem h.mem).1
  have hc : X b ≤ p.U 0 := hX.trans_le h.left.2
  have hc' : Y b ≤ q.U 0 := hY.trans_le h.right.2
  let f := fun t => ν^2*L (Y t)-K (X t)
  have hf : ContinuousOn f (Icc 0 b) :=
    (continuousOn_const.mul (hq.cont.comp (fun t _ => (hd' t).continuousAt.continuousWithinAt)
      (fun _ h => ⟨hhi.le.trans (hy.monotone h.1),(hy.monotone h.2).trans hc'⟩))).sub
      (hp.cont.comp (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun _ h => ⟨hlo.le.trans (hx.monotone h.1),(hx.monotone h.2).trans hc⟩))
  have hv (t : ℝ) (ht : t ∈ Ioo 0 b) : HasDerivAt f (ν*q.W (Y t)-p.W (X t)) t := by
    have he := hp.diff _ ⟨hlo.trans (hx ht.1),(hx ht.2).trans_le hc⟩
    have hi := hq.diff _ ⟨hhi.trans (hy ht.1),(hy ht.2).trans_le hc'⟩
    apply (((hi.comp t (hd' t)).const_mul (ν^2)).sub (he.comp t (hd t))).congr_deriv
    field_simp
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f _ hb hf hv
  have hm := h.before t (Ioo_subset_Icc_self ht)
  change ν*q.W (Y t)-p.W (X t) ≤ _ at hm
  rw [he,sub_zero,div_le_iff₀ hb] at hm
  simp only [f,hX,hY] at hm
  simp only [X,Y,zero_div,add_zero,b] at hm
  linarith only [hm,h.toLast.potential hp hq]

end Wave
end
end FourCycles.Response.Order
