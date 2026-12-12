module

public import FourCycles.WaveWeighted

@[expose] public section

/-! # Failed speed order forces a slope contact on the displaced line (§11.4) -/

noncomputable section
open Set
namespace FourCycles.Response.Order.Wave
variable {r l ν γ : ℝ} {p q : Wave r}

theorem Last.cross_line (h : p.Last q l ν)
    (hq : γ ≤ 1/4)
    (lhs : ∀ i ∈ Ioc 0 (p.U 0), DifferentiableAt ℝ p.S i)
    (cap : ∀ j ∈ Icc (q.U l) (q.U 0), q.S j ≤ γ)
    (falls : ∀ i ∈ Icc (p.U l) (p.U 0), p.S i = γ → deriv p.S i < 0) :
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
  have hcross : Excursion.Crossings (I.flight p) (E.flight q) := by
    refine ⟨fun _ ht => (I.fd (Ioc_subset_Icc_self ht)).differentiableAt,
      fun _ ht => (E.fd (Ioc_subset_Icc_self ht)).differentiableAt,?_⟩
    intro x hx he
    have hi : x ∈ Icc 0 (I.h p) := ⟨hx.1.le,hx.2.trans (min_le_left _ _)⟩
    have hr : x ∈ Icc 0 (E.h q) := ⟨hx.1.le,hx.2.trans (min_le_right _ _)⟩
    rw [(I.fd hi).deriv,(E.fd hr).deriv]
    have ht := (I.inside hi).2
    simp only [Cut.force,Cut.x,I,E,one_mul,div_one] at he ht ⊢
    exact hn x hx.1 ht (E.inside hr).2 he
  have ht := hcross.duration hm (by
    intro x hx he y hy
    have h₁ : x ∈ Icc 0 (I.h p) := ⟨hx.1.le,hx.2.le.trans (min_le_left _ _)⟩
    have h₂ : x ∈ Icc 0 (E.h q) := ⟨hx.1.le,hx.2.le.trans (min_le_right _ _)⟩
    have h₃ : y ∈ Icc 0 (I.h p) := ⟨(hx.1.trans hy.1).le,hy.2⟩
    have hv := hcross.crossing x (Ioo_subset_Ioc_self hx) he
    rw [(I.fd h₁).deriv,(E.fd h₂).deriv] at hv
    rw [(I.fd h₃).deriv]
    have hx' : p.U l ≤ I.x p x := by simp only [Cut.x,I,div_one]; linarith [hx.1]
    have hsub : Icc (I.x p x) (I.x p y) ⊆ Ioc 0 (p.U 0) := fun _ h' =>
      ⟨(I.inside h₁).1.trans_le h'.1,h'.2.trans (I.inside h₃).2⟩
    have hstart : q.U l ≤ E.x q x := by
      change q.U l ≤ q.U l+x/ν
      exact le_add_of_nonneg_right (div_pos hx.1 h.nu).le
    refine le_trans ?_ hq
    refine (falls_below ((I.mono p) hy.1) (fun t ht => (lhs t (hsub ht)).hasDerivAt) ?_
      (hv.le.trans (cap _ ⟨hstart,(E.inside h₂).2⟩))).le
    intro t hh he
    exact falls _ ⟨hx'.trans hh.1,(hsub hh).2⟩ he)
  rw [I.duration,E.duration] at ht
  exact lt_irrefl l ht

theorem Last.slope_contact (h : p.Last q l ν)
    (hq : γ ≤ 1/4)
    (lhs : ∀ i ∈ Ioc 0 (p.U 0), DifferentiableAt ℝ p.S i)
    (rhs : ∀ j ∈ Ioc 0 (q.U 0), DifferentiableAt ℝ q.S j)
    (cap : ∀ j ∈ Icc (q.U l) (q.U 0), q.S j ≤ γ)
    (falls : ∀ i ∈ Icc (p.U l) (p.U 0), p.S i = γ → deriv p.S i < 0) :
    ∃ i ∈ Icc (p.U l) (p.U 0), ∃ j ∈ Icc (q.U l) (q.U 0),
      i-ν*j = p.U l-ν*q.U l ∧ p.S i = q.S j ∧ deriv q.S j ≤ ν*deriv p.S i := by
  obtain ⟨u,hu,hp,hq,hW,hS⟩ := h.cross_line hq lhs cap falls
  by_contra! hn
  let I := fun x => p.U l+x
  let J := fun x => q.U l+x/ν
  let W := fun x => p.W (I x)-ν*q.W (J x)
  let S := fun x => p.S (I x)-q.S (J x)
  let D := fun x => deriv p.S (I x)-deriv q.S (J x)/ν
  have hν := h.nu
  have hi {x : ℝ} (hx : x ∈ Icc 0 u) : I x ∈ Icc (p.U l) (p.U 0) :=
    ⟨le_add_of_nonneg_right hx.1,(add_le_add_right hx.2 _).trans hp⟩
  have hj {x : ℝ} (hx : x ∈ Icc 0 u) : J x ∈ Icc (q.U l) (q.U 0) :=
    ⟨le_add_of_nonneg_right (div_nonneg hx.1 hν.le),
      (add_le_add_right (div_le_div_of_nonneg_right hx.2 hν.le) _).trans hq⟩
  have hi' {x : ℝ} (hx : x ∈ Icc 0 u) : I x ∈ Ioc 0 (p.U 0) :=
    ⟨(p.Umem h.mem).1.trans_le (hi hx).1,(hi hx).2⟩
  have hj' {x : ℝ} (hx : x ∈ Icc 0 u) : J x ∈ Ioc 0 (q.U 0) :=
    ⟨(q.Umem h.mem).1.trans_le (hj hx).1,(hj hx).2⟩
  have hI (x : ℝ) : HasDerivAt I 1 x := (hasDerivAt_id x).const_add _
  have hJ (x : ℝ) : HasDerivAt J (1/ν) x := ((hasDerivAt_id x).div_const ν).const_add _
  have hw (x : ℝ) (hx : x ∈ Icc 0 u) : HasDerivAt W (S x) x := by
    apply (((p.slope _ (hi' hx)).comp x (hI x)).sub
      (((q.slope _ (hj' hx)).comp x (hJ x)).const_mul ν)).congr_deriv
    unfold S
    field_simp
  have hs (x : ℝ) (hx : x ∈ Icc 0 u) : HasDerivAt S (D x) x := by
    apply (((lhs _ (hi' hx)).hasDerivAt.comp x (hI x)).sub
      ((rhs _ (hj' hx)).hasDerivAt.comp x (hJ x))).congr_deriv
    unfold D
    ring
  have hd (x : ℝ) (hx : x ∈ Icc 0 u) (he : S x = 0) : D x < 0 := by
    have hline : I x-ν*J x = p.U l-ν*q.U l := by unfold I J;field_simp;ring
    have hh := hn _ (hi hx) _ (hj hx) hline (sub_eq_zero.mp he)
    exact sub_neg.mpr ((lt_div_iff₀ hν).mpr (by linarith only [hh]))
  have ha : 0 ≤ W 0 := by simpa only [W,I,J,add_zero,zero_div,sub_nonneg] using h.force
  have hb : W u = 0 := sub_eq_zero.mpr hW
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope W S hu
    (fun _ hx => (hw _ hx).continuousAt.continuousWithinAt) (fun _ hx => hw _ (Ioo_subset_Icc_self hx))
  have hneg : S x ≤ 0 := by rw [he,hb];exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have hh := falls_below hx.2 (fun t ht => hs t ⟨hx.1.le.trans ht.1,ht.2⟩)
    (fun t ht => hd t ⟨hx.1.le.trans ht.1,ht.2⟩) hneg
  exact (sub_nonneg.mpr hS).not_gt hh

end FourCycles.Response.Order.Wave
