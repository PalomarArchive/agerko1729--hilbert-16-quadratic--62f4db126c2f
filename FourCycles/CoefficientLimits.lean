module

public import FourCycles.CommonWidths
public import FourCycles.Maximum
public import FourCycles.LimitEquilibrium

@[expose] public section

/-!
# Coefficients at the supremum (Lemma 5.5 and (5.14))

For the lower bound on β it suffices to find one nonrepelling
match between two cycles. Dilation then gives a two-position
slope inequality, without tracking the ordinal number of a cycle.
-/

namespace FourCycles
open Set Filter
open scoped Topology
noncomputable section

theorem Params.range_of_angular {p : Params} (h : p.angular) (ha : 0 < p.A) : p.saddleRange :=
  p.saddleRange_of_positive ha h.1 (by linarith [h.2.1])

open Oblique.Paired in
theorem Oblique.Paired.D_limit {p : Params} (hp : p.admissible) :
    Oblique.Paired.D p < 32/125 := by
  obtain ⟨_,hk,_,_,hd,hp'⟩ := ranges p hp
  have he : d p < 6/5 := by unfold d at hp' ⊢; linarith
  unfold D
  linarith only [pow_lt_pow_left₀ he hd.le (show 3 ≠ 0 by norm_num)]

theorem beta_of_gap {p : Params} (hp : p.admissible) (hg : Oblique.Paired.gap p) :
    (1+p.A)*125*p.k*p.θ/32 < p.β := by
  obtain ⟨l,r,hl,hlp,hpr,hr,he⟩ := hg
  obtain ⟨hm,_,hu⟩ := Oblique.Paired.mean_bounds p hp hl hlp hpr hr
  have hA := hp.1
  have hβ := hp.2.1.2.2.2.trans hp.2.2.2.1
  have hk := (Oblique.Paired.ranges p hp).1
  have hα := hp.2.2.1
  have hθ : p.θ < p.β * Oblique.Paired.mean p p.f l r :=
    (lt_add_of_pos_right _ (mul_pos (div_pos hα hA) hm)).trans_le he
  have hv : 1-p.p = 1/(1+p.A) := by unfold Params.p; field_simp; ring
  have ht : p.k * p.θ < (1-p.p)*Oblique.Paired.D p*p.β := by
    linarith only [mul_lt_mul_of_pos_left hθ hk,mul_lt_mul_of_pos_right hu hβ]
  rw [hv,one_div_mul_eq_div,div_mul_eq_mul_div,lt_div_iff₀ (by linarith)] at ht
  linarith only [ht,mul_lt_mul_of_pos_right (Oblique.Paired.D_limit hp) hβ]

theorem beta_of_four {p : Params} (hp : p.admissible) (hf : p.four) :
    (1+p.A)*125*p.k*p.θ/32 < p.β := by
  have hr := Params.range_of_angular hp.2.1 hp.1
  obtain ⟨z,hz⟩ := Saddle.short_of_four p hr hf
  apply beta_of_gap hp
  exact z.gap_of_short hr (by linarith [hp.2.1.1]) (Oblique.Paired.ranges p hp).1 hp.2.2.1 hz

/-- Closed coefficient region of a fixed angular slice. -/
structure LimitBounds (p : Params) : Prop where
  angular : p.angular
  A : 2 ≤ p.A
  α : 0 ≤ p.α
  β : (1+p.A)*125*p.k*p.θ/32 ≤ p.β
  star : p.pStar ≤ p.p
  residue : p.f p.p * p.β ≤ p.θ

theorem LimitBounds.bounds {p : Params} (h : LimitBounds p) : Confinement.Bounds p :=
  Confinement.bounds_of_beta_estimate p h.angular (by linarith [h.A]) h.star h.α h.β

theorem LimitBounds.β_gt {p : Params} (h : LimitBounds p) : p.θ < p.β :=
  (lt_mul_of_one_lt_left h.angular.2.2.2 (by linarith [h.A])).trans_le h.bounds.2.2.2

theorem LimitBounds.ratio {p : Params} (h : LimitBounds p) : p.f p.p ≤ p.θ/p.β :=
  (le_div_iff₀ (h.angular.2.2.2.trans h.β_gt)).mpr h.residue

theorem bounds_of_four {p : Params} (hp : p.admissible) (hf : p.four) : LimitBounds p :=
  ⟨hp.2.1,(p.A_gt hp).le,hp.2.2.1.le,(beta_of_four hp hf).le,hp.2.2.2.2.1.le,
    ((lt_div_iff₀ (hp.2.1.2.2.2.trans hp.2.2.2.1)).mp hp.2.2.2.2.2).le⟩

theorem bounds_of_closure {p : Params} (h : p.affine ∈ closure (competitors p.q p.C)) :
    LimitBounds p := by
  let X := sliceParams p.q p.C
  have h₀ : X p.affine = p := rfl
  have hf : ∃ᶠ v in 𝓝 p.affine, LimitBounds (X v) :=
    (mem_closure_iff_frequently.mp h).mono (fun _ hv => bounds_of_four hv.1 hv.2)
  have bound (u v : Params → ℝ) (hu : ContinuousAt (u ∘ X) p.affine)
      (hv : ContinuousAt (v ∘ X) p.affine) (hh : ∀ t, LimitBounds t → u t ≤ v t) : u p ≤ v p := by
    by_contra! hn
    obtain ⟨t,ht,he⟩ := (hf.and_eventually (hv.eventually_lt hu hn)).exists
    exact he.not_ge (hh _ ht)
  obtain ⟨v,hv⟩ := hf.exists
  have h₁ : p.angular := hv.angular
  have hA : ContinuousAt (fun v => (X v).A) p.affine := continuousAt_fst
  have ha : 2 ≤ p.A := bound _ _ continuousAt_const hA (fun _ ht => ht.A)
  have hpos : 0 < p.A := by linarith
  have hk := p.k_gt h₁.2.1
  have hq := h₁.1
  have hR (z : AffineCoeffs → ℝ) (hz : ContinuousAt z p.affine) (hn : z p.affine ≠ 0) :
      ContinuousAt (fun v => (X v).R (z v)) p.affine := by
    dsimp only [Params.R,Params.xNull,X,sliceParams]
    fun_prop (disch := positivity)
  have hc : ContinuousAt (fun v => (X v).α) p.affine :=
    (hR _ hA hpos.ne').neg.div (continuousAt_const.add hA) (by change 1+p.A ≠ 0; positivity)
  have hd : ContinuousAt (fun v => (X v).β) p.affine :=
    (hR (fun _ => -1) continuousAt_const (by norm_num)).div (continuousAt_const.add hA)
      (by change 1+p.A ≠ 0; positivity)
  have he : ContinuousAt (fun v => (X v).p) p.affine :=
    hA.div (continuousAt_const.add hA) (by change 1+p.A ≠ 0; positivity)
  refine ⟨h₁,ha,bound (fun _ => 0) Params.α continuousAt_const hc (fun _ ht => ht.α),
    bound (fun r => (1+r.A)*125*r.k*r.θ/32) Params.β ?_ hd (fun _ ht => ht.β),
    bound Params.pStar Params.p continuousAt_const he (fun _ ht => ht.star),
    bound (fun r => r.f r.p * r.β) Params.θ ?_ continuousAt_const (fun _ ht => ht.residue)⟩
  · change ContinuousAt (fun v => (1+(X v).A)*125*p.k*p.θ/32) p.affine
    fun_prop
  change ContinuousAt (fun v => p.f (X v).p * (X v).β) p.affine
  unfold Params.f
  fun_prop

theorem Extremal.bounds {p : Params} (h : Extremal p) : LimitBounds p :=
  bounds_of_closure h.approx

end
end FourCycles
