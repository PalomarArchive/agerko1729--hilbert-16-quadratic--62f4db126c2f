module

public import FourCycles.Normal
public import FourCycles.Multiplicity
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

/-!
# Neutral variation comparison (Lemma 5.12)

We isolate the hypotheses on normalized wing profiles and the
pole-subtracted integrals. The argument works equally for
a finite difference and a first variation. The representation of
the displacement variations by these integrals remains an input.
-/

open Set Filter MeasureTheory
open scoped Topology

namespace FourCycles.Variation

noncomputable section

/-- Affine direction and auxiliary polynomial of Lemma 5.12. -/
def Y (p : Params) (z : Plane) : Plane :=
  (-p.q * z.1 + (1 - 2 * p.q) * p.C * z.2, (1 + p.q) * p.t)

def lam (p : Params) := ((1+p.q) * p.t^2 - p.j) / p.A

def B (p : Params) : Poly := ⟨0,1,p.C,p.q*p.t,lam p,(1+p.q)*p.t^2⟩
def b₀ (p : Params) := 2*p.q*lam p - (1+p.q)*p.t

/-- Determinant identity for the physical vector field. -/
theorem determinant (p : Params) (hA : p.A ≠ 0) (hq : 1+2*p.q ≠ 0) (z : Plane) :
    let F := p.field.eval z
    F.2 * (Y p z).1 - F.1 * (Y p z).2 =
      F.1 * (B p).dx z + F.2 * (B p).dy z - p.field.trace z * (B p).eval z +
        b₀ p * F.2 - p.R p.A / p.A * z.2 * (1 + z.2) := by
  rw [p.R_at_A hA hq, p.field_eval]
  simp only [Y, B, b₀, lam, Field.trace, Params.field, Poly.dx, Poly.dy,
    Poly.eval, Params.t]
  field_simp [hq, mul_comm p.q 2]
  ring

def pole (p : Params) (y : ℝ) := y ^ (1 - 2*p.q) / (y-p.A)

def kernel (p : Params) (y : ℝ) :=
  - y ^ (-2*p.q) * (2*p.q*y + (1-2*p.q)*p.A) / (y-p.A)^2

theorem pole_deriv (p : Params) {y : ℝ} (hy : 0 < y) (hA : y ≠ p.A) :
    HasDerivAt (pole p) (kernel p y) y := by
  have h := (Real.hasDerivAt_rpow_const (p := 1-2*p.q) (Or.inl hy.ne')).div
    ((hasDerivAt_id y).sub_const p.A) (sub_ne_zero.mpr hA)
  have e : y^(1-2*p.q) = y * y^(-2*p.q) := by
    rw [show 1-2*p.q = 1 + (-2*p.q) by ring, Real.rpow_add hy, Real.rpow_one]
  convert! h using 1
  simp only [kernel, id_eq, e, show 1-2*p.q-1 = -2*p.q by ring]
  ring

theorem kernel_neg (p : Params) (h : p.admissible) {y : ℝ} (hy : 0 < y) (ha : y ≠ p.A) :
    kernel p y < 0 := by
  have hq : 0 < p.q := h.2.1.1
  have hk : 0 < 1 - 2*p.q := by linarith [h.2.1.2.1]
  have hp := h.1
  apply div_neg_of_neg_of_pos _ (sq_pos_of_ne_zero (sub_ne_zero.mpr ha))
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (Real.rpow_pos_of_pos hy _)) (by positivity)

def density (p : Params) (G : ℝ → ℝ) (y : ℝ) := y ^ (-1-2*p.q) * G y

def integrand (p : Params) (Δ : ℝ → ℝ) (y : ℝ) := kernel p y * (Δ y - Δ p.A)

def functional (p : Params) (Δ : ℝ → ℝ) := ∫ y in Ioi 0, integrand p Δ y

/-- The two-sided height order is imposed on the normalized variation
on the open projection. The extension need only be nonnegative almost
everywhere off this interval. -/
structure Profile (p : Params) where
  l : ℝ
  r : ℝ
  G : ℝ → ℝ
  Δ : ℝ → ℝ
  left_pos : 0 < l
  section_mem : p.A ∈ Ioo l r
  inside : ∀ y ∈ Ioo l r, 0 < G y
  greatest : ∀ y ∈ Ioo l r, G y ≤ G p.A
  inner : StrictAntiOn (fun y => Δ y / G y) (Ioc l p.A)
  outer : StrictMonoOn (fun y => Δ y / G y) (Ico p.A r)
  outside : ∀ᵐ y ∂volume.restrict (Ioi 0), y ∉ Ioo l r → 0 ≤ Δ y
  mass_integrable : IntegrableOn (density p Δ) (Ioi 0)
  mass_zero : (∫ y in Ioi 0, density p Δ y) = 0
  pole_integrable : IntegrableOn (integrand p Δ) (Ioi 0)

variable {p : Params}

private lemma positive_integral {f : ℝ → ℝ} {l u : ℝ} (hl : 0 < l) (hu : l < u)
    (hf : IntegrableOn f (Ioi 0)) (hn : ∀ᵐ y ∂volume.restrict (Ioi 0), 0 ≤ f y)
    (hp : ∀ y ∈ Ioo l u, 0 < f y) : 0 < ∫ y in Ioi 0, f y := by
  apply (setIntegral_pos_iff_support_of_nonneg_ae hn hf).mpr
  have hv : 0 < volume (Ioo l u) := by simpa using hu
  refine hv.trans_le (measure_mono ?_)
  exact fun y hy => ⟨(hp y hy).ne',hl.trans hy.1⟩

theorem Profile.ratio_min (pr : Profile p) {y : ℝ} (hy : y ∈ Ioo pr.l pr.r) (hn : y ≠ p.A) :
    pr.Δ p.A / pr.G p.A < pr.Δ y / pr.G y := by
  rcases lt_or_gt_of_ne hn with hl | hu
  · exact pr.inner ⟨hy.1,hl.le⟩ ⟨pr.section_mem.1,le_rfl⟩ hl
  · exact pr.outer ⟨le_rfl,pr.section_mem.2⟩ ⟨hu.le,hy.2⟩ hu

/-- The zero total mass forces a strictly negative value at the section. -/
theorem Profile.at_section (pr : Profile p) : pr.Δ p.A < 0 := by
  by_contra! hz
  have hp (y : ℝ) (hy : y ∈ Ioo pr.l pr.r) (hn : y ≠ p.A) : 0 < pr.Δ y := by
    have hd := (div_nonneg hz (pr.inside _ pr.section_mem).le).trans_lt (pr.ratio_min hy hn)
    exact (div_pos_iff_of_pos_right (pr.inside y hy)).mp hd
  have hn : ∀ᵐ y ∂volume.restrict (Ioi 0), 0 ≤ density p pr.Δ y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, pr.outside] with y hy ho
    apply mul_nonneg (Real.rpow_pos_of_pos hy _).le
    by_cases hv : y ∈ Ioo pr.l pr.r
    · rcases eq_or_ne y p.A with rfl|hne
      · exact hz
      · exact (hp _ hv hne).le
    · exact ho hv
  have hi := positive_integral pr.left_pos pr.section_mem.1 pr.mass_integrable hn
    (fun y hy => mul_pos (Real.rpow_pos_of_pos (pr.left_pos.trans hy.1) _)
      (hp y ⟨hy.1,hy.2.trans pr.section_mem.2⟩ hy.2.ne))
  exact hi.ne' pr.mass_zero

theorem Profile.strict_min (pr : Profile p) {y : ℝ} (hy : y ∈ Ioo pr.l pr.r)
    (hn : y ≠ p.A) : pr.Δ p.A < pr.Δ y := by
  have hs := pr.inside p.A pr.section_mem
  have ha := (div_neg_of_neg_of_pos pr.at_section hs).le
  have hl := mul_le_mul_of_nonpos_left (pr.greatest _ hy) ha
  rw [div_mul_cancel₀ _ hs.ne'] at hl
  exact hl.trans_lt ((lt_div_iff₀ (pr.inside y hy)).mp (pr.ratio_min hy hn))

/-- Strict sign after removing the double pole (Lemma 5.12). -/
theorem Profile.negative (pr : Profile p) (h : p.admissible) : functional p pr.Δ < 0 := by
  have neg (y : ℝ) (hy : 0 < y) (hA : y ≠ p.A) (hd : pr.Δ p.A < pr.Δ y) :
      0 < -integrand p pr.Δ y :=
    neg_pos.mpr (mul_neg_of_neg_of_pos (kernel_neg p h hy hA) (sub_pos.mpr hd))
  have hn : ∀ᵐ y ∂volume.restrict (Ioi 0), 0 ≤ -integrand p pr.Δ y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae (volume.ae_ne p.A),
      pr.outside] with y hy hne ho
    apply le_of_lt
    apply neg y hy hne
    by_cases hv : y ∈ Ioo pr.l pr.r
    · exact pr.strict_min hv hne
    · exact pr.at_section.trans_le (ho hv)
  have hi := positive_integral pr.left_pos pr.section_mem.1 pr.pole_integrable.neg hn
    (fun y hy => neg y (pr.left_pos.trans hy.1) hy.2.ne
      (pr.strict_min ⟨hy.1,hy.2.trans pr.section_mem.2⟩ hy.2.ne))
  simpa only [Pi.neg_apply, integral_neg, neg_pos, functional] using hi

/-- The weight gap on each wing is the difference of exponentials of
the ordered passage times, with the common exterior weight factored out. -/
def gap (te : ℝ) (first last : ℝ → ℝ) (y : ℝ) :=
  Real.exp (-te) * (Real.exp (last y) - Real.exp (first y))

/-- Representation of the horizontal variation by a positive multiple
of the projected wing mass. -/
structure Mass (p : Params) where
  l : ℝ
  r : ℝ
  te : ℝ
  first : ℝ → ℝ
  last : ℝ → ℝ
  left_pos : 0 < l
  interval : l < r
  ordered : ∀ y ∈ Ioo l r, first y < last y
  integrable : IntegrableOn (density p (gap te first last)) (Ioo l r)

def Mass.total (m : Mass p) :=
  ∫ y in Ioo m.l m.r, density p (gap m.te m.first m.last) y

theorem Mass.positive (m : Mass p) : 0 < m.total := by
  have hh (y : ℝ) (hy : y ∈ Ioo m.l m.r) :
      0 < density p (gap m.te m.first m.last) y :=
    mul_pos (Real.rpow_pos_of_pos (m.left_pos.trans hy.1) _)
      (mul_pos (Real.exp_pos _) (sub_pos.mpr (Real.exp_lt_exp.mpr (m.ordered y hy))))
  apply (setIntegral_pos_iff_support_of_nonneg_ae _ m.integrable).mpr
  · have hv : 0 < volume (Ioo m.l m.r) := by simpa using m.interval
    exact hv.trans_le (measure_mono (fun y hy => ⟨(hh y hy).ne',hy⟩))
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact (hh y hy).le

theorem coefficient_pos (h : p.admissible) : 0 < -p.R p.A / p.A :=
  div_pos ((div_pos_iff_of_pos_right (by linarith [h.1] : 0 < 1+p.A)).mp h.2.2.1) h.1

open Restoration

/-- Representation and order hypotheses needed to use the integral
comparison. In the derivative formula, the positive factor permits a
change of outward section coordinate. -/
structure Data (D : Family) (p : Params) (L R : ℝ) : Prop where
  horizontal : ∀ x, Neutral (slice D 0) L R x →
    ∃ (m : Mass p) (c : ℝ), 0 < c ∧ Db D x = c * m.total
  finite : ∀ x y, Neutral (slice D 0) L R x → Neutral (slice D 0) L R y → x < y →
    ∃ v : Profile p, ratio D y - ratio D x = (-p.R p.A / p.A) * functional p v.Δ
  infinitesimal : ∀ x, Triple (slice D 0) L R x → 0 < iteratedDeriv 3 (slice D 0) x →
    ∃ (v : Profile p) (c : ℝ), 0 < c ∧
      deriv (ratio D) x = c * (-p.R p.A / p.A) * functional p v.Δ

variable {D : Family} {L R : ℝ}

theorem Data.pos (v : Data D p L R) (x : ℝ) (hx : Neutral (slice D 0) L R x) :
    0 < Db D x := by
  obtain ⟨m,c,hc,he⟩ := v.horizontal x hx
  rw [he]
  exact mul_pos hc m.positive

theorem Data.order (v : Data D p L R) (h : p.admissible) (x y : ℝ)
    (hx : Neutral (slice D 0) L R x) (hy : Neutral (slice D 0) L R y) (hxy : x < y) :
    ratio D y < ratio D x := by
  obtain ⟨g,he⟩ := v.finite x y hx hy hxy
  rw [← sub_neg,he]
  exact mul_neg_of_pos_of_neg (coefficient_pos h) (g.negative h)

theorem Data.falling (v : Data D p L R) (h : p.admissible) (x : ℝ)
    (hx : Triple (slice D 0) L R x) (hp : 0 < iteratedDeriv 3 (slice D 0) x) :
    deriv (ratio D) x < 0 := by
  obtain ⟨g,c,hc,he⟩ := v.infinitesimal x hx hp
  rw [he]
  exact mul_neg_of_pos_of_neg (mul_pos hc (coefficient_pos h)) (g.negative h)

theorem Data.splittingData (v : Data D p L R) (h : p.admissible)
    (hc : ∀ r ∈ Icc L R, ContDiffAt ℝ 3 D (r, 0))
    (hl : slice D 0 L < 0) (hr : slice D 0 R ≠ 0)
    (hm : FourCountingMultiplicity (slice D 0) L R) : SplittingData D L R :=
  ⟨hc,hl,hr,hm,v.pos,v.order h,v.falling h⟩

end
end FourCycles.Variation
