module

public import FourCycles.CubicMeasured
public import FourCycles.CubicMoment

@[expose] public section

/-!
# A pointwise description of the ordinary fit

Includes the neutral value and the clipped data. H and J are the
symmetric and skew parts of the endpoint values and B comes
from the first response. Neutral data may use A = H.
-/

noncomputable section
namespace FourCycles.Cubic.Short

open Set Closure

abbrev H := Strip.H
abbrev J := Strip.K
def B (t z T : ℝ) := Chart.K (Motion.E t) (Motion.M t) z T

def cap (t w T : ℝ) := Strip.maxSize (t,w,T)

def size (t w T : ℝ) := Motion.size (t,w,T)

def controlled (H J B A : ℝ) :=
  let b := B+J
  let δ := H-A
  let s := 3*J-2*B
  A ≤ 2 → 1/2 ≤ H → H ≤ 2 → |b| ≤ 1/4 →
    |b*δ| ≤ 100*|s|+2*|b|^3 ∧
    (0 ≤ b → 2*b^2 ≤ δ → 0 ≤ s) ∧
    (1/2 ≤ A → |s| ≤ 480*|b| * (|δ|+2*b^2))

structure Fit (t z T G w A : ℝ) : Prop where
  positive : 0 < w
  upper : w < 1
  raised : z ≤ w
  range : w ≤ zStar t ∨ w ≤ Strip.zZero t ∧ T ≤ zeroT t w
  scale : 0 < A ∧ A ≤ cap t w T
  estimate : controlled (H t w) (J t w) (B t w T) A
  branch : w = z ∨ 3*J t w-2*B t w T = 0 ∨
    (0 ≤ B t w T+J t w ∧ B t w T = 3*w*A) ∨ A = cap t w T
  value : G = Strip.responseAt (t,w,T) A

variable {t z w T G A : ℝ}

theorem strip_control (h : (t,w,T) ∈ Strip.strip) :
    controlled (H t w) (J t w) (B t w T) (size t w T) := by
  obtain ⟨m⟩ := h.1.exists_match
  rw [show size t w T = m.c.a₀ from m.size_eq]
  exact Moment.estimate m

theorem on_strip (h : (t,w,T) ∈ Strip.strip) (ht : 0 < t)
    (hw : z ≤ w) (hv : G = Motion.response (t,w,T))
    (he : w = z ∨ (w < zStar t ∧ Chart.Edge.pole.Hit (Motion.E t) (Motion.M t) w T) ∨
      Affine.Hit t w T) : Fit t z T G w (size t w T) := by
  obtain ⟨m⟩ := h.1.exists_match
  have hp := m.c.z_pos
  have hu := m.c.z_lt_one
  have hh := Strip.size_bounds h
  refine ⟨hp,hu,hw,?_,hh,strip_control h,?_,hv.trans (Strip.response_at hp hu)⟩
  · rcases (Strip.allowed ht).mp h with hl|hr
    · exact Or.inl hl.1.2.le
    · exact Or.inr ⟨hr.1.2.le,hr.2.2.le⟩
  rcases he with hl|⟨hl,he⟩|he
  · exact Or.inl hl
  · have ha : Chart.d w*(3*w*size t w T - B t w T) = 0 := he.2
    have hb := (sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_left (Chart.scale_pos hp hu).ne')).symm
    have hj : 0 < J t w := by
      have hs := (Strip.signs ht hp.le hu).1.mpr hl
      exact (div_pos_iff_of_pos_right m.H_pos).mp hs
    have hA : 0 < size t w T := hh.1
    exact Or.inr (Or.inr (Or.inl ⟨by rw [hb]; positivity,hb⟩))
  right; right; right
  have ha : Chart.d w^3*((w^3-w)*size t w T + B t w T*(1-w^2)+H t w*w+J t w) = 0 := he.2
  have hb := (mul_eq_zero.mp ha).resolve_left (pow_ne_zero _ (Chart.scale_pos hp hu).ne')
  have hd : 0 < 1-w^2 := by nlinarith only [hp,hu]
  change size t w T = (B t w T*(1-w^2)+H t w*w+J t w)/(w*(1-w^2))
  apply (eq_div_iff (mul_pos hp hd).ne').mpr
  linarith only [hb]

theorem at_neutral (ht : 0 < t) (hz : z ≤ zStar t) :
    Fit t z (TStar t) (zeroG t (zStar t)) (zStar t) (H t (zStar t)) := by
  let w := zStar t
  have hp := (Strip.endpoints ht).1
  have hu := zStar_lt_one t
  have hd : 0 < 1-w^2 := by dsimp [w]; nlinarith only [hp,hu]
  have hh : 0 < H t w := Strip.H_pos hp.le hu
  have hj : J t w = 0 := by
    change Strip.gap t 3 (zStar t) / 2 = 0
    rw [Strip.star_gap,zero_div]
  have hT : TStar t*(1-w^2)^3 = 24*w^2*H t w := by
    have h : H t w = Motion.E t*(1-w)^3 := by
      unfold H Strip.H Chart.H
      have he := Strip.star_gap t
      change Motion.E t*(1-w)^3-Motion.M t*(1+w)^3 = 0 at he
      linarith only [he]
    rw [h]
    change (24*w^2*Motion.E t/(1+w)^3)*(1-w^2)^3 = _
    have hv : 0 < 1+w := by linarith
    field_simp; ring
  have hb : B t w (TStar t) = 0 := by
    change (TStar t*(1-w^2)^3-24*w*(J t w+w*H t w))/(16*w*(1-w^2)) = 0
    rw [hT,hj]; ring
  change Fit t z (TStar t) (zeroG t w) w (H t w)
  refine ⟨hp,hu,hz,Or.inl le_rfl,⟨hh,?_⟩,?_,Or.inr (Or.inl (by rw [hj,hb]; ring)),
    (Strip.responseAt_neutral ht _).symm⟩
  · change H t w ≤ (B t w (TStar t)*(1-w^2)+H t w*w+J t w)/(w*(1-w^2))
    rw [hj,hb,zero_mul,zero_add,add_zero]
    apply (le_div_iff₀ (mul_pos hp hd)).mpr
    have hh' : 0 < w := hp
    linarith only [mul_nonneg (mul_pos hh hh').le (sq_nonneg w)]
  rw [hj,hb]
  simp [controlled]

theorem ordinary_fit (ht : 0 < t) (hT : 0 < T) (hz : z ≤ Strip.affineInverse (t,T)) :
    ∃ w A, Fit t z T (Cap.K t z T) w A := by
  rcases lt_trichotomy T (TStar t) with hl | he | hh
  · let w := Strip.affineInverse (t,T)
    have hs := Cap.affine_strip (z := z) ht ⟨hT,hl⟩
    have hv : Cap.K t z T = Motion.response (t,w,T) := by
      rw [Cap.K,Cap.ordinary,ite_eq_right hl.not_gt,Cap.onStrip_eq hs]
      rfl
    obtain ⟨hu,he⟩ := Strip.low_spec ht ⟨hT,hl⟩
    have ha := (Strip.reflected_hits ht hu).1
    rw [he] at ha
    exact ⟨_,_,on_strip hs ht hz hv (Or.inr (Or.inr ha))⟩
  · subst T
    rw [Strip.affineInverse_star] at hz
    rw [Cap.K,Cap.ordinary_star ht]
    exact ⟨_,_,at_neutral ht hz⟩
  rw [Strip.high_spec hh.le] at hz
  rcases le_total (Strip.zb t T) z with hr|hb
  · have hs := (Strip.allowed ht).mpr (Or.inl ((Strip.ordinary_inverse ht hh).mpr ⟨hr,hz⟩))
    exact ⟨_,_,on_strip hs ht le_rfl (Cap.regular_eq ht hh ⟨hr,hz⟩) (Or.inl rfl)⟩
  obtain ⟨hu,he⟩ := Strip.inv_spec .pole ht hh
  change Strip.Tb t (Strip.zb t T) = T at he
  have ha := (Strip.ordinary_hits ht hu).2.1
  change Chart.Edge.pole.Hit (Motion.E t) (Motion.M t) (Strip.zb t T) (Strip.Tb t (Strip.zb t T)) at ha
  rw [he] at ha
  have hs := (Strip.allowed ht).mpr (Or.inl ((Strip.ordinary_inverse ht hh).mpr
    ⟨le_rfl,(Strip.inv_order ht hh).le⟩))
  exact ⟨_,_,on_strip hs ht hb (Cap.pole_eq ht hh hb) (Or.inr (Or.inl ⟨hu.2,ha⟩))⟩

end FourCycles.Cubic.Short
