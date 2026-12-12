module

public import FourCycles.HighSource
public import FourCycles.PairPos

@[expose] public section

/-! # The regular endpoint in the stable opposite-root problem (§§8–9) -/

namespace FourCycles.One
open Set Saddle Excursion
noncomputable section
variable {p : Params} {l n : ℝ}

/-- A negative secant below the first angular threshold places A at or
beyond the stationary point of J. -/
theorem low_station (hp : p.saddleRange) (hq : p.q ≤ 1/3)
    (u : Pair p l n) (hn : D p l n < 0) : p.k ≤ p.p := by
  by_contra! h
  have hk : 2/3 ≤ p.k := by unfold Params.k; linarith
  exact hn.not_ge (Saddle.D_pos hp u.pos u.lower u.upper u.equal hk h.le (.inr h)).le

theorem station_index (hp : p.saddleRange) (hq : 0 < p.q) :
    p.k ≤ p.p ↔ index p ≤ p.A := by
  unfold index Params.p
  rw [le_div_iff₀ (by linarith [hp.1]),div_le_iff₀ hq]
  unfold Params.k
  constructor <;> intro h <;> linarith only [h]

/-- The endpoint tests use the limiting paired level whenever the
damping radius falls below the geometric threshold. -/
def terminalTest (p : Params) : Prop :=
  p.q ≤ 1/3 ∨ threshold p ≤ p.p ∨ -p.θ/p.β ≤ level p

theorem terminalTest.station (h : terminalTest p) (hp : p.saddleRange) (hk : 0 < p.k)
    (hθ : p.θ < 0) (hβ : 0 < p.β) (u : Pair p l n) (hn : D p l n < 0) :
    p.k ≤ p.p ∧ (threshold p ≤ p.p ∨ -p.θ/p.β ≤ level p) := by
  rcases le_or_gt p.q (1/3) with hq|hq
  · have hh := low_station hp hq u hn
    exact ⟨hh,.inl (le_trans (by unfold threshold Params.k; linarith) hh)⟩
  rcases h with h | h | h
  · exact (hq.not_ge h).elim
  · exact ⟨le_trans (by unfold threshold Params.k; linarith) h,.inl h⟩
  have hu := (div_pos (neg_pos.mpr hθ) hβ).trans_le h
  rw [level,div_pos_iff_of_pos_right hk] at hu
  have hb := sub_pos.mpr (z_mem hp.1).2
  exact ⟨(sub_pos.mp (pos_of_mul_pos_right hu hb.le)).le,.inr h⟩

structure RegularEnd (p : Params) : Prop where
  range : p.saddleRange
  q : 0 < p.q
  k : 0 < p.k
  pole : p.α = 0
  scale : p.θ < 0
  amplitude : 0 < p.β

namespace RegularEnd
variable (h : RegularEnd p)
include h

theorem gap (u : Pair p l n) (he : W p l = W p n) : D p l n = p.θ/p.β := by
  have hs : S p l < S p n := Real.rpow_lt_rpow u.pos.le (u.lower.trans u.upper) h.k
  have hf := u.gap h.range h.q h.k
  rw [he,sub_self] at hf
  have ha := (mul_eq_zero.mp hf.symm).resolve_left (sub_pos.mpr hs).ne'
  rw [dividedGap,h.pole,zero_mul,add_zero] at ha
  exact (eq_div_iff h.amplitude.ne').mpr (by linarith only [ha])

theorem formula {x : ℝ} (hx : 0 < x) (hn : x ≠ p.A) :
    W p x = -p.γ*F p x + (p.β-p.θ*(1+x))*J p x := by
  rw [force_regular p h.range.1 h.range.2.1 h.range.2.2.1 (by linarith [h.q])
    h.range.2.2.2 hx hn,h.pole,zero_mul,add_zero]
  unfold J
  field_simp; ring

theorem slope_eq (x : ℝ) :
    Saddle.slope p x = p.γ+p.β*(secantD p (-p.θ/p.β) x / heightD p x) := by
  unfold Saddle.slope regularD secantD
  rw [h.pole,zero_mul,add_zero,←mul_div_assoc,mul_add,←mul_assoc,
    mul_div_cancel₀ _ h.amplitude.ne',add_comm (-p.θ*Sd p x)]

theorem crossing (ht : terminalTest p) (u : Pair p l n) (he : W p l = W p n) :
    index p ≤ p.A ∧ Saddle.slope p l < Saddle.slope p n := by
  have hd := h.gap u he
  have ha : D p l n < 0 := hd.trans_lt (div_neg_of_neg_of_pos h.scale h.amplitude)
  obtain ⟨hi,hb⟩ := ht.station h.range h.k h.scale h.amplitude u ha
  have hv := u.secant_eq h.k
  rw [hd,←neg_div] at hv
  have hu := secant_test h.range h.k u (div_pos (neg_pos.mpr h.scale) h.amplitude) hv hb
  rw [h.slope_eq,h.slope_eq]
  exact ⟨(station_index h.range h.q).mp hi,add_lt_add_right (mul_lt_mul_of_pos_left hu h.amplitude) _⟩

theorem ratio (hi : index p ≤ p.A) : StrictMonoOn (fun y => W p y / height p y) (Ioo 0 p.A) := by
  have hF := initial_nonpos h.range h.q h.k
    ((div_le_div_of_nonneg_left h.k.le h.q (by linarith : p.q ≤ 1+p.q)).trans hi)
  have hγ : 0 < p.γ := by rw [← Positive.gamma_eq]; exact (Positive.gamma_bounds h.q).1
  have he (x : ℝ) (hx : x ∈ Ioo 0 p.A) :
      W p x / height p x = p.γ + (-p.γ*F p p.A)/height p x +
        (J p x / height p x)*(p.β-p.θ*(1+x)) := by
    have hv := height_pos p h.range hx.1 hx.2.ne
    have hFx : F p x = F p p.A-height p x := by rw [height_eq p (by linarith [h.q])]; ring
    rw [h.formula hx.1 hx.2.ne,hFx]
    field_simp; ring
  intro x hx y hy hxy
  have ht := height_anti p h.range ⟨hx.1,hx.2.le⟩ ⟨hy.1,hy.2.le⟩ hxy
  have h₂ := height_pos p h.range hy.1 hy.2.ne
  have ha := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hγ.le) hF
  have hb' := div_le_div_of_nonneg_left ha h₂ ht.le
  have hu := ratio_increasing h.range h.q h.k hx hy hxy
  have hpos : 0 < p.β-p.θ*(1+x) := by linarith [mul_neg_of_neg_of_pos h.scale (by linarith [hx.1] : 0 < 1+x),h.amplitude]
  have hv : p.β-p.θ*(1+x) < p.β-p.θ*(1+y) := by linarith only [mul_lt_mul_of_neg_left hxy h.scale]
  have hw := mul_lt_mul hu hv.le hpos (div_pos (J_pos p hy.1) h₂).le
  change W p x/height p x < W p y/height p y
  rw [he x hx,he y hy]
  exact add_lt_add_of_le_of_lt (add_le_add_right hb' _) hw

/-- Every match contracts in the forward return. -/
theorem duration (ht : terminalTest p) (s : Flights p) : s.e.duration < s.i.duration := by
  have hq : -1 < p.q := by linarith [h.q]
  have test {t : ℝ} (hi : t ∈ Ioc 0 s.i.h) (he : t ∈ Ioc 0 s.e.h)
      (hf : W p (s.l t) = W p (s.n t)) : index p ≤ p.A ∧
      Saddle.slope p (s.l t) < Saddle.slope p (s.n t) := by
    obtain ⟨hl,hlA,hh₁⟩ := s.left t hi
    obtain ⟨hAn,hh₂⟩ := s.right t he
    exact h.crossing ht ⟨hl,hlA,hAn,hh₁.trans hh₂.symm⟩ hf
  have cross : Excursion.Crossings s.i s.e := by
    refine ⟨fun x hx => (left_regular h.range hq s hx).differentiableAt,
      fun x hx => (right_regular h.range hq s hx).differentiableAt,?_⟩
    intro x hx he
    have hi : x ∈ Ioc 0 s.i.h := ⟨hx.1,hx.2.trans (min_le_left _ _)⟩
    have hr : x ∈ Ioc 0 s.e.h := ⟨hx.1,hx.2.trans (min_le_right _ _)⟩
    rw [(left_regular h.range hq s hi).deriv,(right_regular h.range hq s hr).deriv]
    exact (test hi hr he).2
  obtain ⟨sw,he⟩ := cross.single_switch s.common.symm
  have ha := (test ⟨sw.pos,sw.left.le⟩ ⟨sw.pos,sw.right.le⟩ he).1
  apply sw.dilation s.common.symm
  intro x y h₁ h₂ h₃
  have hx : x ∈ Ioc 0 s.i.h := ⟨sw.pos.trans h₁,h₂.le.trans h₃⟩
  have hy : y ∈ Ioc 0 s.i.h := ⟨hx.1.trans h₂,h₃⟩
  obtain ⟨hx₀,hx₁,hx₂⟩ := s.left _ hx
  obtain ⟨hy₀,hy₁,hy₂⟩ := s.left _ hy
  have hlt : s.l y < s.l x := ((height_anti p h.range).lt_iff_gt
    ⟨hx₀,hx₁.le⟩ ⟨hy₀,hy₁.le⟩).mp (hx₂.trans_lt (h₂.trans_eq hy₂.symm))
  have hh := h.ratio ha ⟨hy₀,hy₁⟩ ⟨hx₀,hx₁⟩ hlt
  have hpos := s.restoring_left h.pole.le x hx
  change W p (s.l y)/(y-sw.c) < W p (s.l x)/(x-sw.c)
  rw [div_lt_div_iff₀ (sub_pos.mpr (h₁.trans h₂)) (sub_pos.mpr h₁)]
  dsimp only at hh
  rw [hx₂,hy₂,div_lt_div_iff₀ hy.1 hx.1] at hh
  apply lt_of_mul_lt_mul_right _ hx.1.le
  linarith only [mul_lt_mul_of_pos_right hh (sub_pos.mpr h₁),
    mul_pos hpos (mul_pos sw.pos (sub_pos.mpr h₂))]

end RegularEnd
end
end FourCycles.One
