module

public import FourCycles.CutContact
public import FourCycles.Duration

@[expose] public section

/-! # Dilation by force-to-height ratio with an equal-speed cut (§10) -/

noncomputable section
open Set
namespace FourCycles.Excursion.CutFlight

variable {W V : ℝ → ℝ} (v : CutFlight W) (w : CutFlight V)

theorem longer_ratio (hm : v.n.speed 0 = w.n.speed 0 ∧ v.p.speed 0 = w.p.speed 0)
    (hv : v.n.speed v.h = 0 ∧ v.p.speed v.h = 0) (hw : w.loss w.h = 0)
    (he : ∃ x ∈ Ioo 0 (min v.h w.h), V x ≤ W x)
    (hd : ∀ x ∈ Ioo 0 v.h, DifferentiableAt ℝ W x)
    (hi : ∀ x ∈ Ioo 0 w.h, DifferentiableAt ℝ V x)
    (ht : ∀ x ∈ Ioo 0 (min v.h w.h), W x = V x →
      deriv W x < deriv V x)
    (hpos : ∀ x ∈ Ioo 0 v.h, 0 < W x)
    (hr : AntitoneOn (fun x => W x/x) (Ioo 0 v.h)) : w.duration < v.duration := by
  refine v.longer_of_switch w hm hv hw he hd hi ht ?_
  intro c hc _ hhi hp hn ha
  have hh := hc.2.trans_le (min_le_right _ _)
  let k := (v.h-c)/(w.h-c)
  have hk : 1 < k := (lt_div_iff₀ (sub_pos.mpr hh)).mpr (by linarith)
  have hkp : 0 < k := zero_lt_one.trans hk
  have hstretch : stretch c k w.h = v.h := by
    unfold stretch k
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hh.ne')]
    ring
  have hf (x : ℝ) (hx : x ∈ Ioo c w.h) : W (stretch c k x)/k < V x := by
    have hx' : x ∈ Ioo 0 v.h := ⟨hc.1.trans hx.1,hx.2.trans hhi⟩
    have hle : x ≤ stretch c k x := by
      unfold stretch; linarith [mul_pos (sub_pos.mpr hk) (sub_pos.mpr hx.1)]
    have hu : stretch c k x ≤ k*x := by
      unfold stretch; linarith [mul_pos (sub_pos.mpr hk) hc.1]
    have hz : stretch c k x ∈ Ioo 0 v.h :=
      ⟨hx'.1.trans_le hle,((stretch_mono hkp) hx.2).trans_eq hstretch⟩
    apply lt_of_le_of_lt _ (ha x hx)
    apply (div_le_iff₀ hkp).mpr
    have h₁ := (div_le_div_iff₀ hz.1 hx'.1).mp (hr hx' hz hle)
    have h₂ := mul_le_mul_of_nonneg_left hu (hpos x hx').le
    apply (mul_le_mul_iff_left₀ hx'.1).mp
    linarith only [h₁,h₂]
  have h₁ := (v.p.restrict hc.1.le le_rfl).dilated_longer (w.p.restrict hc.1.le le_rfl)
    hh hkp hstretch le_rfl hv.2 hf
  have h₂ := (v.n.restrict hc.1.le le_rfl).dilated_longer (w.n.restrict hc.1.le le_rfl)
    hh hkp hstretch (by norm_num) hv.1 hf
  dsimp only [Leg.restrict] at h₁ h₂
  unfold duration
  linarith only [hp,hn,h₁,h₂]

end FourCycles.Excursion.CutFlight
