module

public import FourCycles.ResponseSection

@[expose] public section

/-! # Aligning two heights at a regular section (Lemma 3.13(a)) -/

namespace FourCycles.Response.Order.Wave
open Set
noncomputable section
variable {r t : ℝ} (v w : Wave r)

def speed (t : ℝ) := v.p t + v.n t
def loss (t : ℝ) := (v.p t)^2-(v.n t)^2
def rate (z : ℝ) := (1-z^2)/(2*z)

theorem speed_pos (ht : t ∈ Ioc 0 r) : 0 < v.speed t := add_pos (v.ppos ht) (v.speeds _ ht).1

theorem lost (ht : t ∈ Ioc 0 r) : v.loss t = v.speed t^2*v.z t := by
  have h := v.speed_pos ht
  unfold speed at h
  rw [loss,speed,v.ratio _ ht]
  field_simp; ring

theorem loss_pos (ht : t ∈ Ioc 0 r) : 0 < v.loss t := by
  rw [v.lost ht]
  exact mul_pos (sq_pos_of_pos (v.speed_pos ht)) (v.zmem _ ht).1

theorem Ud' (ht : t ∈ Ioo 0 r) : HasDerivAt v.U (-v.speed t*(1-v.z t^2)/4) t := by
  have h := v.speed_pos (Ioo_subset_Ioc_self ht)
  unfold speed at h
  convert! v.Ud _ ht using 1
  rw [speed,v.ratio _ (Ioo_subset_Ioc_self ht)]
  field_simp; ring

theorem ld (ht : t ∈ Ioo 0 r) : HasDerivAt v.loss (rate (v.z t)*v.loss t) t := by
  have h := v.speed_pos (Ioo_subset_Ioc_self ht)
  have hh := (v.zmem _ (Ioo_subset_Ioc_self ht)).1
  unfold speed at h
  convert! ((v.pd _ ht).pow 2).sub ((v.nd _ ht).pow 2) using 1
  rw [rate,v.lost (Ioo_subset_Ioc_self ht)]
  dsimp [speed]
  field_simp
  rw [v.ratio _ (Ioo_subset_Ioc_self ht)]
  field_simp; ring

theorem rate_lt {a b : ℝ} (ha : 0 < a) (hab : a < b) : rate b < rate a := by
  have hb := ha.trans hab
  unfold rate
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_pos (sub_pos.mpr hab) (by positivity : 0 < 1+a*b)]

variable {l b ν : ℝ}

theorem loss_anti (hl : 0 < l) (hb : b ≤ r)
    (hz : ∀ s ∈ Ioo l b, v.z s < w.z s) :
    StrictAntiOn (w.loss/v.loss) (Icc l b) := by
  have hs : Icc l b ⊆ Ioc 0 r := fun s h => ⟨hl.trans_le h.1,h.2.trans hb⟩
  have hc (u : Wave r) : ContinuousOn u.loss (Icc l b) :=
    ((u.pc.pow 2).sub (u.nc.pow 2)).mono (hs.trans Ioc_subset_Icc_self)
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) ((hc w).div (hc v) (fun _ h => (v.loss_pos (hs h)).ne'))
  rw [interior_Icc]
  intro s h
  have ht : s ∈ Ioo 0 r := ⟨hl.trans h.1,h.2.trans_le hb⟩
  have hu := Ioo_subset_Ioc_self ht
  have hp := v.loss_pos hu
  rw [((w.ld ht).div (v.ld ht) hp.ne').deriv]
  have hd := rate_lt (v.zmem _ hu).1 (hz s h)
  apply div_neg_of_neg_of_pos _ (sq_pos_of_pos hp)
  linarith only [mul_lt_mul_of_pos_right hd (mul_pos (w.loss_pos hu) hp)]

theorem aligned (hl : 0 < l) (hb : b ≤ r) (hν : 0 < ν)
    (hm : w.speed l = ν*v.speed l) (he : w.z l = v.z l)
    (hz : ∀ s ∈ Ioo l b, v.z s < w.z s) (ht : t ∈ Ioo l b) :
    v.U t < v.U l + (w.U t-w.U l)/ν := by
  have hlr : l ∈ Ioc 0 r := ⟨hl,(ht.1.trans ht.2).le.trans hb⟩
  have hsub : Icc l b ⊆ Icc 0 r := Icc_subset_Icc hl.le hb
  have hi : w.loss l/v.loss l = ν^2 := by
    rw [div_eq_iff (v.loss_pos hlr).ne',w.lost hlr,v.lost hlr,he,hm]
    ring
  have hmono : StrictMonoOn (fun s => w.U s-ν*v.U s) (Icc l b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) ((w.Uc.sub
      (continuousOn_const.mul v.Uc)).mono hsub)
    rw [interior_Icc]
    intro s hs
    have hs' : s ∈ Ioo 0 r := ⟨hl.trans hs.1,hs.2.trans_le hb⟩
    have hu := Ioo_subset_Ioc_self hs'
    have hd := (w.Ud' hs').sub ((v.Ud' hs').const_mul ν)
    change 0 < deriv (w.U-(fun s => ν*v.U s)) s
    rw [hd.deriv]
    have hh := v.loss_anti w hl hb hz ⟨le_rfl,(hs.1.trans hs.2).le⟩ (Ioo_subset_Icc_self hs) hs.1
    change w.loss s/v.loss s < w.loss l/v.loss l at hh
    rw [hi,div_lt_iff₀ (v.loss_pos hu),w.lost hu,v.lost hu] at hh
    have h₁ := v.zmem _ hu
    have h₂ := w.zmem _ hu
    have hq := hz _ hs
    have hv : w.speed s < ν*v.speed s := by
      apply (sq_lt_sq₀ (w.speed_pos hu).le (mul_pos hν (v.speed_pos hu)).le).mp
      apply (mul_lt_mul_iff_of_pos_right h₁.1).mp
      linarith only [hh,mul_le_mul_of_nonneg_left hq.le (sq_nonneg (w.speed s))]
    have ha := mul_lt_mul hv (sub_le_sub_left ((sq_lt_sq₀ h₁.1.le h₂.1.le).mpr hq).le 1)
      (by nlinarith only [h₂.1,h₂.2] : 0 < 1-w.z s^2) (mul_pos hν (v.speed_pos hu)).le
    linarith only [ha]
  have hh := hmono ⟨le_rfl,(ht.1.trans ht.2).le⟩ (Ioo_subset_Icc_self ht) ht.1
  have hv : v.U t-v.U l < (w.U t-w.U l)/ν := (lt_div_iff₀ hν).mpr (by linarith only [hh])
  linarith only [hv]

end
end FourCycles.Response.Order.Wave
