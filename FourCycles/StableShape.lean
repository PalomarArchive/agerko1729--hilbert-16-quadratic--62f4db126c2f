module

public import FourCycles.StablePowerSigns
public import FourCycles.StableSlope

@[expose] public section

/-! # The two regular deficit roots in §9 -/

namespace FourCycles.One.Stable.Power
open Set
noncomputable section
set_option maxHeartbeats 1500000

structure Range (p : Params) (b c : ℝ) : Prop where
  H : p.saddleRange
  lower : 1/3 < p.q
  k : 0 < p.k
  theta : p.θ < 0
  rad : p.A < Cert.rad (index p)
  roots : b*c = 1 + index p*(b+c+2)
  bot : index p < b
  top : b < 2*index p+1
  beta : p.β = -p.θ*(b*c-1)

variable {p : Params} {m a b c x y r : ℝ}

theorem regular_roots (hm : 0 < m) (hr : (2*m+1)^2 < r) :
    ∃ b c : ℝ, b*c = 1+m*(b+c+2) ∧ m < b ∧ b < 2*m+1 ∧ b*c = r := by
  let f := fun t : ℝ => (t-m)*r-t*(1+m*(t+2))
  have hl : f m < 0 := by
    unfold f;rw [sub_self,zero_mul,zero_sub,neg_neg_iff_pos];positivity
  have hu : 0 < f (2*m+1) := by
    have hh := mul_pos (by linarith : 0 < m+1) (sub_pos.mpr hr)
    unfold f
    linarith only [hh]
  obtain ⟨b,hb,hz⟩ := intermediate_value_Icc (by linarith : m ≤ 2*m+1)
    (show Continuous f by unfold f;fun_prop).continuousOn ⟨hl.le,hu.le⟩
  have hd : 0 < b := hm.trans_le hb.1
  refine ⟨b,r/b,?_,lt_of_le_of_ne hb.1 (fun h => hl.ne (h ▸ hz)),
    lt_of_le_of_ne hb.2 (fun h => hu.ne' (h ▸ hz)),by field_simp⟩
  unfold f at hz
  field_simp
  linear_combination hz

theorem of_occupation {w : Positive.Profile} (h : Positive.Represents p w)
    (hs : w.cutoff^2 < Jbase w) (hq : 1/3 < p.q) (ha : p.p < threshold p) :
    ∃ b c, Range p b c := by
  have hi := h.A ▸ w.A_pos
  have hq' := h.q ▸ w.q_lt
  have hk : 0 < p.k := sub_pos.mpr hq'
  have hqp : 0 < p.q := by linarith
  have hp := p.saddleRange_of_positive hi hqp hq'
  have hm : 0 < index p := div_pos hk hqp
  have hr : p.A < Cert.rad (index p) := by
    have hh := lt_of_not_ge (mt (threshold_eq hp hqp hk).mpr ha.not_ge)
    convert! hh using 1
    unfold Cert.rad;ring
  have hb : w.cutoff = 2*index p+1 := by
    unfold Positive.Profile.cutoff Positive.Profile.k index Params.k
    rw [h.q]
  rw [hb] at hs
  obtain ⟨b,c,he,hl,hu,hbc⟩ := regular_roots hm hs
  have ht := w.u_pos
  rw [h.u_eq] at ht
  refine ⟨b,c,hp,hq,hk,neg_pos.mp ht,hr,he,hl,hu,?_⟩
  have hz := h.correction_eq (-1)
  rw [←h.u_eq,hbc,Jbase,h.A]
  unfold Positive.correction at hz
  field_simp
  linear_combination -hz

namespace Range
variable (w : Range p b c)
include w

theorem q : 0 < p.q := by linarith [w.lower]
theorem pos : 0 < index p := div_pos w.k w.q
theorem small : index p < 2 := (div_lt_iff₀ w.q).mpr (by unfold Params.k;linarith [w.lower])
theorem A : p.A < 2 := w.rad.trans ((div_lt_iff₀ (by linarith [w.pos])).mpr (by linarith [w.small]))
theorem bpos : 0 < b := w.pos.trans w.bot
theorem cpos : 2*index p+1 < c := by
  have := mul_pos (show 0 < 1+index p by linarith [w.pos]) (sub_pos.mpr w.top)
  apply lt_of_mul_lt_mul_left (a := b-index p) _ (sub_nonneg.mpr w.bot.le)
  nlinarith only [this,w.roots]
theorem bc : b < c := w.top.trans w.cpos
theorem ac : p.A < c := by
  have hm := w.pos
  exact (w.rad.trans ((div_lt_iff₀ (by positivity)).mpr (by nlinarith))).trans w.cpos
theorem eqn : p.q = 1/(1+index p) := by
  have := w.q
  have := w.pos
  rw [eq_div_iff (by positivity)]
  unfold index Params.k
  field_simp;ring
theorem xi (h : b < Cert.rad (index p)) : Cert.rad (index p) < ξ c := by
  let m := index p
  have hm : 0 < m := w.pos
  have hc := w.bpos.trans w.bc
  have hb : b*(m+3) < 4*m+2 := (lt_div_iff₀ (by positivity)).mp h
  have he : b*c = 1+m*(b+c+2) := w.roots
  have hh := mul_lt_mul_of_pos_right hb (sub_pos.mpr (w.bot.trans w.bc))
  change b*(m+3)*(c-m) < (4*m+2)*(c-m) at hh
  have hc' : 3*(2*m+1) < (2-m)*c := by
    apply lt_of_mul_lt_mul_left (a := m+1) _ (by positivity)
    nlinarith only [hh,congrArg (fun t => t*(m+3)) he]
  change (4*m+2)/(m+3) < 2*c/(3+c)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [hc']

theorem center : 2/3 < max b (ξ c) := by
  have hm := w.pos
  have hh : 2/3 < Cert.rad (index p) := (lt_div_iff₀ (by positivity)).mpr (by linarith)
  rcases lt_or_ge b (Cert.rad (index p)) with h|h
  · exact (hh.trans (w.xi h)).trans_le (le_max_right _ _)
  exact hh.trans_le (h.trans (le_max_left _ _))

theorem shape (ha : p.A ≤ b) : Shape (index p) p.A b c :=
  ⟨w.pos,w.small,w.H.1,w.rad,w.roots,w.bot,w.top,ha⟩

theorem virtual (ha : b ≤ p.A) : ∃ m ≥ index p, Shape m p.A p.A c := by
  let m := (p.A*c-1)/(p.A+c+2)
  have hA := w.H.1
  have hc := w.bpos.trans w.bc
  have hi := w.pos
  have he : p.A*c = 1+m*(p.A+c+2) := by unfold m;field_simp;ring
  have hm : index p ≤ m := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr (w.bot.trans w.bc).le),w.roots]
  have hm' := hi.trans_le hm
  have ht : m < p.A := (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
  have hr : p.A < Cert.rad m := by
    apply w.rad.trans_le
    unfold Cert.rad
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hm]
  refine ⟨m,hm,hm',ht.trans w.A,hA,hr,he,ht,?_,le_rfl⟩
  exact hr.trans ((div_lt_iff₀ (by positivity)).mpr (by nlinarith))

end Range

end
end FourCycles.One.Stable.Power
