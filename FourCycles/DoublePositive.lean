module

public import FourCycles.MiddleSource
public import FourCycles.RootCharts

@[expose] public section

/-!
# Two damping roots and a positive index (§6)

For the case L > 0 we rotate the quadratic field counterclockwise up to
the coalescence of the two damping roots. This avoids a piecewise change
of the damping. The proof also treats zero-trace equilibria encountered
during the deformation.
-/

open Set Filter
noncomputable section
namespace FourCycles.Perko.Chart

variable {c : Chart} (L : Loop c.field)

/-- A nonconstant periodic motion requires damping of both signs,
unless the damping vanishes identically. In particular a double
damping root is impossible. -/
private theorem no_double (hy : ∀ t, 0 < y L t) {r : ℝ} (hB : c.B < 0)
    (heq : ∀ s, 0 < s → c.damping s = c.B*(s-r)^2/s) : False := by
  obtain ⟨E,hper,hd⟩ := periodic_energy L
  have hm : Antitone E := by
    apply antitone_of_deriv_nonpos (fun t => (hd t).differentiableAt)
    intro t
    rw [(hd t).deriv,heq _ (hy t)]
    exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hB.le (sq_nonneg _)) (hy t).le) (sq_nonneg _)
  have hz (t : ℝ) : deriv E t = 0 := by
    apply IsLocalMin.deriv_eq_zero
    refine Eventually.of_forall fun s => ?_
    obtain ⟨u,hu,he⟩ := hper.exists_mem_Ioc L.pos s t
    rw [he,←hper t]
    exact hm hu.2
  have hdamp (t : ℝ) (h : c.damping (y L t) = 0) : y L t = r := by
    rw [heq _ (hy t),div_eq_zero_iff] at h
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp
      (h.resolve_right (hy t).ne')).resolve_left hB.ne))
  let f := fun t => (y L t-r)^2
  have hf (t : ℝ) : HasDerivAt f 0 t := by
    have hu := hz t
    rw [(hd t).deriv,mul_eq_zero,sq_eq_zero_iff] at hu
    refine (((y_velocity L t).sub_const r).pow 2).congr_deriv ?_
    rcases hu with hu | hu
    · simp [hdamp t hu]
    have hv := (mul_eq_zero.mp hu).resolve_left (Real.exp_ne_zero _)
    simp [hv]
  obtain ⟨t,ht⟩ := damping_zero L
  apply frame.nonconstant L r
  intro s
  have he := is_const_of_deriv_eq_zero (fun t => (hf t).differentiableAt)
    (fun t => (hf t).deriv) s t
  have he' : y L s = r := by simpa [f,hdamp t ht,sub_eq_zero] using he
  rw [height]
  exact he'

theorem positive_pair (hy : ∀ t, 0 < y L t) (hB : c.B < 0) (hc : 0 < (1+2*c.q)*c.g) :
    Nonempty c.BothRoots := by
  obtain ⟨t,ht⟩ := damping_zero L
  let r := y L t
  have hr : 0 < r := hy t
  let s := -c.d/c.B - r
  have he : c.B*r^2+c.d*r-(1+2*c.q)*c.g=0 := by
    change c.d+c.B*r-(1+2*c.q)*c.g/r=0 at ht
    field_simp at ht
    linarith only [ht]
  have hs : c.d = -c.B*(r+s) := by dsimp [s]; field_simp [hB.ne]; ring
  have hpr : (1+2*c.q)*c.g = -c.B*r*s := by linear_combination r*hs - he
  have hs' : 0 < s := pos_of_mul_pos_right (hpr ▸ hc) (mul_pos (neg_pos.mpr hB) hr).le
  rcases lt_trichotomy r s with h | h | h
  · exact ⟨⟨r,s,hr,h,hB.ne,hs,hpr⟩⟩
  · exfalso
    apply no_double L hy hB (r := r)
    intro x hx
    rw [damping,hs,hpr,←h]
    field_simp
    ring
  exact ⟨⟨s,r,hs',h,hB.ne,by linarith only [hs],by linarith only [hpr]⟩⟩

end FourCycles.Perko.Chart

namespace FourCycles.DoubleParams

variable (p : DoubleParams)

/-- Counterclockwise parameter when the two roots coincide. -/
def merger := (p.K-1)^2/(4*p.K)

theorem merger_pos (hp : p.regular) : 0 < p.merger := by
  have hk := hp.1
  unfold merger
  positivity

theorem before_merger (hp : p.regular) {t : ℝ} (w : (p.twist (-t)).BothRoots) :
    t < p.merger := by
  have hk := hp.1
  have hn := hp.2.2.2.2
  have he : (1+2*p.q)*(p.K/(1+2*p.q)) = p.K := by field_simp
  have hsum : 1+p.K = -(-t-1)*(w.r+w.s) := w.sum
  have hprod : p.K = -(-t-1)*w.r*w.s := he.symm.trans w.prod
  have h : (p.K-1)^2-4*p.K*t = (-t-1)^2*(w.s-w.r)^2 := by
    linear_combination (1+p.K-(-t-1)*(w.r+w.s))*hsum + 4*(-t-1)*hprod
  have hb : -t-1 ≠ 0 := w.B_ne
  have hs := sq_pos_of_pos (sub_pos.mpr w.hrs)
  apply (lt_div_iff₀ (by positivity : 0 < 4*p.K)).mpr
  linarith only [h,mul_pos (sq_pos_of_ne_zero hb) hs]

theorem hit_before_merger (hp : p.regular) {m : Plane} {x t : ℝ}
    (he : p.field.eval m = 0) (hm : 0 < m.2) (hx : 0 < x) (ht : 0 ≤ t)
    (hh : (p.twist (-t)).field.FirstHit (markRay m) (launch m x) (launch m x)) :
    Nonempty (p.twist (-t)).BothRoots := by
  let c := p.twist (-t)
  have hb : c.B < 0 := sub_neg.mpr ((neg_nonpos.mpr ht).trans_lt zero_lt_one)
  have hk : 0 < (1+2*c.q)*c.g := by
    change 0 < (1+2*p.q)*(p.K/(1+2*p.q))
    rw [mul_div_cancel₀ _ hp.2.2.2.2]
    exact zero_lt_one.trans hp.1
  obtain ⟨L,⟨s,hs⟩,_⟩ := Perko.Chart.hit_loop ((p.twist_stationary _ m).mpr he) hm hx hh
  rcases Perko.Chart.half_plane L with hy | hy
  · exact Perko.Chart.positive_pair L hy hb hk
  have hn := hy s
  rw [Perko.Chart.y,hs] at hn
  simp only [launch,Prod.snd_add,add_zero] at hn
  exact (hm.not_gt hn).elim

theorem twist_positive {t : ℝ} (w : (p.twist t).BothRoots)
    (hq : 0 < p.q) (ht : t ≤ 0) (hl : 0 < p.L) : 0 < w.params.L := by
  have hd := sq_pos_of_neg (sub_neg.mpr (ht.trans_lt zero_lt_one))
  have hb : 1 ≤ (t-1)^2 := by nlinarith only [ht,sq_nonneg t]
  change 0 < (1-p.q)*p.C+p.γ at hl
  change 0 < (1-p.q)*(p.C/(t-1)^2)+p.γ
  have hh : -(p.γ) < (1-p.q)*p.C/(t-1)^2 := (lt_div_iff₀ hd).mpr (by
    linarith only [hl,mul_le_mul_of_nonneg_left hb (p.γ_pos hq).le])
  rw [←mul_div_assoc]
  linarith only [hh]

theorem positive_criterion (hp : p.regular) (hq : 0 < p.q) (hQ : p.q < 1)
    (hl : 0 < p.L) {m : Plane} (he : p.field.eval m = 0) (hm : 0 < m.2) :
    p.signedCriterion m (-1) p.merger := by
  intro t ht x hx hh _
  simp only [neg_one_mul] at hh ⊢
  obtain ⟨w⟩ := p.hit_before_merger hp he hm hx ht.1 hh
  refine ⟨p.before_merger hp w,?_⟩
  have hB : -t-1 < 0 := sub_neg.mpr ((neg_nonpos.mpr ht.1).trans_lt zero_lt_one)
  have hu : 0 < w.change.scale := inv_pos.mpr (mul_pos (neg_pos.mpr hB) w.hr)
  have ha : 0 < (w.change.map m).2 := by rw [w.ordinate]; exact div_pos hm w.hr
  have he' := (p.twist_stationary (-t) m).mpr he
  obtain ⟨hd,hd'⟩ := ray_derivs w hu he' hm hx hh
  rw [hd,hd',neg_neg_iff_pos]
  intro hn
  exact mul_pos hu (positive_neutral (p.twist_regular w hp) hq hQ
    (p.twist_positive w hq (neg_nonpos.mpr ht.1) hl)
    (w.change.equilibrium he') ha (mul_pos hu hx) (w.hit_map hu hh) hn)

/-- The full upper-nest bound for 0 < q < 1 and a strong mark. -/
theorem positive_count (hp : p.regular) (hq : 0 < p.q) (hQ : p.q < 1)
    {m : Plane} (hm : 0 < m.2) (hs : p.field.trace m ≠ 0) :
    (p.field.nest m).encard ≤ 2 := by
  rcases le_or_gt p.L 0 with hl | hl
  · exact positive_negative hp hq hQ hl hm hs
  by_cases he : p.field.eval m = 0
  · exact signed_two hm (by norm_num) (p.merger_pos hp).le (p.positive_criterion hp hq hQ hl he hm)
  have hd : (p.field.nest m).Subsingleton := fun _ hx _ _ => (he hx.2.1).elim
  exact (encard_le_one_iff_subsingleton.mpr hd).trans (by norm_num)

theorem positive_not_upperFour (hp : p.regular) (hq : 0 < p.q) (hQ : p.q < 1) :
    ¬p.field.upperFour := by
  rintro ⟨a,ha,hs,h⟩
  have hn := h.trans ((p.field.hyperbolic_count a).trans (p.positive_count hp hq hQ ha hs))
  norm_num at hn

end FourCycles.DoubleParams
