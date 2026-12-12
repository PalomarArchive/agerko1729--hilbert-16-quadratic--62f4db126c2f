module

public import FourCycles.RadialRoots
public import FourCycles.DoublePositive
public import FourCycles.BelowNeutral

@[expose] public section

/-!
# Counting below both roots by expanding about the mark

The expansion preserves q and L. The projection bound places the
mark to the left of the midpoint of the damping roots, even when
the trace reaches zero. Their product stays positive. We only need
a real pair at parameters with a periodic return.
-/

open Set
namespace FourCycles.DoubleParams
noncomputable section
variable {p : DoubleParams} {a : Plane} {t : ℝ}

namespace Below

structure Disk (p : DoubleParams) (a : Plane) : Prop where
  hp : p.regular
  hq : 1 < p.q
  he : p.field.eval a = 0
  hm : a.2 < 1
  low : floor p < a.2

namespace Disk
variable (D : Disk p a)
include D

theorem pos : 0 < a.2 := (floor_pos p D.hq).trans D.low
theorem time_pos : 0 < p.weakTime a := div_pos
  (mul_pos_of_neg_of_neg (sub_neg.mpr D.hm) (sub_neg.mpr (D.hm.trans D.hp.1)))
  (mul_pos zero_lt_two D.pos)

theorem bounds (ht : t ≤ p.weakTime a) :
    0 < (1+2*p.q)*(p.expanded a t).g ∧ 2*a.2 < (p.expanded a t).d := by
  have hp : 0 < 2*p.q+1 := by linarith only [D.hq]
  have hn := (div_lt_iff₀ hp).mp D.low
  have he := (le_div_iff₀ (mul_pos zero_lt_two D.pos)).mp ht
  have hr := sub_pos.mpr (D.hm.trans D.hp.1)
  have hl : (2*p.q+1)*(1-a.2) < 2 := by linarith only [hn]
  have hm : (2*p.q-1)*(1-a.2) < 2*a.2 := by linarith only [hn]
  constructor
  · change 0 < (1+2*p.q)*(p.K/(1+2*p.q)-t*a.2)
    rw [mul_sub,mul_div_cancel₀ _ D.hp.2.2.2.2]
    linarith only [mul_le_mul_of_nonneg_left he hp.le,mul_lt_mul_of_pos_right hl hr,D.pos]
  have hu : (2*p.q-1)*t < p.K-a.2 := by
    apply lt_of_mul_lt_mul_right _ D.pos.le
    linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ 2*p.q-1 by linarith [D.hq]),
      mul_lt_mul_of_pos_right hm hr]
  change 2*a.2 < 1+p.K+(1-2*p.q)*t
  linarith only [hu,D.hm]

theorem roots {x : ℝ} (ht : t ≤ p.weakTime a) (hx : 0 < x)
    (hh : (p.expand a t).FirstHit (markRay a) (launch a x) (launch a x)) :
    Nonempty (p.expanded a t).BothRoots := by
  have he := (p.recenter a t).equilibrium ((p.expand_stationary a t).mpr D.he)
  have hy : 0 < ((p.recenter a t).map a).2 := by change 0 < a.2+0; linarith only [D.pos]
  obtain ⟨L,⟨s,hs⟩,_⟩ := Perko.Chart.hit_loop he hy hx (recenter_hit hh)
  rcases Perko.Chart.half_plane L with hl | hl
  · exact Perko.Chart.positive_pair L hl neg_one_lt_zero (D.bounds ht).1
  have hn := hl s
  rw [Perko.Chart.y,hs] at hn
  simp only [launch,Prod.snd_add,add_zero] at hn
  exact (hy.not_gt hn).elim

variable (w : (p.expanded a t).BothRoots)

theorem location (ht : t ≤ p.weakTime a) : a.2 ≤ w.r ∧ (a.2 = w.r ↔ t = p.weakTime a) := by
  have he : (p.expanded a t).d = w.r+w.s := by
    rw [w.sum]; change -(-1)*(w.r+w.s) = _; ring
  have hsum : 1+p.K+(1-2*p.q)*t = w.r+w.s := he
  have hprod : p.K-(1+2*p.q)*t*a.2 = w.r*w.s := by
    have hv := w.prod
    change (1+2*p.q)*(p.K/(1+2*p.q)-t*a.2) = -(-1)*w.r*w.s at hv
    rw [mul_sub,mul_div_cancel₀ _ D.hp.2.2.2.2] at hv
    linarith only [hv]
  have h : a.2 < w.s := by linarith only [(D.bounds ht).2,he,w.hrs]
  have htime : 2*a.2*p.weakTime a = (a.2-1)*(a.2-p.K) :=
    mul_div_cancel₀ _ (mul_ne_zero two_ne_zero D.pos.ne')
  have hg : (w.r-a.2)*(w.s-a.2) = 2*a.2*(p.weakTime a-t) := by
    linear_combination a.2*hsum - hprod - htime
  have h₂ := mul_pos zero_lt_two D.pos
  have h₃ := sub_pos.mpr h
  refine ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_left (hg.symm ▸ mul_nonneg h₂.le (sub_nonneg.mpr ht)) h₃),?_⟩
  constructor
  · intro e
    have hv : w.r-a.2 = 0 := sub_eq_zero.mpr e.symm
    rw [hv,zero_mul] at hg
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hg.symm).resolve_left h₂.ne')).symm
  intro e
  have hv : p.weakTime a-t = 0 := sub_eq_zero.mpr e.symm
  rw [hv,mul_zero] at hg
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hg).resolve_right h₃.ne')).symm

theorem regular : w.params.regular := ⟨(one_lt_div w.hr).mpr w.hrs,D.hp.2⟩

omit D in
theorem score : w.params.L = p.L := by
  change (1-p.q)*(p.C/(-1)^2)+p.γ = (1-p.q)*p.C+p.γ
  ring

end Disk

def HitTest (v : DoubleParams) : Prop :=
  ∀ {m : Plane}, v.field.eval m = 0 → 0 < m.2 → m.2 ≤ 1 → ∀ {x : ℝ}, 0 < x →
    v.field.FirstHit (markRay m) (launch m x) (launch m x) →
    1 ≤ deriv (rayReturn v.field m) x → m.2 < 1 ∧
      (deriv (rayReturn v.field m) x = 1 → iteratedDeriv 2 (rayReturn v.field m) x < 0)

theorem Disk.expand (D : Disk p a) {b : ℝ} (hb : b ∈ Icc 0 (p.weakTime a))
    (H : ∀ t ∈ Icc 0 b, ∀ w : (p.expanded a t).BothRoots, HitTest w.params)
    (Hend : b ≠ p.weakTime a → ∀ w : (p.expanded a b).BothRoots, ∀ {m : Plane},
      0 < m.2 → m.2 < 1 → Nonempty (Graph w.params m.2) → False) :
    (p.field.nest a).encard ≤ 2 := by
  apply expansion_two D.pos hb.1
  intro t ht x hx hh hn
  obtain ⟨w⟩ := D.roots (ht.2.trans hb.2) hx hh
  obtain ⟨hl,heq⟩ := D.location w (ht.2.trans hb.2)
  let A := p.recenter a t
  let m := w.change.map (A.map a)
  have hya : (A.map a).2 = a.2 := add_zero _
  have hma : m.2 = a.2/w.r := by rw [w.ordinate,hya]
  have hy : 0 < m.2 := by rw [hma]; exact div_pos D.pos w.hr
  have hm : m.2 ≤ 1 := by rw [hma]; exact (div_le_one w.hr).mpr hl
  have he := (p.expand_stationary a t).mpr D.he
  have hmark := A.equilibrium he
  have hs : 0 < w.change.scale := inv_pos.mpr (mul_pos (neg_pos.mpr neg_one_lt_zero) w.hr)
  have hpos := mul_pos hs hx
  have hhit := recenter_hit hh
  obtain ⟨hd,hdd⟩ := recenter_deriv he D.pos hx hh
  obtain ⟨hd',hdd'⟩ := ray_derivs w hs hmark (hya.symm ▸ D.pos) hx hhit
  have hr := w.hit_map hs hhit
  have he' := w.change.equilibrium hmark
  rw [hd,hd'] at hn
  obtain ⟨h₁,h₂⟩ := H t ht w he' hy hm hpos hr hn
  constructor
  · apply ht.2.lt_of_ne
    intro e
    have hlt := (div_lt_one w.hr).mp (hma ▸ h₁)
    have hne := mt heq.mpr hlt.ne
    subst b
    obtain ⟨_,g,_⟩ := graph_of_hit (D.regular w) he' hy hpos hr
    exact Hend hne w hy h₁ ⟨g⟩
  rw [hd,hd',hdd,hdd']
  exact fun h => mul_neg_of_pos_of_neg hs (h₂ h)

theorem reduce (hp : p.regular) (hq : 1 < p.q) (hy : 0 < a.2) (hm : a.2 < 1)
    (h : Disk p a → (p.field.nest a).encard ≤ 2) : (p.field.nest a).encard ≤ 2 := by
  by_cases he : (p.field.nest a).Nonempty
  · obtain ⟨Γ,hΓ⟩ := he
    obtain ⟨g,hg⟩ := p.graph_of_nest_confined hp hy hΓ
    have h₀ : 1/2 < p.q := by linarith
    have h₁ : floor p < g.l := (div_lt_iff₀ (show 0 < 2*p.q+1 by linarith)).mpr (by
      linarith only [hg.2 h₀])
    exact h ⟨hp,hq,hΓ.2.1,hm,h₁.trans g.mark.1⟩
  simp [not_nonempty_iff_eq_empty.mp he]

end Below

/-- A count requiring only a local test on normalized fields with
the same two homogeneous invariants. -/
theorem below_two (hp : p.regular) (hq : 1 < p.q) (hy : 0 < a.2) (hm : a.2 < 1)
    (H : ∀ v : DoubleParams, v.regular → v.q = p.q → v.L = p.L → Below.HitTest v) :
    (p.field.nest a).encard ≤ 2 := by
  apply Below.reduce hp hq hy hm
  intro D
  exact D.expand ⟨D.time_pos.le,le_rfl⟩ (fun t _ w => H _ (D.regular w) rfl (Below.Disk.score w))
    (fun h => (h rfl).elim)

end
end FourCycles.DoubleParams
