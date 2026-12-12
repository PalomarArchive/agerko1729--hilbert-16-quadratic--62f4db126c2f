module

public import FourCycles.BackChart
public import FourCycles.NodeReference

@[expose] public section

/-!
# Ordinary flights in the positive oblique chart

The primary row is now the smaller damping root. A neutral orbit
crosses it. If the opposite turn touches or crosses the larger
root, the two duration derivatives have strictly opposite signs.
-/

open Set Filter
open scoped Topology ContDiff

namespace FourCycles
noncomputable section
open Response Return

namespace DoubleParams
variable (p : DoubleParams) (hp : p.regular) (hu : 0 < p.U) (hv : 0 < p.V)
  {M τ : ℝ → ℝ} {E h : ℝ}

include hp hu hv in
theorem low_variation (w : (lowerSide p.chart.back 1).SignedTrial M τ E h)
    (hl : h < 1) (hs : ∀ y ∈ Ioo (1-h) 1, p.slope y < 1/4) : 0 < deriv τ E := by
  let s := (lowerSide p.chart.back 1).unfolded
  have hy (x : ℝ) : s.y x = 1-x := by simp [s,Side.y,Side.unfolded,lowerSide,sub_eq_add_neg]
  have h₀ : s.y 0 = 1 := by rw [hy,sub_zero]
  have hh : 0 < s.y 0 := by rw [h₀]; exact zero_lt_one
  have hsign := (p.restoring_sign hp hu hv).1
  have h₁ : s.a 0 = 0 := by rw [p.drag_eq s hp hh,h₀]; simp [Fd,A]
  have h₂ := s.b_neg 0 hh (by rw [h₀]; change (-1)*_ < 0; simpa using hsign)
  apply w.unfolded.ordinary hp h₁ h₂
  · intro x hx
    have he : s.y x ∈ Ioo 0 1 := by rw [hy]; constructor <;> linarith [hx.1,hx.2]
    have hd := (p.Fd_sign hp he.1).1 (.inl he.2)
    change 0 < s.a x
    rw [p.drag_eq s hp he.1]
    change 0 < (-1)*(-1)*_
    linarith
  · intro x hx
    have he : s.y x ∈ Ioo (1-h) 1 := by rw [hy]; constructor <;> linarith [hx.1,hx.2]
    exact ⟨(sub_pos.mpr hl).trans he.1, he.2.ne, (he.2.trans hp.1).ne, hs _ he⟩

include hp hu hv in
theorem high_variation (w : (upperSide p.chart.back 1).SignedTrial M τ E h)
    (hh : p.K-1 ≤ h) (hs : ∀ y ∈ Ioo p.K (1+h), p.slope y < 1/4) : deriv τ E < 0 := by
  let s := (upperSide p.chart.back 1).unfolded
  have hy (x : ℝ) : s.y x = 1+x := by simp [s,Side.y,Side.unfolded,upperSide]
  have h₀ : s.y (p.K-1) = p.K := by rw [hy]; ring
  have hk := zero_lt_one.trans hp.1
  have hpos : 0 < s.y (p.K-1) := by rw [h₀]; exact hk
  have hsign := (p.restoring_sign hp hu hv).2
  have h₁ : s.a (p.K-1) = 0 := by rw [p.drag_eq s hp hpos,h₀]; simp [Fd,A]
  have h₂ := s.b_neg _ hpos (by rw [h₀]; change 1*_ < 0; simpa using hsign)
  apply w.unfolded.second hp (sub_pos.mpr hp.1) hh h₁ h₂
  · intro x hx
    have he : s.y x ∈ Ioo 1 p.K := by rw [hy]; constructor <;> linarith [hx.1,hx.2]
    have hp' := zero_lt_one.trans he.1
    have hd := (p.Fd_sign hp hp').2 he.1 he.2
    change 0 < s.a x
    rw [p.drag_eq s hp hp']
    change 0 < 1*(-1)*_
    linarith
  · intro x hx
    have he : p.K < s.y x := by rw [hy]; linarith [hx.1]
    have hd := (p.Fd_sign hp (hk.trans he)).1 (.inr he)
    change s.a x < 0
    rw [p.drag_eq s hp (hk.trans he)]
    change 1*(-1)*_ < 0
    linarith
  · intro x hx
    have he : s.y x ∈ Ioo p.K (1+h) := by rw [hy]; constructor <;> linarith [hx.1,hx.2]
    exact ⟨hk.trans he.1, (hp.1.trans he.1).ne', he.1.ne', hs _ he⟩

end DoubleParams

namespace Oblique.Lower
variable (u : Lower) (hb : 0 < u.b)

def oriented := (u.change hb).trans (u.params hb).chart.backChange

def rep : (u.oriented hb).AffineRep := by
  have r : (rawChange u.p u.r u.hr u.hc.ne').AffineRep :=
    ⟨matrix u.p u.r,shift u.p u.r,by rw [matrix_det]; exact abs_ne_zero.mpr u.hc.ne', fun _ => rfl⟩
  have s : (u.roots hb).change.AffineRep :=
    ⟨(u.roots hb).matrix,0,(u.roots hb).det_nz,fun _ => rfl⟩
  exact (r.trans s).trans (u.params hb).chart.backRep

theorem forward : 0 < (u.oriented hb).scale := by
  change 0 < (-1)*(u.change hb).scale
  rw [neg_one_mul,neg_pos,u.change_scale hb]
  exact inv_lt_zero.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos u.hB) (u.small_pos hb))

theorem oriented_height (z : Plane) : ((u.oriented hb).map z).2 = ((u.change hb).map z).2 := by
  change ((u.params hb).chart.backChange.map _).2 = _
  rw [Perko.Chart.back_apply]
  rfl

def sectionLine : EnergyLine u.p.field :=
  (u.rep hb).pull ((upperSide (u.params hb).chart.back 1).line one_ne_zero)

abbrev Pair (L : Loop u.p.field) :=
  Response.ChartPair (c := (u.params hb).chart.back) (u.oriented hb) (u.sectionLine hb) 1 L

variable {L : Loop u.p.field} (v : u.Pair hb L)

theorem above (hr : v.rows.h < (u.params hb).K) : v.above := by
  intro y hy
  have hn := zero_lt_one.trans hy.1
  rw [Perko.Chart.back_damping,(u.params hb).damping_eq (u.regular hb) hn.ne']
  exact neg_neg_of_pos (div_pos
    (neg_pos.mpr (mul_neg_of_pos_of_neg (sub_pos.mpr hy.1) (sub_neg.mpr (hy.2.trans_lt hr)))) hn)

theorem below : v.below := by
  intro y hy
  have hn := v.rows.low.trans_le hy.1
  rw [Perko.Chart.back_damping,(u.params hb).damping_eq (u.regular hb) hn.ne']
  exact neg_pos.mpr (div_neg_of_neg_of_pos
    (neg_neg_of_pos (mul_pos_of_neg_of_neg (sub_neg.mpr hy.2) (sub_neg.mpr (hy.2.trans (u.regular hb).1)))) hn)

theorem projected {y : ℝ} (hy : y ∈ Icc v.rows.l v.rows.h) :
    y ∈ (fun z => ((u.change hb).map z).2) '' range L.z := by
  have h := v.rows.uy y hy
  change ((u.oriented hb).map (L.z _)).2 = y at h
  rw [u.oriented_height hb] at h
  exact ⟨_,mem_range_self _,h⟩

variable {P : ℝ → ℝ} {r : ℝ} (s : EnergyPair (u.sectionLine hb) P r v.E v.H v.B L.T)

include s in
theorem ordinary_cap {m : Plane} (hm : u.p.field.attractingFocus m) (hy : 0 < m.2)
    (hs : Surrounds (range L.z) m) (h : ReturnAt u.p.field (range L.z) P r) (hc : Contact P r) :
    v.rows.h < (u.params hb).K := by
  by_contra! hn
  obtain ⟨_,hu,hv,_⟩ := u.residues hb
  have ht := v.times.1 (u.forward hb)
  have he := (s.third h.smooth hc).2.1
  have hp := u.regular hb
  have h₁ : 0 < deriv (EnergyArc.loss s.o) v.E := by
    apply (u.params hb).low_variation hp hu hv (v.lowerTrial s.o ht.2.symm) (sub_lt_self _ v.rows.low)
    intro y hY
    exact u.neutral_slope hb hm hy hs h hc.tangent (u.projected hb v
      ⟨by linarith [hY.1],(hY.2.trans v.middle.2).le⟩) (.inl hY.2)
  have h₂ : deriv (EnergyArc.loss s.i) v.E < 0 := by
    apply (u.params hb).high_variation hp hu hv (v.upperTrial s.i ht.1.symm) (by linarith)
    intro y hY
    exact u.neutral_slope hb hm hy hs h hc.tangent (u.projected hb v
      ⟨((v.middle.1.trans hp.1).trans hY.1).le,by linarith [hY.2]⟩) (.inr hY.1)
  linarith only [he,h₁,h₂]

def marked (hr : v.rows.h < (u.params hb).K) :=
  (v.upperData s.i (u.above hb v hr) (v.times.1 (u.forward hb)).1.symm).unfolded

def opposite :=
  (v.lowerData s.o (u.below hb v) (v.times.1 (u.forward hb)).2.symm).unfolded

/-- Every triple contact admits two ordinary oblique flights in
the positive chart. Their kinetic data use the original ordinate. -/
theorem ordinary_pair (hc : u.p.contactAt P r) :
    u.b < 2*(u.a-2)/5 ∧ ∃ L : Loop u.p.field, ∃ v : u.Pair hb L,
      v.rows.h < (u.params hb).K ∧ ReturnAt u.p.field (range L.z) P r ∧
      Nonempty (EnergyPair (u.sectionLine hb) P r v.E v.H v.B L.T) := by
  obtain ⟨m,Γ,hy,hm,_,hs,hP,ht⟩ := hc
  obtain ⟨hj,w,hw,hw'⟩ := u.neutral_contact hb hm hy hs hP ht.tangent
  obtain ⟨T,hT,z,hz,hper,hΓ,hno,_⟩ := hP.multiplier
  let L : Loop u.p.field := ⟨z,hz,⟨T/2,0,hno _ ⟨by linarith,by linarith⟩⟩,T,hT,hper⟩
  have hL : range L.z = Γ := hΓ
  let e := u.oriented hb
  have hp (s : ℝ) : 0 < ((e.tour L).z s).2 := by
    change 0 < ((u.oriented hb).map (L.z (e.scale*s))).2
    rw [u.oriented_height hb]
    exact u.scaled_pos hb hP.periodic hm.1 hy hs (.inl (hL ▸ mem_range_self (e.scale*s)))
  obtain ⟨a⟩ := visits (e.tour L) hp (e.tour_primitive L hno)
  have bound {x : ℝ} (hx : x ∈ (fun z => ((u.change hb).map z).2) '' Γ) : x ∈ Icc a.l a.h := by
    obtain ⟨z,hz,rfl⟩ := hx
    have h : e.map z ∈ range (e.tour L).z := by rw [e.tour_range L,hL]; exact mem_image_of_mem _ hz
    obtain ⟨t,he⟩ := h
    simpa only [he,e,u.oriented_height hb] using a.all t
  let v : u.Pair hb L := ⟨a, ⟨(bound hw).1.trans_lt w.low, w.inner.trans_le (bound hw').2⟩,
    (u.rep hb).smooth, Side.pull_line _ (u.rep hb) _⟩
  rw [← hL] at hs hP
  obtain ⟨s⟩ := v.pair hP hno
  exact ⟨hj,L,v,u.ordinary_cap hb v s hm hy hs hP ht,hP,⟨s⟩⟩

end Oblique.Lower
end
end FourCycles
