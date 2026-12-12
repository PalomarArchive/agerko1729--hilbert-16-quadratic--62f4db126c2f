module

public import FourCycles.RestrictedLines
public import FourCycles.Folding

@[expose] public section

/-!
# Secants for testing a quadratic fit

Dilation of either projection preserves comparison of its
adjacent secants. The interior slope may decrease before
entering its strictly convex portion.
-/

namespace FourCycles.Response.Order

open Set Filter
open scoped Topology

noncomputable section

/-- A profile together with its first energy response. -/
structure Profile (r : ℝ) extends Wave r, Varying r

namespace Profile

variable {r s t K : ℝ} {p : Profile r} {q : Profile s}

def take (p : Profile r) (ht : t ∈ Ioc 0 r) : Profile t where
  toWave := p.toWave.take ht
  T := (p.toVarying.take ht.2).T
  Tcont := (p.toVarying.take ht.2).Tcont
  Td := (p.toVarying.take ht.2).Td
  Tlim := (p.toVarying.take ht.2).Tlim
  zexp := (p.toVarying.take ht.2).zexp

def data {c : Perko.Chart} {M τ : ℝ → ℝ} {E h : ℝ} {s : Response.Side c}
    (d : s.Data M τ E h) (f : d.v.Folding) (hr : r = τ E) : Profile r where
  toWave := d.wave f hr
  T := (d.curve.take hr.le).T
  Tcont := (d.curve.take hr.le).Tcont
  Td := (d.curve.take hr.le).Td
  Tlim := (d.curve.take hr.le).Tlim
  zexp := (d.curve.take hr.le).zexp

def row (p : Profile r) := Ioc 0 (p.U 0)

def sec (f : ℝ → ℝ) (x y : ℝ) := (f y-f x)/(y-x)

def down (p : Profile r) (strong : Prop) : Prop :=
  ∀ x y z, x ∈ p.row → z ∈ p.row → x < y → y < z →
    sec p.S y z ≤ sec p.S x y ∧ (strong → sec p.S y z < sec p.S x y)

def up (p : Profile r) (K : ℝ) (strong : Prop) : Prop :=
  ∀ x y z, x ∈ p.row → z ∈ p.row → K ≤ x → x < y → y < z → p.S x ≤ p.S y →
    sec p.S x y ≤ sec p.S y z ∧ (strong → sec p.S x y < sec p.S y z)

def low (p : Profile r) := ∀ x ∈ p.row, p.S x ≤ 1/4
def mono (p : Profile r) := MonotoneOn p.S p.row

theorem below (h : p.low) : p.toVarying.low := by
  intro t ht
  rw [p.value _ ht]
  exact h _ (Ioo_subset_Ioc_self (p.toWave.Umem ht))

private lemma dilation {ν x y a b : ℝ} {F G : ℝ → ℝ}
    (h : y-x = ν*(b-a)) (hν : 0 < ν) (hab : a < b) :
    ν*sec G x y - sec F a b = ((G y-F b)-(G x-F a))/(b-a) := by
  unfold sec
  rw [h]
  have hn := (sub_pos.mpr hab).ne'
  field_simp
  ring

theorem line {D U : Prop} (hd : p.down D) (hu : q.up K U) (hm : p.mono)
    {ν i j k a b c : ℝ} (hν : 0 < ν) (hi : 0 < i) (hK : K ≤ i) (hij : i < j) (hjk : j < k)
    (hk : k ≤ q.U 0) (ha : 0 < a) (hab : a < b) (hbc : b < c) (hc : c ≤ p.U 0)
    (he : j-i = ν*(b-a)) (he' : k-j = ν*(c-b)) (hneg : q.S i ≤ p.S a)
    (hpos : p.S b ≤ q.S j) (hstrict : D ∨ U ∨ q.S i < p.S a) : p.S c < q.S k := by
  have ha' : a ∈ p.row := ⟨ha,(hab.trans hbc).le.trans hc⟩
  have hb' : b ∈ p.row := ⟨ha.trans hab,hbc.le.trans hc⟩
  have hc' : c ∈ p.row := ⟨ha.trans (hab.trans hbc),hc⟩
  have hqi := hneg.trans ((hm ha' hb' hab.le).trans hpos)
  have hq := hu i j k ⟨hi,(hij.trans hjk).le.trans hk⟩ ⟨hi.trans (hij.trans hjk),hk⟩ hK hij hjk hqi
  have hp := hd a b c ha' hc' hab hbc
  have h₀ := dilation (F := p.S) (G := q.S) he hν hab
  have h₁ := dilation (F := p.S) (G := q.S) he' hν hbc
  have hstart : 0 ≤ ν*sec q.S i j - sec p.S a b := by
    rw [h₀]; exact div_nonneg (by linarith only [hneg,hpos]) (sub_nonneg.mpr hab.le)
  have hend : 0 < ν*sec q.S j k - sec p.S b c := by
    rcases hstrict with hh|hh|hh
    · linarith only [hstart,mul_le_mul_of_nonneg_left hq.1 hν.le,hp.2 hh]
    · linarith only [hstart,mul_lt_mul_of_pos_left (hq.2 hh) hν,hp.1]
    · have hs : 0 < ν*sec q.S i j - sec p.S a b := by
        rw [h₀]; exact div_pos (by linarith only [hh,hpos]) (sub_pos.mpr hab)
      exact hs.trans_le (sub_le_sub (mul_le_mul_of_nonneg_left hq.1 hν.le) hp.1)
  rw [h₁,lt_div_iff₀ (sub_pos.mpr hbc)] at hend
  linarith only [hend,hpos]

theorem inside {x : ℝ} (ht : t ∈ Ioc 0 r) (hx : x ∈ (p.take ht).row) : x+p.U t ∈ p.row :=
  ⟨add_pos_of_pos_of_nonneg hx.1 (p.toWave.base ht),le_sub_iff_add_le.mp hx.2⟩

theorem low_take (ht : t ∈ Ioc 0 r) (h : p.low) : (p.take ht).low :=
  fun _ hx => h _ (inside ht hx)

theorem mono_take (ht : t ∈ Ioc 0 r) (h : p.mono) : (p.take ht).mono :=
  fun _ hx _ hy he => h (inside ht hx) (inside ht hy) (add_le_add_left he _)

theorem sec_take (ht : t ∈ Ioc 0 r) (x y : ℝ) :
    sec (p.take ht).S x y = sec p.S (x+p.U t) (y+p.U t) := by
  rw [sec,sec,add_sub_add_right_eq_sub]
  rfl

theorem down_take (ht : t ∈ Ioc 0 r) {D : Prop} (hd : p.down D) : (p.take ht).down D := by
  intro x y z hx hz hxy hyz
  simp only [sec_take]
  exact hd _ _ _ (inside ht hx) (inside ht hz) (add_lt_add_left hxy _) (add_lt_add_left hyz _)

theorem up_take (ht : t ∈ Ioc 0 r) {D : Prop} (hd : p.up K D) : (p.take ht).up (K-p.U t) D := by
  intro x y z hx hz hK hxy hyz he
  simp only [sec_take]
  exact hd _ _ _ (inside ht hx) (inside ht hz) (sub_le_iff_le_add.mp hK)
    (add_lt_add_left hxy _) (add_lt_add_left hyz _) he

structure Outer (p : Profile r) : Prop where
  low : p.low
  increases : StrictMonoOn p.S p.row
  concave : StrictConcaveOn ℝ p.row p.S

theorem Outer.down (h : p.Outer) : p.down True := by
  intro x y z hx hz hxy hyz
  have hh := h.concave.neg.slope_strict_mono_adjacent hx hz hxy hyz
  have hs : sec p.S y z < sec p.S x y := by
    simp only [Pi.neg_apply,neg_sub_neg] at hh
    unfold sec
    rw [←neg_sub (p.S y) (p.S x),←neg_sub (p.S z) (p.S y),neg_div,neg_div,neg_lt_neg_iff] at hh
    exact hh
  exact ⟨hs.le,fun _ => hs⟩

structure Inner (q : Profile s) (K θ : ℝ) : Prop where
  bounds : 0 < K ∧ K ≤ θ ∧ θ < q.U 0
  falls : StrictAntiOn q.S (Icc K θ)
  convex : StrictConvexOn ℝ (Icc θ (q.U 0)) q.S

theorem Inner.up {θ : ℝ} (h : q.Inner K θ) : q.up K True := by
  intro x y z _ hz hK hxy hyz he
  have hy : θ < y := by
    by_contra! hn
    exact he.not_gt (h.falls ⟨hK,hxy.le.trans hn⟩ ⟨hK.trans hxy.le,hn⟩ hxy)
  have hlt : sec q.S x y < sec q.S y z := by
    rcases le_or_gt θ x with hh | hh
    · exact h.convex.slope_strict_mono_adjacent ⟨hh,(hxy.trans hyz).le.trans hz.2⟩
        ⟨(hy.trans hyz).le,hz.2⟩ hxy hyz
    have hu := h.falls ⟨hK,hh.le⟩ ⟨h.bounds.2.1,le_rfl⟩ hh
    have hs : sec q.S θ y < sec q.S y z := h.convex.slope_strict_mono_adjacent
      ⟨le_rfl,h.bounds.2.2.le⟩ ⟨(hy.trans hyz).le,hz.2⟩ hy hyz
    apply lt_of_le_of_lt _ hs
    unfold sec
    gcongr
    exact sub_nonneg.mpr (hu.le.trans he)
  exact ⟨hlt.le,fun _ => hlt⟩

/-- A convex quadratic force in turn coordinates. -/
structure Parabola (p : Profile r) (L B : ℝ) : Prop where
  low : L ≤ 1/4
  sign : 0 ≤ B
  slope : ∀ x ∈ p.row, p.S x = L + B*(x-p.U 0)

namespace Parabola

variable {L B : ℝ} (h : p.Parabola L B)
include h

theorem bounded : p.low := by
  intro x hx
  rw [h.slope x hx]
  exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos h.sign (sub_nonpos.mpr hx.2))).trans h.low

theorem mono : p.mono := by
  intro x hx y hy hxy
  rw [h.slope _ hx,h.slope _ hy]
  gcongr
  exact h.sign

theorem secant {x y : ℝ} (hx : x ∈ p.row) (hy : y ∈ p.row) (hxy : x < y) : sec p.S x y = B := by
  rw [sec,h.slope x hx,h.slope y hy,div_eq_iff (sub_pos.mpr hxy).ne']
  ring

theorem down : p.down False := by
  intro x y z hx hz hxy hyz
  have hy : y ∈ p.row := ⟨hx.1.trans hxy,hyz.le.trans hz.2⟩
  simp only [h.secant hx hy hxy,h.secant hy hz hyz,le_refl,false_implies,and_self]

theorem up : p.up 0 False := by
  intro x y z hx hz _ hxy hyz _
  have hy : y ∈ p.row := ⟨hx.1.trans hxy,hyz.le.trans hz.2⟩
  simp only [h.secant hx hy hxy,h.secant hy hz hyz,le_refl,false_implies,and_self]

end Parabola

structure Test (p : Profile r) (q : Profile s) : Prop where
  low : p.low
  region : ∀ t (h₁ : t ∈ Ioc 0 r) (h₂ : t ∈ Ioc 0 s),
    ∃ K, (p.take h₁).toWave.Region (q.take h₂).toWave K ∧ Nonempty (Wave.Guide (q.take h₂).toWave K)

theorem compatible {D U : Prop} (hd : p.down D) (hu : q.up K U) (g : Wave.Guide q.toWave K)
    (hs : D ∨ U) (hl : p.low) (hm : p.mono) : Test p q := by
  refine ⟨hl,?_⟩
  intro t hp hq
  refine ⟨K-q.U t,⟨low_take hp hl,mono_take hp hm,?_⟩,⟨g.take hq⟩⟩
  intro ν i j k a b c hν hi hK hij hjk hk ha hab hbc hc he he' hn hpos
  exact line (down_take hp hd) (up_take hq hu) (mono_take hp hm)
    hν hi hK hij hjk hk ha hab hbc hc he he' hn hpos (hs.imp_right Or.inl)

theorem outer_test {L B : ℝ} (h : p.Outer) (hc : q.Parabola L B) : Test p q :=
  compatible h.down hc.up (Wave.full q.toWave) (Or.inl True.intro) h.low h.increases.monotoneOn

theorem inner_test {L B θ : ℝ} (hc : p.Parabola L B) (h : q.Inner K θ)
    (g : Wave.Guide q.toWave K) : Test p q :=
  compatible hc.down h.up g (Or.inr True.intro) hc.bounded hc.mono

theorem pair_test {θ : ℝ} (he : p.Outer) (hi : q.Inner K θ)
    (g : Wave.Guide q.toWave K) : Test p q :=
  compatible he.down hi.up g (Or.inl True.intro) he.low he.increases.monotoneOn

theorem Test.direction (h : Test p q) (h₁ : t ∈ Ioo 0 r) (h₂ : t < s)
    (he : q.z t = p.z t) (hT : p.T t ≤ q.T t) : deriv p.z t < deriv q.z t := by
  have hu := lt_min h₁.2 h₂
  have hp : min r s ∈ Ioc 0 r := ⟨h₁.1.trans hu,min_le_left _ _⟩
  have hq : min r s ∈ Ioc 0 s := ⟨h₁.1.trans hu,min_le_right _ _⟩
  obtain ⟨K,hK,⟨g⟩⟩ := h.region _ hp hq
  exact hK.direction g (e := (p.take hp).toVarying) (i := (q.take hq).toVarying)
    rfl rfl ⟨h₁.1,hu⟩ he hT

theorem Test.earlier (h : Test p q) {a b : ℝ} (ha : 0 < a) (hab : a < b) (hbt : b < t)
    (h₁ : t ≤ r) (h₂ : t ≤ s) (he : q.z t ≤ p.z t) (hb : p.z b < q.z b) : p.z a < q.z a := by
  have ht := (ha.trans hab).trans hbt
  obtain ⟨K,hK,⟨g⟩⟩ := h.region _ ⟨ht,h₁⟩ ⟨ht,h₂⟩
  exact (hK.order g).earlier ha hab hbt le_rfl he hb

end Profile

end
end FourCycles.Response.Order
