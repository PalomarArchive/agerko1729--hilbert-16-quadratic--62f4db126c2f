module

public import FourCycles.WaveLine
public import FourCycles.NegativeRatio

@[expose] public section

/-! # The two physical curvatures at a failed comparison (§§10.4 and 11.4) -/

noncomputable section
open Set
namespace FourCycles.Saddle.Waves
open CommonSource
variable {p : Params} {l n m r : ℝ} (a : Waves p l n r) (hr : SourceRows p l n m)
    (hp : p.saddleRange)
include hr hp

theorem exterior_c {u : ℝ} (hu : u ∈ Ioc 0 (a.e.U 0)) :
    HasDerivAt a.e.S (C2 p (left p u)) u := by
  obtain ⟨hv,hy,_,hd⟩ := Saddle.left_spec p hp hr.low.1 hr.low.2 (a.he ▸ hu)
  have hy' := hr.low.1.trans_le hv
  rw [a.se]
  simpa only [mul_assoc,mul_inv_cancel₀ (heightD_ne p hy' hy.ne),mul_one] using
    (slope_d p hy' hy.ne).comp u hd

theorem interior_c {u : ℝ} (hu : u ∈ Ioc 0 (a.i.U 0)) :
    HasDerivAt a.i.S (C2 p (right p u)) u := by
  obtain ⟨hy,_,_,hd⟩ := Saddle.right_spec p hp hr.high (a.hi ▸ hu)
  have hy' := hp.1.trans hy
  rw [a.si]
  simpa only [mul_assoc,mul_inv_cancel₀ (heightD_ne p hy' hy.ne'),mul_one] using
    (slope_d p hy' hy.ne').comp u hd

theorem exterior_y {u : ℝ} (hu : u ∈ Ioc 0 (a.e.U 0)) :
    left p u ∈ Ioo 0 p.A ∧ height p (left p u) = u := by
  obtain ⟨hv,hy,he,_⟩ := Saddle.left_spec p hp hr.low.1 hr.low.2 (a.he ▸ hu)
  exact ⟨⟨hr.low.1.trans_le hv,hy⟩,he⟩

theorem interior_y {u : ℝ} (hu : u ∈ Ioc 0 (a.i.U 0)) :
    p.A < right p u ∧ height p (right p u) = u := by
  obtain ⟨hy,_,he,_⟩ := Saddle.right_spec p hp hr.high (a.hi ▸ hu)
  exact ⟨hy,he⟩

theorem order_line (cap : ∀ x ∈ Ioo 0 p.A, slope p x ≤ p.γ)
    (fall : ∀ y, p.A < y → 0 < W p y → slope p y = p.γ → C2 p y < 0)
    (curv : ∀ x y ν, x ∈ Ioo 0 p.A → p.A < y → 0 < W p y → ν ∈ Ioo 0 1 →
      ν*height p x < height p y → slope p y = slope p x → ν*C2 p y < C2 p x) :
    (∀ x ∈ Ioc 0 (a.e.U 0), a.e.S x ≤ 1/4) ∧ ∀ t ∈ Ioo 0 r, a.i.z t < a.e.z t := by
  have hγ := (p.gamma_lt_quarter hp.2.2.2).le
  have hcap {x} (hx : x ∈ Ioc 0 (a.e.U 0)) : a.e.S x ≤ p.γ := by
    rw [a.se,Function.comp_apply]
    exact cap _ (a.exterior_y hr hp hx).1
  refine ⟨fun _ hx => (hcap hx).trans hγ,?_⟩
  intro t ht
  by_contra! hn
  obtain ⟨k,ν,h⟩ := (a.joined hr hp).last ht hn
  have hR : Icc (a.i.U k) (a.i.U 0) ⊆ Ioc 0 (a.i.U 0) :=
    fun _ hx => ⟨(a.i.Umem h.mem).1.trans_le hx.1,hx.2⟩
  have hL : Icc (a.e.U k) (a.e.U 0) ⊆ Ioc 0 (a.e.U 0) :=
    fun _ hx => ⟨(a.e.Umem h.mem).1.trans_le hx.1,hx.2⟩
  have hpos {x} (hx : x ∈ Icc (a.i.U k) (a.i.U 0)) : 0 < W p (right p x) := by
    have hh := h.positive_after hx
    rwa [a.wi,Function.comp_apply] at hh
  obtain ⟨i,hi,j,hj,he,hs,hc⟩ := h.slope_contact hγ
    (fun _ hx => (a.interior_c hr hp hx).differentiableAt)
    (fun _ hx => (a.exterior_c hr hp hx).differentiableAt)
    (fun _ hx => hcap (hL hx)) (by
      intro x hx hs
      rw [a.si,Function.comp_apply] at hs
      rw [(a.interior_c hr hp (hR hx)).deriv]
      exact fall _ (a.interior_y hr hp (hR hx)).1 (hpos hx) hs)
  obtain ⟨hx,he'⟩ := a.exterior_y hr hp (hL hj)
  obtain ⟨hy,hf⟩ := a.interior_y hr hp (hR hi)
  rw [a.si,a.se,Function.comp_apply,Function.comp_apply] at hs
  rw [(a.interior_c hr hp (hR hi)).deriv,(a.exterior_c hr hp (hL hj)).deriv] at hc
  exact hc.not_gt (curv _ _ _ hx hy (hpos hi) ⟨h.nu,h.nu_lt⟩
    (by rw [he',hf];linarith only [he,h.offset]) hs)

end FourCycles.Saddle.Waves
namespace FourCycles.Saddle

theorem LowIndex.negative_small {p : Params} (hi : LowIndex p) (hq : p.q < 0)
    (hA : p.A ≤ 1) (ha : p.α < 0) : WaveTest p := by
  intro l n m r hr hm a
  obtain ⟨s⟩ := hi.source ha.le hm
  have hl : p.p ≤ 1/2 := (div_le_iff₀ (show 0 < 1+p.A by linarith [hi.reg.1])).mpr (by linarith)
  have hu : 1/2 ≤ p.pStar := by unfold Params.pStar Params.k;linarith
  have hb := s.peak_above hm (.inl (hl.trans hu))
  apply a.order_line hr hi.reg (fun _ h => (s.left_cap hb.le h).le)
    (fun _ h h' hs => s.small_right hq hA hb h h' hs.le)
  intro x y ν hx hy hw hν _ hs
  exact (mul_neg_of_pos_of_neg hν.1 (s.small_right hq hA hb hy hw
    (hs.trans_le (s.left_cap hb.le hx).le))).trans (s.small_left hq hA hb hx)

end FourCycles.Saddle
