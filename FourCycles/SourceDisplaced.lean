module

public import FourCycles.SourceFar
public import FourCycles.SourceLine

@[expose] public section

/-! # The earlier sample on a displaced comparison line (§11.4) -/

noncomputable section
open Set
namespace FourCycles.Saddle.CommonSource
variable {p : Params} (s : CommonSource p)

structure Displaced (p : Params) (u v : ℝ) : Prop where
  low : u ∈ Ioo 0 p.A
  high : p.A < v
  height : Saddle.height p u < Saddle.height p v
  force : W p u < W p v

include s

theorem after_sample (ha : p.α < 0) (hp : eta p ≤ p.p)
    (cap : ∀ {u v}, Displaced p u v → ∀ x ∈ Ioc 0 u, slope p x < p.γ)
    (near : ∀ {u v}, Displaced p u v → ∀ x y ν, x ∈ Ioo 0 u → v < y → ν ∈ Ioo 0 1 →
      height p v-ν*height p u < height p y-ν*height p x → 0 < Source.D p (z y) →
      slope p y = slope p x → ν*C2 p y < C2 p x)
    {l n m r : ℝ} (hr : SourceRows p l n m) (a : Waves p l n r) :
    ∀ t ∈ Ioo 0 r, a.i.z t < a.e.z t := by
  intro t ht
  by_contra! hn
  have hq : p.q ≤ p.p := by unfold eta at hp;linarith [s.h.hi]
  have H := s.h.reg
  obtain ⟨k,ν,h⟩ := (a.joined hr H).last ht hn
  have hR : Icc (a.i.U k) (a.i.U 0) ⊆ Ioc 0 (a.i.U 0) :=
    fun _ hx => ⟨(a.i.Umem h.mem).1.trans_le hx.1,hx.2⟩
  have hL : Icc (a.e.U k) (a.e.U 0) ⊆ Ioc 0 (a.e.U 0) :=
    fun _ hx => ⟨(a.e.Umem h.mem).1.trans_le hx.1,hx.2⟩
  obtain ⟨j,hj,hheight,hforce⟩ := h.sample
  have hj' : j ∈ Ioo 0 r := ⟨h.mem.1.trans hj.1,hj.2⟩
  let u := left p (a.e.U j)
  let v := right p (a.i.U j)
  obtain ⟨hu,hu'⟩ := a.exterior_y hr H (Ioo_subset_Ioc_self (a.e.Umem hj'))
  obtain ⟨hv,hv'⟩ := a.interior_y hr H (Ioo_subset_Ioc_self (a.i.Umem hj'))
  have sample : Displaced p u v :=
    ⟨hu,hv,by rw [hu',hv'];exact hheight,by rwa [a.we,a.wi,Function.comp_apply,Function.comp_apply] at hforce⟩
  have hjk := h.line (left_mem_Icc.mpr h.mem.2.le) (Ioo_subset_Icc_self hj) hj.1
  have hleft {i : ℝ} (hi : i ∈ Icc (a.e.U k) (a.e.U 0)) : left p i ∈ Ioo 0 u := by
    obtain ⟨hx,hx'⟩ := a.exterior_y hr H (hL hi)
    refine ⟨hx.1,?_⟩
    have hg := a.e.falling (Ioo_subset_Icc_self h.mem) (Ioo_subset_Icc_self hj') hj.1
    by_contra! he
    have hd := (height_anti p H).antitoneOn (Ioo_subset_Ioc_self hu) (Ioo_subset_Ioc_self hx) he
    rw [hu',hx'] at hd
    exact (hg.trans_le hi.1).not_ge hd
  have hright {i : ℝ} (hi : i ∈ Icc (a.i.U k) (a.i.U 0)) : v < right p i := by
    obtain ⟨hy,hy'⟩ := a.interior_y hr H (hR hi)
    apply ((height_mono p H).lt_iff_lt hv.le hy.le).mp
    rw [hv',hy']
    exact (a.i.falling (Ioo_subset_Icc_self h.mem) (Ioo_subset_Icc_self hj') hj.1).trans_le hi.1
  have hpos {i : ℝ} (hi : i ∈ Icc (a.i.U k) (a.i.U 0)) : 0 < W p (right p i) := by
    have hh := h.positive_after hi
    rwa [a.wi,Function.comp_apply] at hh
  obtain ⟨b,hb,c,hc,he,hs,hcurv⟩ := h.slope_contact (p.gamma_lt_quarter H.2.2.2).le
    (fun _ hx => (a.interior_c hr H hx).differentiableAt)
    (fun _ hx => (a.exterior_c hr H hx).differentiableAt)
    (by intro i hi;rw [a.se,Function.comp_apply];exact (cap sample _ (Ioo_subset_Ioc_self (hleft hi))).le)
    (by
      intro i hi hs
      rw [a.si,Function.comp_apply] at hs
      rw [(a.interior_c hr H (hR hi)).deriv]
      exact s.slope_fall ha hq (hv.trans (hright hi)) (hpos hi) hs)
  let x := left p c
  let y := right p b
  have hx := hleft hc
  have hy := hright hb
  have hy' := s.h.reg.1.trans (hv.trans hy)
  rw [a.si,a.se,Function.comp_apply,Function.comp_apply] at hs
  rw [(a.interior_c hr H (hR hb)).deriv,(a.exterior_c hr H (hL hc)).deriv] at hcurv
  have hoff : height p v-ν*height p u < height p y-ν*height p x := by
    rw [hv',hu',(a.interior_y hr H (hR hb)).2,(a.exterior_y hr H (hL hc)).2,he]
    exact hjk
  rcases lt_or_ge 0 (p.k*p.A+p.q*y) with ht|ht
  · have hd : 0 < Source.D p (z y) := by
      rw [s.pole_num hy']
      have := s.h.reg.1
      exact div_pos ht (by positivity)
    exact hcurv.not_gt (near sample _ _ _ hx hy ⟨h.nu,h.nu_lt⟩ hoff hd hs)
  have hneg : p.q < 0 := neg_of_mul_neg_left (by linarith only [ht,mul_pos s.h.hk s.h.reg.1]) hy'.le
  have hf := s.far_negative (hv.trans hy) hneg ht (hpos hb).le
    (hs.trans_lt (cap sample _ (Ioo_subset_Ioc_self hx))).le
  have hg := s.slope_sample ha hneg hx.1 hx.2.le hu.2 hv hy.le sample.height sample.force hs
  exact hcurv.not_gt ((mul_neg_of_pos_of_neg h.nu hf).trans hg)

theorem before_peak (ha : p.α < 0) (hp : eta p ≤ p.p) (hb : p.p ≤ s.w.b) : WaveTest p := by
  intro l n m r hr _ a
  refine ⟨?_,s.after_sample ha hp ?_ ?_ hr a⟩
  · intro i hi
    rw [a.se,Function.comp_apply]
    exact ((s.left_cap hb (a.exterior_y hr s.h.reg hi).1).trans (p.gamma_lt_quarter s.h.reg.2.2.2)).le
  · intro u v d x hx
    exact s.left_cap hb ⟨hx.1,hx.2.trans_lt d.low.2⟩
  intro u v d x y ν hx hy hν ho hd hs
  have hv := height_pos p s.h.reg d.low.1 d.low.2.ne
  exact s.near_order ha hb hp ⟨hx.1,hx.2.trans d.low.2⟩ (d.high.trans hy) hν
    (by linarith only [ho,d.height,mul_lt_mul_of_pos_right hν.2 hv]) hd hs

end FourCycles.Saddle.CommonSource
