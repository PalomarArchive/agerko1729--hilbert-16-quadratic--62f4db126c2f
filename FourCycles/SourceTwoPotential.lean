module

public import FourCycles.SourceCeiling

@[expose] public section

/-!
# The low-index potential comparison (§11.3)

At a bad pair both the primitive and, in the intermediate
range, the product of height and force have the wrong order
for the inequalities at their common slope.
-/
noncomputable section
open Set
namespace FourCycles.Saddle.SourceChecks
variable {p : Params} (s : Source p)
include s

theorem X_square {y : ℝ} (hy : 0 < y) (hn : y ≠ p.A) :
    (y/S p y)^2*X p.q p.A y (actual p)^2 = s.curvature y^2 := by
  rw [X_eq s hy hn]
  have := S_pos p hy
  field_simp

theorem impossible (hq : p.q < 1/3) (ha : p.A < (1+p.q)/p.k) (hm : matched p)
    {x y μ : ℝ} (hx : x ∈ Ioo 0 p.A) (hy : p.A < y) (hμ : μ ∈ Ioo 0 1)
    (hf : 0 < W p x) (hw : W p y = μ*W p x) (hs : slope p y = slope p x)
    (hc : s.curvature x ≤ μ*s.curvature y)
    (hh : μ*height p x < height p y) (he : μ^2*potential p x < potential p y) : False := by
  have hp := s.hp.1.trans hy
  have h₁ := s.left hx
  have h₂ := pos_of_mul_pos_right (h₁.2.trans_le hc) hμ.1.le
  have h₃ := (s.right hy (hs.trans_lt h₁.1).le h₂.le).2
  have hW := hw.symm ▸ mul_pos hμ.1 hf
  have htc : T p.q p.A x (actual p) = T p.q p.A y (actual p) := by rw [T_eq hx.1 hx.2.ne,T_eq hp hy.ne',hs]
  have ht : 0 < T p.q p.A y (actual p) := by rw [T_eq hp hy.ne',hs];exact sub_pos.mpr h₁.1
  have hxx : 0 < X p.q p.A y (actual p) := by rw [X_eq s hp hy.ne'];exact div_pos (mul_pos h₂ (S_pos p hp)) hp
  have hq' := s.hq
  have hS : 0 < 1-2*p.q := by linarith
  have hsq : s.curvature x^2 ≤ μ^2*s.curvature y^2 := by
    rw [←mul_pow]
    exact pow_le_pow_left₀ h₁.2.le hc 2
  have hshift (hA : 0 < energy p p.A) : μ^2*energy p x < energy p y := by
    unfold potential at he
    have hu : μ^2 < 1 := by nlinarith only [hμ.1,hμ.2]
    linarith only [he,mul_lt_mul_of_pos_right hu hA]
  have hbad {f : ℝ → ℝ} (hl : T p.q p.A x (actual p)^3 < f x*s.curvature x^2)
      (hr : f y*s.curvature y^2 < T p.q p.A y (actual p)^3) (hord : μ^2*f x < f y) : False := by
    rw [htc] at hl
    have hv := pos_of_mul_pos_left ((pow_pos ht 3).trans hl) (sq_nonneg _)
    linarith only [hl,hr,mul_le_mul_of_nonneg_left hsq hv.le,mul_lt_mul_of_pos_right hord (sq_pos_of_pos h₂)]
  rcases le_or_gt p.A 1 with hA|hA
  · have hv := (cone s hq).right_location hA h₃ hxx
    have hu := tail_large s hq hv
    have hbase (z : ℝ) (hz : z ∈ Ioc 0 p.A) := energy_floor s hq hA hu hW hz
    have hpos := (base_pos s hq).trans (hbase p.A (right_mem_Ioc.mpr s.hp.1))
    have henergy := hshift (energy_positive (pos_of_mul_pos_right hpos (mul_pos hq' hS).le))
    refine hbad (f := fun x => p.q*(1-2*p.q)*energy p x) ?_ ?_ ?_
    · have hlow := (cone s hq).small_left hA hx
      have hlt := hlow.trans_le (mul_le_mul_of_nonneg_right (hbase x (Ioo_subset_Ioc_self hx)).le (sq_nonneg _))
      simpa only [Ebar,mul_assoc,X_square s hx.1 hx.2.ne] using hlt
    · have hlt := small_cube s hq hA hv ht hxx
      simpa only [Ebar,mul_assoc,X_square s hp hy.ne'] using hlt
    linarith only [mul_lt_mul_of_pos_left henergy (mul_pos hq' hS)]
  have hmid : p.A ∈ Ioo 1 ((1+p.q)/(1-p.q)) := ⟨hA,ha⟩
  have henergy := hshift (middle_energy s hq hA.le hm)
  have hF : F p p.A < 0 := mul_neg_of_pos_of_neg (S_pos p s.hp.1) (K_neg s s.hp.1 hA.le)
  have ho : μ*(-F p x) < -F p y := by
    rw [height_eq p (by linarith)] at hh
    linarith only [hh,mul_lt_mul_of_neg_right hμ.2 hF]
  refine hbad (f := weighted p) ?_ ?_ ?_
  · have hlt := ((cone s hq).mid_left hmid hx).trans_le
      (mul_le_mul_of_nonneg_right (P_bounds s hx.1 hx.2.ne hq).1 (sq_nonneg _))
    simpa only [Pbar,mul_assoc,X_square s hx.1 hx.2.ne] using hlt
  · have hlt := middle_cube s hq hmid h₃ hy ht hxx
    simpa only [Pbar,mul_assoc,X_square s hp hy.ne'] using hlt
  have hscore : μ^2*((1+p.q)*(-F p x)*W p x+(1-2*p.q)*energy p x) <
      (1+p.q)*(-F p y)*W p y+(1-2*p.q)*energy p y := by
    rw [hw]
    linarith only [mul_lt_mul_of_pos_left henergy hS,
      mul_lt_mul_of_pos_left ho (mul_pos (show 0 < 1+p.q by linarith) (mul_pos hμ.1 hf))]
  unfold weighted
  linarith only [mul_lt_mul_of_pos_left hscore (div_pos (mul_pos hq' s.hk) (show (0:ℝ) < 2 by norm_num))]

end FourCycles.Saddle.SourceChecks
namespace FourCycles.Saddle.LowIndex
variable {p : Params} (hi : LowIndex p)
include hi

theorem positive_small (ha : p.α < 0) (hq : 0 < p.q) (hlim : p.p < eta p) : WaveTest p := by
  intro l n m r hr hm a
  have hp : p.indefinite := ⟨hi.reg.1,hi.C,hq,by linarith [hi.hi]⟩
  have hu : eta p < 2/3 := by unfold eta;linarith [hi.hi]
  have hA : p.A < (1+p.q)/p.k := by
    rw [lt_div_iff₀ hi.hk]
    unfold Params.p eta at hlim
    rw [div_lt_iff₀ (by linarith [hi.reg.1])] at hlim
    unfold Params.k
    linarith only [hlim]
  obtain ⟨s⟩ := source_of_match hp ha hm (.inr (hlim.trans hu))
  have hc := a.curved hr s
  refine ⟨fun _ hx => (hc.cap _ hx).trans hc.quarter,(a.joined hr hi.reg).order hc ?_⟩
  intro i j μ b
  obtain ⟨hx,hx'⟩ := a.exterior_y hr hi.reg b.right
  obtain ⟨hy,hy'⟩ := a.interior_y hr hi.reg b.left
  have hf := a.exterior_pos hr hi.reg b.right
  have hw := b.force
  have hs := b.eqn
  have hd := b.curvature
  have hq' : p.q < 1/2 := by linarith [hi.hi]
  have he := b.potential _ _ (a.right_primitive hr hp hq') (a.left_primitive hr hp hq')
  rw [a.we,Function.comp_apply] at hf
  rw [a.we,a.wi,Function.comp_apply,Function.comp_apply] at hw
  rw [a.se,a.si,Function.comp_apply,Function.comp_apply] at hs
  rw [(a.interior_d hr s b.left).deriv,(a.exterior_d hr s b.right).deriv] at hd
  exact SourceChecks.impossible s hi.hi hA hm hx hy ⟨b.pos,b.one⟩ hf hw hs hd (by rw [hx',hy'];exact b.height) he

theorem bounded_test (ha : p.α < 0) (hlim : p.p ≤ p.pStar) : WaveTest p := by
  rcases lt_or_gt_of_ne hi.reg.2.2.1 with hq|hq
  · exact hi.negative_bounded ha hq hlim
  rcases le_or_gt (eta p) p.p with h|h
  · exact hi.line_bounded ha hlim h
  exact hi.positive_small ha hq h

theorem bounded_two (hlim : p.p ≤ p.pStar) {m : Plane} (he : p.field.eval m = 0) (hy : p.A < m.2) :
    (p.field.nest m).encard ≤ 2 :=
  hi.radial_count hlim he hy (fun _ _ _ h hu ha => h.bounded_test ha hu)

theorem bounded_no_four (ha : p.α < 0) (hlim : p.p ≤ p.pStar) : ¬p.field.upperFour := by
  rintro ⟨m,hy,_,hn⟩
  have h := Perko.Chart.strong_mark hn
  have hm := ((disk_marks p.field).subset_good h).1
  have hv := (hn.trans (p.field.hyperbolic_count m)).trans
    (hi.bounded_two hlim hm (Params.source_height hi.reg ha hy h))
  norm_num at hv

end FourCycles.Saddle.LowIndex
