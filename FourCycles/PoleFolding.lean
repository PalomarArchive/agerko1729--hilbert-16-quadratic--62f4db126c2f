module

public import FourCycles.PoleCoordinate

@[expose] public section

/-! # The two physical waves in the negative sink comparison -/
namespace FourCycles.DoubleParams.PoleCoordinate
open Set Filter
open scoped Topology
noncomputable section

variable {p : DoubleParams} {s : Response.Side p.chart} {B r E T : ℝ} {M τ : ℝ → ℝ}

namespace Band
variable (b : Band s B) (d : s.Data M τ E T) (ht : T < B)

include b ht in
theorem top : 0 < height s d.v.h ∧ height s d.v.h < height s B := by
  have he : d.v.h < B := d.height.trans_lt ht
  have hm : d.v.h ∈ Icc 0 B := ⟨d.v.pos.le,he.le⟩
  have hh : height s 0 < height s d.v.h := b.mono ⟨le_rfl,b.span.le⟩ hm d.v.pos
  rw [origin] at hh
  exact ⟨hh,
    b.mono hm ⟨b.span.le,le_rfl⟩ he⟩

def fold : d.v.Folding where
  H := height s
  W := b.force
  S := b.slope
  origin := origin s
  height x hx := by
    have hy := zero_lt_one.trans (b.high x ⟨hx.1,hx.2.trans (d.height.trans_lt ht).le⟩)
    rw [d.drag,drag s b.reg b.unit hy]
    exact hd s b.reg hy
  folded x hx := by
    have hu : x ∈ Ioc 0 B := ⟨hx.1,(hx.2.trans (d.height.trans_lt ht)).le⟩
    have hy := b.high x (Ioc_subset_Icc_self hu)
    have ha : p.A (s.y x) ≠ 0 := mul_ne_zero (sub_pos.mpr hy).ne'
      (left_ne_zero_of_mul (b.along x hu).ne')
    rw [Response.Traversal.force,d.drag,d.force,PoleCoordinate.force s b.reg b.unit
      (zero_lt_one.trans hy) ha]
    change _ = -p.D (s.y (b.rev.x (height s x)))
    rw [b.rev.left x (Ioc_subset_Icc_self hu)]
  slope x hx := b.fd ⟨hx.1,hx.2.trans_lt (b.top d ht).2⟩

def wave (hr : r=τ E) := d.wave (b.fold d ht) hr

theorem wave_top (hr : r=τ E) : (b.wave d ht hr).U 0 = height s d.v.h := by
  change height s (d.v.X 0) = _
  rw [d.v.Xstop]

theorem readings (hr : r=τ E) : p.Readings (b.wave d ht hr) b.Z := by
  constructor
  intro x hx
  rw [b.wave_top] at hx
  exact b.data ⟨hx.1,hx.2.trans_lt (b.top d ht).2⟩

theorem exterior (hl : p.largeNegative) (hg : p.gapBounds) (hs : 0 < s.e) (hr : r=τ E) :
    Cubic.Ordinary.Exterior (b.wave d ht hr) (min 0 p.γ) := by
  apply (b.readings d ht hr).exterior b.reg hl hg
  intro t h
  rw [b.wave_top] at h
  have hm := (b.row ⟨h.1,h.2.trans_lt (b.top d ht).2⟩).2
  exact one_div_lt_one_div_of_lt (sub_pos.mpr b.reg.1)
    (sub_lt_sub_right (sub_pos.mp (pos_of_mul_pos_left hm hs.le)) 1)

end Band

private theorem pole_left (hp : p.regular) (hV : 0 < p.V) :
    ∀ᶠ y in 𝓝 p.K, y < p.K → p.γ ≤ p.slope y := by
  let f := fun y => (y-p.K)^2*(p.L+p.U*p.b 1 y)+p.V*(p.q*y+p.k*p.K)
  have hn := (sub_pos.mpr hp.1).ne'
  have hc : ContinuousAt f p.K := by
    unfold f DoubleParams.b
    fun_prop (disch := positivity)
  have hm : f p.K = p.V*p.K := by unfold f k; ring
  have he : 0 < f p.K := hm.symm ▸ mul_pos hV (zero_lt_one.trans hp.1)
  filter_upwards [eventually_gt_nhds hp.1,continuousAt_const.eventually_lt hc he] with y hy hl hy'
  have ht := (sub_neg.mpr hy').ne
  have hw : (y-p.K)^2*p.B y = f y := by
    unfold DoubleParams.B f
    simp only [DoubleParams.b]
    field_simp
  have hb : 0 < p.B y := pos_of_mul_pos_right (hw.symm ▸ hl) (sq_nonneg _)
  have ha : p.A y < 0 := mul_neg_of_pos_of_neg (sub_pos.mpr hy) (sub_neg.mpr hy')
  unfold DoubleParams.slope
  linarith only [mul_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonneg_of_nonpos (sq_nonneg y) ha.le) hb.le]

namespace Band
variable (b : Band s B) (d : s.Data M τ E T) (ht : T < B)

theorem interior_general (hV : 0 < p.V) (hM : p.poleMix.valid) (hs : s.e < 0)
    (hm : s.m=p.K) (hr : r=τ E) {γ : ℝ} (hγ : γ ≤ p.γ) :
    ∃ K q, Cubic.Ordinary.Interior (b.wave d ht hr) γ K q := by
  have hi := b.wave_top d ht hr
  have hu := b.top d ht
  have row (x : ℝ) (hx : x ∈ Ioc 0 (height s d.v.h)) : 1 < b.Y x ∧ b.Y x < p.K := by
    obtain ⟨h₁,h₂⟩ := b.row ⟨hx.1,hx.2.trans_lt hu.2⟩
    exact ⟨h₁,sub_neg.mp (neg_of_mul_pos_left h₂ hs.le)⟩
  apply (b.readings d ht hr).inner b.reg hM _ (hi.symm ▸ hu.1) hγ
  · have h₀ : b.Y 0 = p.K := by
      change s.y (b.rev.x 0) = _
      have he := b.rev.left 0 ⟨le_rfl,b.span.le⟩
      rw [origin] at he
      rw [he]
      simpa [Response.Side.y] using hm
    have hc : ContinuousWithinAt b.Y (Icc 0 (height s B)) 0 :=
      ((yd s _).continuousAt.comp_continuousWithinAt
        (b.rev.cont 0 ⟨le_rfl,(hu.1.trans hu.2).le⟩))
    have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), b.Y t < p.K → p.γ ≤ p.slope (b.Y t) := by
      have hi' := hc.tendsto
      rw [h₀] at hi'
      exact (hi'.mono_left (nhdsWithin_le_iff.mpr (Icc_mem_nhdsGT (hu.1.trans hu.2)))).eventually
        (pole_left b.reg hV)
    obtain ⟨v,hv,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hh
    obtain ⟨u,hu₀,hu'⟩ := exists_between (lt_min hv hu.1)
    refine ⟨u,⟨hu₀,hi.symm ▸ (lt_min_iff.mp hu').2.le⟩,?_⟩
    intro x hx
    exact hγ.trans (hsub ⟨hx.1,hx.2.trans_lt (lt_min_iff.mp hu').1⟩
      (row x ⟨hx.1,hx.2.trans (lt_min_iff.mp hu').2.le⟩).2)
  · intro x hx
    rw [hi] at hx
    have he := row x hx
    exact one_div_lt_one_div_of_lt (sub_pos.mpr he.1) (sub_lt_sub_right he.2 1)

theorem interior (hl : p.largeNegative) (hg : p.gapBounds) (hs : s.e < 0)
    (hm : s.m=p.K) (hr : r=τ E) {γ : ℝ} (hγ : γ ≤ p.γ) :
    ∃ K q, Cubic.Ordinary.Interior (b.wave d ht hr) γ K q :=
  b.interior_general d ht hl.2.2.2.2.2 (p.poleMix_valid hl hg) hs hm hr hγ

end Band

theorem outer_band (hp : p.regular) {m B : ℝ} (hm : p.K ≤ m) (hB : 0 < B) :
    Band (Response.upperSide p.chart m) B := by
  refine ⟨hp,hB,rfl,?_,?_⟩
  · intro x hx
    change 1 < m+1*x
    linarith [hp.1,hx.1]
  · intro x hx
    change 0 < (m+1*x-p.K)*1
    linarith [hx.1]

theorem inner_band (hp : p.regular) {B : ℝ} (hB : 0 < B) (hl : B < p.K-1) :
    Band (Response.lowerSide p.chart p.K) B := by
  refine ⟨hp,hB,rfl,?_,?_⟩
  · intro x hx
    change 1 < p.K+(-1)*x
    linarith [hx.2]
  · intro x hx
    change 0 < (p.K+(-1)*x-p.K)*(-1)
    linarith [hx.1]

theorem upper_wave (hp : p.regular) (hl : p.largeNegative) (hg : p.gapBounds)
    {m : ℝ} (hm : p.K ≤ m) (d : (Response.upperSide p.chart m).Data M τ E T) (hr : r=τ E) :
    ∃ f : d.v.Folding, Cubic.Ordinary.Exterior (d.wave f hr) (min 0 p.γ) := by
  have ht := d.v.pos.trans_eq d.height
  have h := outer_band hp hm (by linarith : 0 < T+1)
  have hb : T < T+1 := by linarith
  exact ⟨h.fold d hb,h.exterior d hb hl hg (by norm_num [Response.upperSide]) hr⟩

theorem lower_general (hp : p.regular) (hV : 0 < p.V) (hM : p.poleMix.valid)
    (d : (Response.lowerSide p.chart p.K).Data M τ E T) (hm : T < p.K-1) (hr : r=τ E) :
    ∃ f : d.v.Folding, ∀ γ ≤ p.γ, ∃ K q, Cubic.Ordinary.Interior (d.wave f hr) γ K q := by
  obtain ⟨B,hb,hB⟩ := exists_between hm
  have h := inner_band hp ((d.v.pos.trans_eq d.height).trans hb) hB
  exact ⟨h.fold d hb,fun _ hγ => h.interior_general d hb hV hM (by norm_num [Response.lowerSide]) rfl hr hγ⟩

theorem lower_wave (hp : p.regular) (hl : p.largeNegative) (hg : p.gapBounds)
    (d : (Response.lowerSide p.chart p.K).Data M τ E T) (hm : T < p.K-1) (hr : r=τ E) :
    ∃ f : d.v.Folding, ∀ γ ≤ p.γ, ∃ K q, Cubic.Ordinary.Interior (d.wave f hr) γ K q :=
  lower_general hp hl.2.2.2.2.2 (p.poleMix_valid hl hg) d hm hr

end
end FourCycles.DoubleParams.PoleCoordinate
