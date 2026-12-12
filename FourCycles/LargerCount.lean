module

public import FourCycles.LargerMatches
public import FourCycles.LargerSlide
public import FourCycles.SaddleEnd
public import FourCycles.SlideExclude

@[expose] public section

/-!
# Exclusion of four cycles at negative index with an attracting focus

The oblique transformation gives a source between two positive
damping roots. Move the exterior section to its stationary limit
and use the strict comparison on the interior between those roots.
-/

namespace FourCycles.DoubleParams.TopSaddle
open Set Filter Slide Response Cubic.Ordinary
open scoped Topology ContDiff
noncomputable section
variable {p : DoubleParams} {J l r : ℝ} (h : TopSaddle p J)
include h

theorem panel : Panel (panelPath p J) (Icc p.K J) 1 := by
  have hs (m : ℝ) (hm : m ∈ Icc p.K J) (x : ℝ) (hx : x ∈ Ioo 0 1) :
      AnalyticAt ℝ (fun q : Plane => (panelPath p J q.1).t q.2) (m,x) ∧
      AnalyticAt ℝ (fun q : Plane => (panelPath p J q.1).z q.2) (m,x) := by
    rcases hm.2.lt_or_eq with hh|hh
    · exact h.regular_slide ⟨hm.1,hh⟩ hx
    subst m
    exact SaddleEnd.coordinates h.pos h.root h.damp h.restoring rfl rfl hx
  exact ⟨fun _ hm => h.interval hm,fun _ hm _ hx => germ_of_analytic (hs _ hm _ hx).1,
    fun _ hm _ hx => germ_of_analytic (hs _ hm _ hx).2⟩

theorem affineClock : AffineClock (target (panelPath p J J) 1) (p.slope J) := by
  rw [←h.affine_slope]
  apply h.panel.affine ⟨h.bound.le,le_rfl⟩
  rw [finish]
  intro x hx t ht
  let v := LinearSaddle.sample h.damp h.restoring hx ht
  exact ⟨_,x,v,LinearSaddle.line h.damp h.restoring hx ht,v.readings⟩

theorem outside : outerSamples (panelPath p J) p.K J 1 (min 0 p.γ) := by
  intro m hm x hx t ht
  rw [before hm.2] at ht ⊢
  have ha := mul_unit (sub_pos.mpr hm.2) hx
  obtain ⟨f,hf⟩ := h.folded hm ha ht
  exact ⟨_,_,(h.active hm ha).sample f ht,hf,rfl,rfl,rfl⟩

theorem inside (hr : r < p.K-1) (hv : ∀ x ∈ Icc l r, Active p.interiorSide x) :
    innerSamples p.interiorSide l r (min 0 p.γ) (p.slope J) := by
  intro x hx
  let v := hv x hx
  obtain ⟨f,hf⟩ := PoleCoordinate.lower_wave h.reg h.index h.gap v.datum
    (hx.2.trans_lt hr) v.index.τ_eq.symm
  obtain ⟨K,d,hi⟩ := hf _ (min_le_right 0 p.γ)
  have ht : Interior (v.sample f rfl).wave.toWave (min 0 p.γ) K d := hi
  refine ⟨v,f,K,d,ht,?_⟩
  intro y hy
  exact (top_slope h.index h.gap h.bound).trans_le (ht.floor y
    ⟨hy.1,((lt_min_iff.mp hy.2).2.le.trans_eq (v.top f rfl).symm)⟩ (lt_min_iff.mp hy.2).1.le)

theorem excludes : ¬p.upperSource := by
  intro hh
  have hm : p.K ∈ Ico p.K J := ⟨le_rfl,h.bound⟩
  have ho := h.face hm
  obtain ⟨l,r,m,hl,hr,hv,h₀,h₁,h₂,hp⟩ := larger_matches h.reg h.index hh h.bound h.root
    ho (fun _ ht => h.unit hm ht) (fun _ ht => (h.active hm ht).regular)
  have hK := h.positive hm
  have h₃ : p.interiorSide.a 0=0 := by
    rw [Side.a,show p.interiorSide.y 0=p.K by simp [Side.y,interiorSide,lowerSide],
      p.damping_eq h.reg hK.ne']
    simp [DoubleParams.A]
  have h₄ : 0 < p.interiorSide.b 0 := by
    rw [Side.b,show p.interiorSide.y 0=p.K by simp [Side.y,interiorSide,lowerSide]]
    exact div_pos (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by change (-1:ℝ)<0;norm_num)
      (sq_pos_of_ne_zero (p.interiorSide.weight_ne p.K))) (h.lower p.K hm)) hK
  apply h.panel.excludes h.bound.le (h.progress h.panel) h.affineClock
    (top_slope h.index h.gap h.bound).le h.outside (h.inside hr hv) hl h₃.ge h₄ h₀ h₁ h₂
  rw [before h.bound]
  have he (x : ℝ) (hx : x ∈ Icc l r) :
      Slide.gap (graph p.interiorSide).path (target (rescale (graph (side p p.K)).path (J-p.K)) 1) x =
        Slide.gap (graph p.interiorSide).path (target (graph p.exteriorSide).path (J-p.K)) x := by
    unfold Slide.gap
    rw [ho.equivalent (sub_pos.mpr h.bound) (show 0 < (graph p.interiorSide).path.t x from
      (hv x hx).pos_time)]
  obtain ⟨x,y,z,hx,hxy,hyz,hz,ha,hb,hc⟩ := hp
  exact ⟨x,y,z,hx,hxy,hyz,hz,(he x ⟨hx,(hxy.trans hyz).le.trans hz⟩).le.trans ha,
    hb.trans_eq (he y ⟨hx.trans hxy.le,hyz.le.trans hz⟩).symm,(he z ⟨hx.trans (hxy.trans hyz).le,hz⟩).le.trans hc⟩

end
end FourCycles.DoubleParams.TopSaddle

namespace FourCycles

theorem large_sink_test : LargeSinkTest := by
  intro p hp hl hg
  obtain ⟨J,h⟩ := DoubleParams.top_saddle hp hl hg
  exact h.excludes

theorem negative_sink {p : Params} (hp : Saddle.NegativeSink p) : ¬p.four :=
  negative_sink_of_large large_sink_test hp

end FourCycles
