module

public import FourCycles.ShotShort
public import FourCycles.SlidePanel

@[expose] public section

/-! # Signed duration from the divergence integrals on the two legs -/
namespace FourCycles.Slide
open Set Filter
open scoped Topology
noncomputable section
variable {F : Field} {w : Plane} {m : ℝ}

def Shot.trace (p : Shot F w m) := ∫ t in 0..p.d, F.trace (p.z t)

theorem short_trace {b σ : ℝ} (hb : 0 < b) (hm : w.2=m) (h₀ : (F.eval w).2=0)
    (hv : 0 < σ*acc F w) :
    ∀ᶠ y in 𝓝 w, Y σ y < σ*m → ∀ p : Shot F y m, |p.trace| < b := by
  let B := |F.trace w|+1
  have hp : 0 < B := by unfold B; positivity
  have hc : Continuous (fun u => |F.trace u|) := by
    unfold Field.trace Poly.dx Poly.dy; fun_prop
  have hu : {u | |F.trace u| < B} ∈ 𝓝 w :=
    hc.continuousAt.eventually_lt_const (by unfold B; linarith)
  filter_upwards [short_near (div_pos hb hp) hu hm h₀ hv] with y hy he p
  obtain ⟨hd,hk⟩ := hy he p
  have hg : |p.trace| ≤ B*p.d := by
    have hm := intervalIntegral.norm_integral_le_of_norm_le_const (C := B) (a := 0) (b := p.d)
      (f := fun t => F.trace (p.z t)) (fun t ht => by
        rw [Real.norm_eq_abs]
        rw [uIoc_of_le p.pos.le] at ht
        exact (hk t (Ioc_subset_Icc_self ht)).le)
    simpa only [Shot.trace,Real.norm_eq_abs,sub_zero,abs_of_pos p.pos] using hm
  exact hg.trans_lt (by linarith [(lt_div_iff₀ hp).mp hd])

variable {c : Perko.Chart} {s : Response.Side c} {a k : ℝ}

theorem Passage.trace (q : Passage s a) (h : Returning s a) :
    (graph s).duration a = q.launch.trace-q.ret.trace := by
  have ht := (sideShot.energy_d q.ret h s.unit).deriv
  have hu := (sideShot.energy_d q.launch h (Passage.rev_unit s)).deriv
  have hh : -(s.e*c.R (s.y a))*(s.weight s.m)^2/s.m ≠ 0 :=
    (div_pos (mul_pos (neg_pos.mpr h.restoring) (sq_pos_of_ne_zero (s.weight_ne _))) h.positive).ne'
  unfold Graph.duration graph
  change -Real.log (deriv (energy s s.e) a/deriv (energy s (-s.e)) a) = _
  rw [ht,hu,mul_div_mul_right _ _ hh,←Real.exp_sub,Real.log_exp]
  unfold Shot.trace; ring

theorem side_short (hk : k^2=1) (hs : 0 < s.m) (h : s.e*c.R s.m < 0)
    {t : ℝ} (ht : 0 < t) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ q : sideShot s k a, |q.trace| < t := by
  have ha : 0 < -s.e*acc (oriented c.field k) (turn c s.m) := by
    rw [orient_acc hk,turn_acc hs]
    linarith only [mul_pos (neg_pos.mpr h) hs]
  have hb : ((oriented c.field k).eval (turn c s.m)).2=0 := by
    rw [orient_eval hk]
    change k*(c.field.eval (turn c s.m)).2=0
    rw [turn_rest c hs,mul_zero]
  have he : s.y 0=s.m := by simp [Response.Side.y]
  have hc : ContinuousAt (turning s) 0 := by
    have hh : s.y 0 ≠ 0 := by rw [he]; exact hs.ne'
    unfold turning turn Response.Side.y at *
    fun_prop (disch := assumption)
  have h₀ : Tendsto (turning s) (𝓝[>] 0) (𝓝 (turn c s.m)) := by
    simpa only [turning,he] using hc.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [h₀.eventually (short_trace ht (m := s.m) rfl hb ha),self_mem_nhdsWithin] with a ha hpos
  exact ha (sideShot.direction hpos)

theorem short_side {h : ℝ} (hh : 0 < h) (hs : s.e*c.R s.m < 0)
    (ha : ∀ x ∈ Ioo 0 h, Active s x) :
    ∀ r > 0, ∃ x ∈ Ioo 0 h, (graph s).path.t x < r := by
  obtain ⟨u,hu,hv⟩ := exists_between hh
  have hp := (ha u ⟨hu,hv⟩).positive
  intro r hr
  have hr' : 0 < r/2 := half_pos hr
  have h₁ := side_short s.unit hp hs hr'
  have h₂ := side_short (Passage.rev_unit s) hp hs hr'
  have hm : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 h := Ioo_mem_nhdsGT hh
  obtain ⟨x,hx,hn,he⟩ := (hm.and (h₁.and h₂)).exists
  let q := (ha x hx).shots.some
  refine ⟨x,hx,?_⟩
  change (graph s).duration x < r
  rw [q.trace (ha x hx).toReturning]
  linarith [(abs_lt.mp (hn q.ret)).1,(abs_lt.mp (he q.launch)).2]

end
end FourCycles.Slide
