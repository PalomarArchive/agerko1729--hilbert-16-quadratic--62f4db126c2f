module

public import FourCycles.MirrorClock
public import FourCycles.SlideFold

@[expose] public section

/-!
# Sign of the drift of the reflected gap

At a horizontal or rising zero, the reflected section moves
outward faster than the affine displacement. The limiting
argument only involves the rate on the open flight.
-/

namespace FourCycles.Slide
open Set Filter Response
open scoped Topology ContDiff
noncomputable section
variable {c : Perko.Chart} {s : Side c} {a x u γ k : ℝ} {w : Clock}

theorem MirrorClock.smooth (h : MirrorClock w γ) (v : Active (move s u) (a-u)) :
    AnalyticAt ℝ (Function.uncurry (travel s w)) (u,a) := by
  obtain ⟨ht,hz⟩ := (move_shape s v.unit u).coordinates v
  have hx : ContDiffAt ℝ ω (fun p : Plane => (p.1,p.2-p.1)) (u,a) :=
    contDiffAt_fst.prodMk (contDiffAt_snd.sub contDiffAt_fst)
  have hd := (h.analytic _ v.pos_time).contDiffAt (n := ω)
  exact ((hz.contDiffAt.comp (u,a) hx).sub
    (hd.comp (u,a) (ht.contDiffAt.comp (u,a) hx))).analyticAt

theorem Active.mirror_actual (v : Active s a) (f : v.datum.v.Folding) :
    Cubic.Reflected.Actual (v.sample f rfl).arc (v.sample f rfl).wave :=
  Cubic.Reflected.of_data v.datum f v.index.τ_eq.symm

theorem Active.outward (h : Active s a) (f : h.datum.v.Folding)
    (ha : 0 ≤ s.a 0) (hb : s.a 0=0 → s.b 0 < 0)
    (hk : s.a 0 ≠ 0 → ∃ v < k, ∀ᶠ x in 𝓝[<] ((graph s).duration a),
      (h.sample f rfl).wave.toWave.k x ≤ v) :
    let z := (graph s).path.z a
    s.a 0*((1-z^2)/2)+2*z*s.b 0/(speed ((graph s).E a)+speed ((graph s).N a)) < s.a 0*k := by
  let v := h.datum
  let r := h.index.τ ((graph s).E a)
  have hz : (graph s).path.z a=v.v.z r :=
    (h.sample f h.index.τ_eq).readings.1
  have hp : speed ((graph s).E a)=v.v.p r := v.v.speed_start.1.symm
  have hn : speed ((graph s).N a)=v.v.n r := by
    rw [←h.index.M_eq]; exact v.v.speed_start.2.symm
  have hr : 0 < r := v.v.duration_pos
  have hs : 0 < v.v.p r+v.v.n r := (v.wave f rfl).speed_pos ⟨hr,le_rfl⟩
  have hv := (v.v.z_bounds ⟨hr,le_rfl⟩).1
  dsimp only; rw [hz,hp,hn]
  rcases ha.eq_or_lt with he | he
  · rw [←he,zero_mul,zero_mul,zero_add]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos two_pos hv) (hb he.symm)) hs
  obtain ⟨b,hb,hb'⟩ := hk he.ne'
  change ∀ᶠ x in 𝓝[<] ((graph s).duration a), (v.wave f rfl).k x ≤ b at hb'
  rw [←h.index.τ_eq] at hb'
  have hh := mul_lt_mul_of_pos_left ((le_of_tendsto (rate_limit v f h.positive he.ne') hb').trans_lt hb) he
  convert! hh using 1
  dsimp only [r]
  field_simp

theorem MirrorClock.travel_pos (h : MirrorClock w γ) (v : Active s a)
    (hi : let t := (graph s).path.t a; let z := (graph s).path.z a
      s.a 0*((1-z^2)/2)+2*z*s.b 0/(speed ((graph s).E a)+speed ((graph s).N a)) <
      s.a 0*(A t (w.z t)/w.u t)) :
    0 < deriv (fun u => travel s w u a) 0 := by
  let P := fun u => speed ((graph (move s u)).E (a-u))
  let N := fun u => speed ((graph (move s u)).N (a-u))
  let T := fun u => (graph (move s u)).duration (a-u)
  have hp : P 0=speed ((graph s).E a) := by simp [P]
  have hn : N 0=speed ((graph s).N a) := by simp [N]
  have ht : T 0=(graph s).path.t a := by simp [T]; rfl
  let q := v.shots.some
  have hP : 0 < P 0 := by rw [hp,(q.speeds v.toReturning v.unit).1]; exact (q.signs v.toReturning v.unit).1
  have hN : 0 < N 0 := by rw [hn,(q.speeds v.toReturning v.unit).2]; exact neg_pos.mpr (q.signs v.toReturning v.unit).2
  obtain ⟨h₁,h₂,h₃⟩ := q.moving v.toReturning v.unit
  let k := A (T 0) (w.z (T 0))/w.u (T 0)
  have hv : DifferentiableAt ℝ (fun u => Response.z (P u) (N u)) 0 ∧
      k*deriv T 0 < deriv (fun u => Response.z (P u) (N u)) 0 := by
    apply slide_variation (v := 1) (w := 0) (a := s.a 0) (b := s.b 0) hP hN zero_lt_one
    · simpa only [hp,one_mul,zero_mul,add_zero] using h₁
    · simpa only [hn,one_mul,zero_mul,add_zero] using h₂
    · simpa only [hp,hn,neg_one_mul] using h₃
    unfold k
    rw [hp,hn,ht]
    exact hi
  have hw := (h.unit (T 0) (ht.symm ▸ v.pos_time)).value
  change HasDerivAt T _ 0 at h₃
  change 0 < deriv ((fun u => Response.z (P u) (N u)) - w.z ∘ T) 0
  rw [(hv.1.hasDerivAt.sub (hw.comp 0 h₃.differentiableAt.hasDerivAt)).deriv,sub_pos]
  exact hv.2

theorem MirrorClock.bends (h : MirrorClock w γ) (v : Active s a) (f : v.datum.v.Folding)
    (hc : (graph s).path.z a=w.z ((graph s).path.t a) →
      (graph s).path.u a=w.u ((graph s).path.t a) → w.h ((graph s).path.t a) < (graph s).path.g a)
    (hz : gap (graph s).path w a=0) (hd : deriv (gap (graph s).path w) a=0) :
    deriv (deriv (gap (graph s).path w)) a < 0 := by
  have hv := (v.sample f rfl).motion
  have hw := (eventually_gt_nhds v.pos_time).mono (fun t ht => h.unit t ht)
  have x := hv.self_of_nhds
  have y := hw.self_of_nhds
  rw [curvature (hv.and (x.time.continuousAt.eventually hw)) hz hd]
  exact mul_neg_of_pos_of_neg (div_pos (mul_pos (sq_pos_of_pos x.pos) y.advance) y.pos)
    (sub_neg.mpr (hc (sub_eq_zero.mp hz) (common x y hz hd)))

end
end FourCycles.Slide
