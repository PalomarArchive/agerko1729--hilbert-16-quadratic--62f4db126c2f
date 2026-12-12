module

public import FourCycles.AffineClock

@[expose] public section

/-! # Varying the interior section with its turn fixed -/

namespace FourCycles.Slide
open Set Filter Response Cubic.Ordinary
open scoped Topology ContDiff
noncomputable section

variable {c : Perko.Chart} {s : Side c} {a x u γ μ K d : ℝ} {w : Clock}

theorem move_move (s : Side c) (x y : ℝ) : move (move s x) y = move s (x+y) := by
  have h : (move s x).y y=s.y (x+y) := by unfold move Side.y; dsimp; ring
  simp only [move] at h ⊢
  rw [h]

theorem move_shape (s : Side c) (hk : s.k=1) (x : ℝ) : Shape (move s) x :=
  ⟨analyticAt_const,analyticAt_const,by change AnalyticAt ℝ (fun x => s.m+s.e*x) x; fun_prop,
    fun _ _ => analyticAt_const,Eventually.of_forall fun _ => rfl,Eventually.of_forall fun _ => hk⟩

def travel (s : Side c) (w : Clock) (u a : ℝ) := gap (graph (move s u)).path w (a-u)

theorem travel_origin (s : Side c) (w : Clock) : travel s w 0=gap (graph s).path w := by
  funext x; simp [travel]

theorem AffineClock.smooth (h : AffineClock w μ) (v : Active (move s u) (a-u)) :
    AnalyticAt ℝ (Function.uncurry (travel s w)) (u,a) := by
  obtain ⟨ht,hz⟩ := (move_shape s v.unit u).coordinates v
  have hx : ContDiffAt ℝ ω (fun p : Plane => (p.1,p.2-p.1)) (u,a) :=
    contDiffAt_fst.prodMk (contDiffAt_snd.sub contDiffAt_fst)
  have hd := (h.analytic _ v.pos_time).contDiffAt (n := ω)
  exact ((hz.contDiffAt.comp (u,a) hx).sub
    (hd.comp (u,a) (ht.contDiffAt.comp (u,a) hx))).analyticAt

theorem travel_first (s : Side c) (w : Clock) (u a : ℝ) :
    deriv (travel s w u) a = deriv (gap (graph (move s u)).path w) (a-u) :=
  deriv_comp_sub_const _ _ _

theorem travel_second (s : Side c) (w : Clock) (u a : ℝ) :
    deriv (deriv (travel s w u)) a = deriv (deriv (gap (graph (move s u)).path w)) (a-u) := by
  rw [funext (travel_first s w u)]
  exact deriv_comp_sub_const _ _ _

theorem travel_col (s : Side c) (w : Clock) (u a : ℝ) :
    deriv (fun x => travel s w x a) u = deriv (fun x => travel (move s u) w x (a-u)) 0 := by
  have hx : (fun x => travel s w x a)=(fun x => travel (move s u) w (x-u) (a-u)) := by
    funext x
    rw [travel,travel,move_move,show u+(x-u)=x by ring,show a-u-(x-u)=a-x by ring]
  rw [hx,deriv_comp_sub_const (fun x => travel (move s u) w x (a-u)),sub_self]

theorem Active.inward (h : Active s a) (f : h.datum.v.Folding)
    (ha : 0 ≤ s.a 0) (hb : s.a 0=0 → 0 < s.b 0) {k : ℝ}
    (hk : (s.a 0 ≠ 0 → fast (h.sample f rfl).wave k)) :
    let z := (graph s).path.z a
    s.a 0*k < s.a 0*((1-z^2)/2)+2*z*s.b 0/(speed ((graph s).E a)+speed ((graph s).N a)) := by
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
    exact div_pos (mul_pos (mul_pos two_pos hv) (hb he.symm)) hs
  have hf : fast (Order.Profile.data v f rfl) k := by
    obtain ⟨b,hb,hb'⟩ := hk he.ne'
    refine ⟨b,hb,?_⟩
    change ∀ᶠ x in 𝓝[<] ((graph s).duration a), b < (v.wave f rfl).k x at hb'
    rwa [←h.index.τ_eq] at hb'
  have hh := mul_lt_mul_of_pos_left (hf.limit (rate_limit v f h.positive he.ne')) he
  convert! hh using 1
  dsimp only [r]
  field_simp

theorem travel_neg (v : Active s a) (h : AffineClock w μ)
    (hi : let t := (graph s).path.t a; let z := (graph s).path.z a
      s.a 0*(A t (w.z t)/w.u t) <
        s.a 0*((1-z^2)/2)+2*z*s.b 0/(speed ((graph s).E a)+speed ((graph s).N a))) :
    deriv (fun u => travel s w u a) 0 < 0 := by
  let P := fun u => speed ((graph (move s u)).E (a-u))
  let N := fun u => speed ((graph (move s u)).N (a-u))
  let T := fun u => (graph (move s u)).duration (a-u)
  let Z := Response.z (P 0) (N 0)
  have hp : P 0=speed ((graph s).E a) := by simp [P]
  have hn : N 0=speed ((graph s).N a) := by simp [N]
  have ht : T 0=(graph s).path.t a := by simp [T]; rfl
  let q := v.shots.some
  have hP : 0 < P 0 := by rw [hp,(q.speeds v.toReturning v.unit).1]; exact (q.signs v.toReturning v.unit).1
  have hN : 0 < N 0 := by rw [hn,(q.speeds v.toReturning v.unit).2]; exact neg_pos.mpr (q.signs v.toReturning v.unit).2
  obtain ⟨h₁,h₂,h₃⟩ := q.moving v.toReturning v.unit
  rw [←hp] at h₁
  rw [←hn] at h₂
  rw [←hp,←hn] at h₃
  have he : HasDerivAt (fun u => Response.z (P u) (N u))
      (-(1/P 0+1/N 0)*(s.a 0*((1-Z^2)/2)+2*Z*s.b 0/(P 0+N 0))) 0 := by
    change HasDerivAt P _ _ at h₁
    change HasDerivAt N _ _ at h₂
    convert! (h₁.sub h₂).div (h₁.add h₂) (add_pos hP hN).ne' using 1
    simp only [Pi.add_apply,Pi.sub_apply,Z,Response.z]
    field_simp; ring
  have hw := (h.unit (T 0) (ht.symm ▸ v.pos_time)).value
  change HasDerivAt T _ 0 at h₃
  change deriv ((fun u => Response.z (P u) (N u)) - w.z ∘ T) 0 < 0
  rw [(he.sub (hw.comp 0 h₃)).deriv]
  have hz : Z=(graph s).path.z a := by unfold Z; rw [hp,hn]; rfl
  dsimp only at hi
  rw [←ht,←hz,←hp,←hn] at hi
  linarith only [mul_lt_mul_of_pos_left hi (show 0 < 1/P 0+1/N 0 by positivity)]

end
end FourCycles.Slide
