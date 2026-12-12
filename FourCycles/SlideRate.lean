module

public import FourCycles.SlideAffine

@[expose] public section

/-!
# Strict change of speed ratio under a section slide

The comparison at fixed duration also works at a zero of
damping. In the formula below the undivided restoring term
supplies the strict sign there.
-/

namespace FourCycles.Slide
open Set Filter Response Response.Order Cubic.Ordinary
open scoped Topology
noncomputable section
variable {c : Perko.Chart} {s : Side c} {M τ : ℝ → ℝ} {E h γ : ℝ}
    (d : s.Data M τ E h) (f : d.v.Folding)

theorem rate_limit (hy : 0 < s.m) (ha : s.a 0 ≠ 0) :
    Tendsto (d.wave f rfl).k (𝓝[<] (τ E))
      (𝓝 ((1-(d.v.z (τ E))^2)/2+2*d.v.z (τ E)*(s.b 0/s.a 0)/(d.v.p (τ E)+d.v.n (τ E)))) := by
  let v := d.wave f rfl
  have hr := d.v.duration_pos
  have hY : 0 < s.y 0 := by simpa only [Side.y,mul_zero,add_zero] using hy
  have hX : Tendsto d.v.X (𝓝[<] (τ E)) (𝓝 0) := by
    rw [← d.v.Xstart]
    exact Wave.end_lim hr d.v.X_cont
  have hg := ((s.smooth_b hY).continuousAt.div (s.smooth_a hY).continuousAt ha).tendsto.comp hX
  have hu := Wave.end_lim hr (v.pc.add v.nc)
  have hz := Wave.end_lim hr v.zc
  have hi := (((hz.pow 2).const_sub 1).div_const 2).add
    (((hz.const_mul 2).mul hg).div hu (v.speed_pos ⟨hr,le_rfl⟩).ne')
  refine hi.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hr] with t ht
  have hv := f.folded _ (d.v.X_interior ht)
  change (1-v.z t^2)/2+2*v.z t*(s.b (d.v.X t)/s.a (d.v.X t))/(v.p t+v.n t)=v.k t
  unfold Wave.k Wave.J Wave.speed
  change _=(1-v.z t^2)/2-2*v.z t*(f.W (f.H (d.v.X t))/(v.p t+v.n t))
  rw [←hv,Traversal.force,d.force,d.drag]
  ring

theorem section_rate (hy : 0 < s.m) (ha : 0 ≤ s.a 0) (hb : s.b 0 < 0)
    (hv : Exterior (d.wave f rfl) γ) :
    let z := (path M τ).z E
    let u := (path M τ).u E
    s.a 0*((1-z^2)/2) + 2*z*s.b 0/(speed E+speed (M E)) < s.a 0*(A (τ E) z/u) := by
  let v := Profile.data d f rfl
  have hr := d.v.duration_pos
  obtain ⟨hz,hu,_⟩ := arc_path d.arc
  change (path M τ).z E=v.z (τ E) at hz
  change (path M τ).u E=v.T (τ E) at hu
  have hp : speed E = d.v.p (τ E) := d.v.speed_start.1.symm
  have hn : speed (M E) = d.v.n (τ E) := d.v.speed_start.2.symm
  have hspeed : 0 < d.v.p (τ E)+d.v.n (τ E) := v.toWave.speed_pos ⟨hr,le_rfl⟩
  have hpos := (v.zmem _ ⟨hr,le_rfl⟩).1
  dsimp only
  rw [hz,hu,hp,hn]
  rcases ha.eq_or_lt with he|he
  · rw [←he,zero_mul,zero_add,zero_mul]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hb) hspeed
  have hlim := rate_limit d f hy he.ne'
  have hh := mul_lt_mul_of_pos_left (exterior_limit (v := v) hr hv hlim) he
  change s.a 0*((1-v.z (τ E)^2)/2+2*v.z (τ E)*(s.b 0/s.a 0)/(d.v.p (τ E)+d.v.n (τ E))) < _ at hh
  convert! hh using 1
  field_simp

/-- A common infinitesimal speed rescaling drops out of the ratio. -/
theorem slide_variation {p n τ : ℝ → ℝ} {x v w a b k : ℝ}
    (hp : 0 < p x) (hn : 0 < n x) (hv : 0 < v)
    (hdp : HasDerivAt p (v*(b/p x-a)+w*p x) x)
    (hdn : HasDerivAt n (v*(b/n x+a)+w*n x) x)
    (hdt : HasDerivAt τ (-v*a*(1/p x+1/n x)) x)
    (hr : let z := Response.z (p x) (n x)
      a*((1-z^2)/2)+2*z*b/(p x+n x)<a*k) :
    DifferentiableAt ℝ (fun t => Response.z (p t) (n t)) x ∧
      k*deriv τ x < deriv (fun t => Response.z (p t) (n t)) x := by
  let z := Response.z (p x) (n x)
  have hu : 0 < v*(1/p x+1/n x) := by positivity
  have he : HasDerivAt (fun t => Response.z (p t) (n t))
      (-(v*(1/p x+1/n x))*(a*((1-z^2)/2)+2*z*b/(p x+n x))) x := by
    convert! (hdp.sub hdn).div (hdp.add hdn) (add_pos hp hn).ne' using 1
    simp only [Pi.add_apply,Pi.sub_apply,z,Response.z]
    field_simp; ring
  refine ⟨he.differentiableAt,?_⟩
  rw [he.deriv,hdt.deriv]
  change a*((1-z^2)/2)+2*z*b/(p x+n x)<a*k at hr
  linarith only [mul_lt_mul_of_pos_left hr hu]

theorem Motion.energy_rate {v : Path} {x : ℝ} (hv : Motion v x) (hu : 0 < v.u x) :
    deriv v.z x = A (v.t x) (v.z x)/v.u x*deriv v.t x := by
  rw [hv.time.deriv,hv.value.deriv]
  field_simp

/-- When the ratio and the partial duration have proportional
turn derivatives, the variation of the turn cancels. -/
theorem along_clock {Z D : Plane → ℝ} {a : ℝ → ℝ} {s k : ℝ}
    (hZ : DifferentiableAt ℝ Z (s,a s)) (hD : DifferentiableAt ℝ D (s,a s))
    (ha : DifferentiableAt ℝ a s) (ht : deriv (fun x => D (x,a x)) s=0)
    (hz : deriv (fun x => Z (s,x)) (a s)=k*deriv (fun x => D (s,x)) (a s)) :
    deriv (fun x => Z (x,a x)) s=deriv (fun x => Z (x,a s)) s-k*deriv (fun x => D (x,a s)) s := by
  have step (f : Plane → ℝ) (hf : DifferentiableAt ℝ f (s,a s)) :
      deriv (fun x => f (x,a x)) s=deriv (fun x => f (x,a s)) s+
        deriv a s*deriv (fun x => f (s,x)) (a s) := by
    have hu := hf.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id' s).prodMk ha.hasDerivAt)
    have h₁ := hf.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id' s).prodMk (hasDerivAt_const s (a s)))
    have h₂ := hf.hasFDerivAt.comp_hasDerivAt (a s) ((hasDerivAt_const (a s) s).prodMk (hasDerivAt_id' _))
    simp only [Function.comp_def] at hu h₁ h₂
    rw [hu.deriv,h₁.deriv,h₂.deriv,
      show ((1:ℝ),deriv a s)=(1,0)+deriv a s • (0,1) by ext <;> simp,map_add,map_smul,smul_eq_mul]
  rw [step Z hZ,hz]
  rw [step D hD] at ht
  linear_combination k*ht

end
end FourCycles.Slide
