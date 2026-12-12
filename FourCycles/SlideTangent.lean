module

public import FourCycles.SlideMove
public import FourCycles.ShotAnalytic

@[expose] public section

/-!
# Strict variation of a clock along an exterior slide

At fixed turn the two rates are calculated in physical
coordinates. A change of the turn adds proportional terms
to those rates. They cancel in the derivative at fixed clock.
-/

namespace FourCycles.Slide
open Set Filter Response Cubic.Ordinary
open scoped Topology ContDiff
noncomputable section
variable {c : Perko.Chart} {s : Side c} {a γ : ℝ}

theorem Active.rate (h : Active s a) (f : h.datum.v.Folding)
    (he : Exterior (h.sample f rfl).wave.toWave γ) (ha : 0 ≤ s.a 0) (hb : s.b 0<0) :
    let v := (graph s).path
    s.a 0*((1-(v.z a)^2)/2)+2*v.z a*s.b 0/(speed ((graph s).E a)+speed ((graph s).N a)) <
      s.a 0*(A (v.t a) (v.z a)/v.u a) := by
  have hh : Exterior (h.datum.wave f rfl) γ := by
    have hv : Exterior (h.datum.wave f h.index.τ_eq.symm) γ := he
    exact ⟨hv.cap,hv.below,hv.rising,hv.concave⟩
  have hi := section_rate h.datum f h.positive ha hb hh
  dsimp only at hi ⊢
  obtain ⟨ht,hz,hu,_⟩ := (h.index.responses h.regular).self_of_nhds
  rw [ht,hz,hu,← h.index.M_eq]
  exact hi

theorem Active.moving_rate (h : Active s a) (f : h.datum.v.Folding)
    (he : Exterior (h.sample f rfl).wave.toWave γ) (ha : 0 ≤ s.a 0) (hb : s.b 0<0) :
    let v := (graph s).path
    let D := fun u => (graph (move s u)).duration (a-u)
    let Z := fun u => (graph (move s u)).path.z (a-u)
    DifferentiableAt ℝ D 0 ∧ DifferentiableAt ℝ Z 0 ∧
      A (v.t a) (v.z a)/v.u a * deriv D 0 < deriv Z 0 := by
  let P := fun u => speed ((graph (move s u)).E (a-u))
  let N := fun u => speed ((graph (move s u)).N (a-u))
  have hp : P 0=speed ((graph s).E a) := by simp [P]
  have hn : N 0=speed ((graph s).N a) := by simp [N]
  let q := h.shots.some
  have hp' : 0 < P 0 := by rw [hp,(q.speeds h.toReturning h.unit).1]; exact (q.signs h.toReturning h.unit).1
  have hn' : 0 < N 0 := by rw [hn,(q.speeds h.toReturning h.unit).2]; exact neg_pos.mpr (q.signs h.toReturning h.unit).2
  obtain ⟨hP,hN,hT⟩ := q.moving h.toReturning h.unit
  refine ⟨hT.differentiableAt,?_⟩
  apply slide_variation (v := 1) (w := 0) (a := s.a 0) (b := s.b 0) hp' hn' zero_lt_one
  · simpa only [hp,one_mul,zero_mul,add_zero] using hP
  · simpa only [hn,one_mul,zero_mul,add_zero] using hN
  · simpa only [hp,hn,neg_one_mul] using hT
  rw [hp,hn]
  exact h.rate f he ha hb

theorem proportional {Z D : Plane → ℝ} {a : ℝ → ℝ} {s k : ℝ}
    (hZ : DifferentiableAt ℝ Z (s,a s)) (hD : DifferentiableAt ℝ D (s,a s))
    (ha : DifferentiableAt ℝ a s)
    (hz : deriv (fun x => Z (s,x)) (a s)=k*deriv (fun x => D (s,x)) (a s)) :
    deriv (fun x => Z (x,a x)) s-k*deriv (fun x => D (x,a x)) s=
      deriv (fun x => Z (x,a s)) s-k*deriv (fun x => D (x,a s)) s := by
  let f := fun q => Z q-k*D q
  have hf : DifferentiableAt ℝ f (s,a s) := hZ.sub (hD.const_mul k)
  have hu {x : ℝ} {u : ℝ → Plane} (hd : DifferentiableAt ℝ u x) (he : u x=(s,a s)) :
      deriv (fun t => f (u t)) x=deriv (fun t => Z (u t)) x-k*deriv (fun t => D (u t)) x := by
    have hv := ((he.symm ▸ hZ).comp x hd).hasDerivAt
    have hw := ((he.symm ▸ hD).comp x hd).hasDerivAt
    exact (hv.sub (hw.const_mul k)).deriv
  rw [←hu (u := fun x => (x,a x)) (differentiableAt_id.prodMk ha) rfl,
      ←hu (u := fun x => (x,a s)) (by fun_prop) rfl]
  have he : deriv (fun x => f (s,x)) (a s) = 0 := by
    rw [hu (u := fun x => (s,x)) (by fun_prop) rfl,hz,sub_self]
  have hv := along_clock (D := fun _ => 0) (k := 0) hf (by fun_prop) ha (by simp) (by simp [he])
  simpa only [zero_mul,sub_zero] using hv

variable {v : ℝ → Path} {l₀ l h s₀ x t : ℝ}

theorem Panel.opening (p : Panel v (Icc l₀ l) h) (hs : s₀ ∈ Ico l₀ l) (ht : 0 < t)
    (hx : x=select (v s₀) h t)
    (hD : AnalyticAt ℝ (fun q : Plane => (v q.1).t q.2) (s₀,x))
    (hZ : AnalyticAt ℝ (fun q : Plane => (v q.1).z q.2) (s₀,x))
    {b : ℝ → ℝ} (hb : DifferentiableAt ℝ b s₀) (hb' : b s₀=x)
    (hr : A ((v s₀).t x) ((v s₀).z x)/(v s₀).u x*deriv (fun s => (v s).t (b s)) s₀ <
      deriv (fun s => (v s).z (b s)) s₀) :
    ∀ᶠ u in 𝓝[>] s₀, (target (v s₀) h).z t < (target (v u) h).z t := by
  let f := p.ok s₀ ⟨hs.1,hs.2.le⟩
  have hi : x ∈ Ioo 0 h := hx.symm ▸ f.in_range ht
  let k := A ((v s₀).t x) ((v s₀).z x)/(v s₀).u x
  have hv := (f.motion x hi).energy_rate (f.clock x hi)
  let D := fun q : Plane => (v q.1).t q.2
  let Z := fun q : Plane => (v q.1).z q.2
  let g := fun q => D q-t
  have hg : ContDiffAt ℝ ω g (s₀,x) := hD.contDiffAt.sub contDiffAt_const
  have he : g (s₀,x)=0 := by unfold g D; rw [hx,f.right ht,sub_self]
  have hp := mul_pos (f.motion _ hi).pos (f.clock _ hi)
  obtain ⟨a,ha,ha',heq,_⟩ := Quarter.Parabolic.implicit_cut (by simp) hg he
    ((f.motion _ hi).time.sub_const t) hp.ne'
  have hD' : DifferentiableAt ℝ D (s₀,x) := hD.differentiableAt
  have hZ' : DifferentiableAt ℝ Z (s₀,x) := hZ.differentiableAt
  have htime : (fun s => D (s,a s)) =ᶠ[𝓝 s₀] fun _ => t := heq.mono fun _ h => sub_eq_zero.mp h
  have hid {u : ℝ → ℝ} (hu : DifferentiableAt ℝ u s₀) (hu' : u s₀=x) :
      deriv (fun s => Z (s,u s)) s₀-k*deriv (fun s => D (s,u s)) s₀=
        deriv (fun s => Z (s,x)) s₀-k*deriv (fun s => D (s,x)) s₀ := by
    have hh := proportional (k := k) (hu'.symm ▸ hZ') (hu'.symm ▸ hD') hu (by rw [hu']; exact hv)
    rwa [hu'] at hh
  let w := fun s => Z (s,a s)
  have hw : 0 < deriv w s₀ := by
    have hh := (hid (ha'.differentiableAt (by simp)) ha).trans (hid hb hb').symm
    rw [htime.deriv_eq,deriv_const,mul_zero,sub_zero] at hh
    exact hh.symm ▸ sub_pos.mpr hr
  have hw' : ∀ᶠ u in 𝓝[>] s₀, w s₀ < w u := by
    have hi := eventually_nhdsWithin_sign_eq_of_deriv_pos
      (f := fun u => w u-w s₀) (by rwa [deriv_sub_const]) (sub_self _)
    filter_upwards [hi.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with u hu hu'
    rw [sign_pos (sub_pos.mpr (show s₀<u from hu'))] at hu
    exact sub_pos.mp (sign_eq_one_iff.mp hu)
  have ham := ha'.continuousAt.eventually_mem (ha.symm ▸ isOpen_Ioo.mem_nhds hi)
  filter_upwards [hw',htime.filter_mono nhdsWithin_le_nhds,ham.filter_mono nhdsWithin_le_nhds,
      Ioo_mem_nhdsGT hs.2] with u hu ht' hm hlt
  change (v u).t (a u)=t at ht'
  have hh := (p.ok u ⟨hs.1.trans hlt.1.le,hlt.2.le⟩).left hm
  rw [ht'] at hh
  change (v s₀).z (select (v s₀) h t)<(v u).z (select (v u) h t)
  rw [←hx,←ha,hh]
  exact hu

end
end FourCycles.Slide
