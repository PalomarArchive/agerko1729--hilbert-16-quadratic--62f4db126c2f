module

public import FourCycles.SlidePoint

@[expose] public section

/-! # Physical derivatives of a shot with respect to its section -/

namespace FourCycles.Slide
open Set Filter Response
open scoped Topology
noncomputable section

variable {c : Perko.Chart} {s : Side c} {a k : ℝ}

def move (s : Side c) (u : ℝ) : Side c := {s with m := s.y u}

@[simp] theorem move_zero (s : Side c) : move s 0=s := by simp [move,Side.y]

theorem move_row (s : Side c) (a u : ℝ) : (move s u).y (a-u)=s.y a := by
  unfold move Side.y; dsimp only; ring

theorem move_pair (s : Side c) (u : ℝ) : (move s u).e=s.e ∧ (move s u).k=s.k := ⟨rfl,rfl⟩

theorem move_turn (s : Side c) (a u : ℝ) : turning (move s u) (a-u)=turning s a := by
  unfold turning; rw [move_row]

theorem move_foot (s : Side c) (a k u : ℝ) :
    foot (move s u) k (a-u)=terminal (oriented c.field k) (turning s a) (s.y u) := by
  unfold foot outlet; rw [move_turn]; rfl

theorem row_deriv (s : Side c) (u : ℝ) : HasDerivAt s.y s.e u := by
  simpa only [mul_one] using! ((hasDerivAt_id u).const_mul s.e).const_add s.m

theorem returning_move (h : Returning s a) : ∀ᶠ u in 𝓝 (0:ℝ), Returning (move s u) (a-u) := by
  have hm : 0 < s.y 0 := by simpa [Side.y] using h.positive
  filter_upwards [eventually_lt_nhds h.pos,(row_deriv s 0).continuousAt.eventually_const_lt hm]
    with u hu hm'
  refine ⟨sub_pos.mpr hu,hm',?_,?_⟩
  · rw [move_row]; exact h.high
  rw [move_row]; exact h.restoring

theorem kinetic_field (s : Side c) {z : Plane} (hz : 0 < z.2) :
    fderiv ℝ s.v z (c.field.eval z)=c.damping z.2*s.v z+s.weight z.2*c.R z.2 := by
  let u := fun t : ℝ => t • c.field.eval z+z
  have he : u 0=z := by simp [u]
  have hd : HasDerivAt u (c.field.eval (u 0)) 0 := by
    rw [he]
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (c.field.eval z)).add_const z
  have hy : 0 < (u 0).2 := he.symm ▸ hz
  have hu := ((s.smooth_v hy).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hd
  simpa only [he] using hu.unique (s.ode hd hy).2

theorem orient_trace {F : Field} (hk : k^2=1) (z : Plane) :
    (oriented F k).trace z=k*F.trace z := by
  rcases pm hk with rfl|rfl
  · rw [forward_field,one_mul]
  rw [reverse_field]
  dsimp only [Field.trace,Field.reverse,Poly.negative,Poly.dx,Poly.dy]; ring

def integral (s : Side c) (k a : ℝ) := divergence (oriented c.field k) (turning s a) s.m

theorem moving_end (q : sideShot s k a) (h : Returning s a) (hk : k^2=1) :
    let z := q.z q.d
    let rate := s.e/(c.field.eval z).2
    (∀ᶠ u in 𝓝 (0:ℝ), Nonempty (sideShot (move s u) k (a-u))) ∧
    HasDerivAt (fun u => (foot (move s u) k (a-u)).2) (rate • c.field.eval z) 0 ∧
    HasDerivAt (fun u => integral (move s u) k (a-u)) (rate*c.field.trace z) 0 := by
  let z := q.z q.d
  have hk' : k ≠ 0 := by intro hn; simp [hn] at hk
  have hq := right_ne_zero_of_mul (q.forward _ ⟨q.pos,le_rfl⟩).ne'
  rw [orient_eval hk] at hq
  change k*(c.field.eval z).2 ≠ 0 at hq
  have he := right_ne_zero_of_mul hq
  have h₀ : s.y 0=s.m := by simp [Side.y]
  have h₁ := Shot.point q (h.turn_rest hk).self_of_nhds (h.turn_acc hk)
  have hv := row_deriv s 0
  have hu : Tendsto s.y (𝓝 0) (𝓝 s.m) := by simpa only [h₀] using hv.continuousAt.tendsto
  refine ⟨?_,?_,?_⟩
  · filter_upwards [hu.eventually h₁.1] with u hu
    unfold sideShot
    rw [move_row]
    exact hu
  · have hh := h₁.2.1
    change HasDerivAt (fun x => (terminal (oriented c.field k) (turning s a) x).2)
      (((oriented c.field k).eval z).2⁻¹ • (oriented c.field k).eval z) s.m at hh
    rw [orient_eval hk,←h₀] at hh
    have hd := hh.scomp 0 hv
    have hfun : (fun u => (foot (move s u) k (a-u)).2)=
        (fun x => (terminal (oriented c.field k) (turning s a) x).2) ∘ s.y := by
      funext u; rw [move_foot]; rfl
    rw [hfun]
    apply hd.congr_deriv
    change s.e • ((k*(c.field.eval z).2)⁻¹ • k • c.field.eval z)=
      (s.e/(c.field.eval z).2) • c.field.eval z
    rw [smul_smul,smul_smul]
    congr 1
    field_simp
  have hh := h₁.2.2
  change HasDerivAt (divergence (oriented c.field k) (turning s a))
    ((oriented c.field k).trace z/((oriented c.field k).eval z).2) s.m at hh
  rw [orient_eval hk,orient_trace hk,←h₀] at hh
  have hd := hh.comp 0 hv
  have hfun : (fun u => integral (move s u) k (a-u))=
      divergence (oriented c.field k) (turning s a) ∘ s.y := by
    funext u; rw [integral,move_turn]; rfl
  rw [hfun]
  apply hd.congr_deriv
  change k*c.field.trace z/(k*(c.field.eval z).2)*s.e=s.e/(c.field.eval z).2*c.field.trace z
  field_simp

theorem moving_speed (q : sideShot s k a) (h : Returning s a) (hk : k^2=1) :
    let P := velocity s k a
    (∀ᶠ u in 𝓝 (0:ℝ), Nonempty (sideShot (move s u) k (a-u))) ∧
    HasDerivAt (fun u => velocity (move s u) k (a-u)) (s.b 0/P-s.a 0) 0 ∧
    HasDerivAt (fun u => integral (move s u) k (a-u)) (-s.a 0/P+s.e*(1+2*c.q)/s.m) 0 := by
  obtain ⟨hq,hv,hi⟩ := moving_end q h hk
  let z := q.z q.d
  let w := fun u => (foot (move s u) k (a-u)).2
  have hw : w 0=z := by simp only [w,move_zero,sub_zero,sideShot.foot_eq q]; rfl
  have he : z.2=s.m := q.endrow
  have hpos : 0 < z.2 := he.symm ▸ h.positive
  have hne := h.positive.ne'
  have hwt := s.weight_ne s.m
  have ht := right_ne_zero_of_mul (q.forward _ ⟨q.pos,le_rfl⟩).ne'
  rw [orient_eval hk] at ht
  have hY : (c.field.eval z).2 ≠ 0 := right_ne_zero_of_mul ht
  have hV : s.v z=s.weight s.m*(c.field.eval z).2/s.m := by
    rw [Side.v,rhs,he]; field_simp
  have hv' : (fun u => velocity (move s u) k (a-u)) =ᶠ[𝓝 (0:ℝ)] s.v ∘ w := by
    filter_upwards [hq] with u hu
    let r := hu.some
    dsimp only [Function.comp_apply,w]
    rw [sideShot.velocity_eq r,sideShot.foot_eq r]
    rfl
  have hh := ((s.smooth_v (hw.symm ▸ hpos : 0 < (w 0).2)).differentiableAt (by simp)).hasFDerivAt
  change HasDerivAt w ((s.e/(c.field.eval z).2) • c.field.eval z) 0 at hv
  have hd := (hh.comp_hasDerivAt 0 hv).congr_of_eventuallyEq hv'
  rw [hw,map_smul,smul_eq_mul,kinetic_field s hpos,he] at hd
  have htr : c.field.trace z=c.damping s.m+(1+2*c.q)*(c.field.eval z).2/s.m := by
    rw [rhs]
    dsimp only [Field.trace,Perko.Chart.field,Poly.dx,Poly.dy,Perko.Chart.damping]
    rw [he]
    field_simp; ring
  dsimp only
  rw [sideShot.velocity_eq q]
  refine ⟨hq,?_,?_⟩
  · apply hd.congr_deriv
    change _=s.b 0/s.v z-s.a 0
    simp only [Side.b,Side.a,Side.y,mul_zero,add_zero,hV]
    field_simp; ring
  apply hi.congr_deriv
  change s.e/(c.field.eval z).2*c.field.trace z= -s.a 0/s.v z+_
  rw [htr,hV]
  simp only [Side.a,Side.y,mul_zero,add_zero]
  field_simp

theorem Passage.signs (p : Passage s a) (h : Returning s a) (hk : s.k=1) :
    0 < velocity s (-s.e) a ∧ velocity s s.e a < 0 := by
  have hp := sideShot.sign p.launch h.pos (Passage.rev_unit s) hk ⟨p.launch.pos,le_rfl⟩
    (p.launch.endrow.symm ▸ h.positive)
  have hn := sideShot.sign p.ret h.pos s.unit hk ⟨p.ret.pos,le_rfl⟩ (p.ret.endrow.symm ▸ h.positive)
  rw [sideShot.velocity_eq p.launch,sideShot.velocity_eq p.ret]
  simp only [neg_sq,neg_mul,←pow_two,s.unit,one_mul,neg_pos] at hp hn
  exact ⟨hp,hn⟩

theorem Passage.speeds (p : Passage s a) (h : Returning s a) (hk : s.k=1) :
    speed ((graph s).E a)=velocity s (-s.e) a ∧ speed ((graph s).N a)= -velocity s s.e a := by
  obtain ⟨hu,hv⟩ := p.signs h hk
  simp only [speed,graph,energy,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),Real.sqrt_sq_eq_abs,
    abs_of_pos hu,abs_of_neg hv,and_self]

theorem Passage.divergence (p : Passage s a) (h : Returning s a) :
    (graph s).duration a=integral s (-s.e) a-integral s s.e a := by
  rw [p.trace h,integral,integral,turning,p.launch.divergence,p.ret.divergence]

theorem Passage.moving (p : Passage s a) (h : Returning s a) (hk : s.k=1) :
    let P := speed ((graph s).E a)
    let N := speed ((graph s).N a)
    HasDerivAt (fun u => speed ((graph (move s u)).E (a-u))) (s.b 0/P-s.a 0) 0 ∧
    HasDerivAt (fun u => speed ((graph (move s u)).N (a-u))) (s.b 0/N+s.a 0) 0 ∧
    HasDerivAt (fun u => (graph (move s u)).duration (a-u)) (-s.a 0*(1/P+1/N)) 0 := by
  obtain ⟨hp,hp',ht⟩ := moving_speed p.launch h (rev_unit s)
  obtain ⟨hn,hn',ht'⟩ := moving_speed p.ret h s.unit
  have hnear : ∀ᶠ u in 𝓝 (0:ℝ),
      speed ((graph (move s u)).E (a-u))=velocity (move s u) (-s.e) (a-u) ∧
      speed ((graph (move s u)).N (a-u))= -velocity (move s u) s.e (a-u) ∧
      (graph (move s u)).duration (a-u)=integral (move s u) (-s.e) (a-u)-integral (move s u) s.e (a-u) := by
    filter_upwards [hp,hn,returning_move h] with u hu hv hh
    let w : Passage (move s u) (a-u) := ⟨hu.some,hv.some⟩
    obtain ⟨he,hn⟩ := w.speeds hh hk
    exact ⟨he,hn,w.divergence hh⟩
  dsimp only
  rw [(p.speeds h hk).1,(p.speeds h hk).2]
  refine ⟨hp'.congr_of_eventuallyEq (hnear.mono fun _ h => h.1),?_,?_⟩
  · apply (hn'.neg.congr_of_eventuallyEq (hnear.mono fun _ h => h.2.1)).congr_deriv
    rw [div_neg]; ring
  apply ((ht.sub ht').congr_of_eventuallyEq (hnear.mono fun _ h => h.2.2)).congr_deriv
  rw [div_neg]; ring

end
end FourCycles.Slide
