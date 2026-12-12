module

public import FourCycles.JacobiPower

@[expose] public section

/-!
# The exterior Jacobi test on a physical traversal

The force is folded at the projected damping zero. The section
certificate gives the chord of the transformed slope deficit.
The explicit logarithm of the height density gives the remaining
integral bound needed to control the returning speed.
-/

noncomputable section
namespace FourCycles.Jacobi
open Set Filter Response
open scoped Topology

namespace Angular

variable (a : Angular)

def logDensity (x : ℝ) :=
  (a.σ*a.H-1)*Real.log (a.N x/a.m)-(a.σ*a.H+3)*Real.log (1-x)

theorem gamma_bound : gamma a.P < 1/4 := by
  have := a.pPos
  exact sub_lt_self _ (by positivity)

theorem gamma_width (h : 6/25 < gamma a.P) : 5 < a.P := by
  have := a.pPos
  unfold gamma at h
  field_simp at h
  nlinarith only [h,this]

namespace Regular

variable {a} (g : a.Regular)

include g in
theorem log_model (h : 6/25 < gamma a.P) :
    ∃ r : LogDensity, r.L 1 ≤ 8/3 ∧ ∀ z, r.L z = a.logDensity (a.cap*z) := by
  have hp := a.gamma_width h
  have hm := a.mPos
  have hj := a.jPos
  rcases a.sign with hs|hs
  · have hh : (a.P-5)/2 = a.H-1 := by linarith only [hs,a.h]
    have hclip : a.j < (a.P-5)/5 := by linarith only [a.param,hs,g.clip]
    let r := LogDensity.lowerPair a.P a.j hp hj
    refine ⟨r,(LogDensity.lower_clip hp hj hclip).2,?_⟩
    have hr : r.t = a.cap := by
      rw [cap,ite_eq_left hs,a.mEq,hs]; rfl
    intro z
    have he : 1-r.s*z = a.N (a.cap*z)/a.m := by
      rw [N,cap,ite_eq_left hs]
      change 1-2*a.j/(a.P+2*a.j)*z = _
      field_simp
    rw [LogDensity.L,he,hr,logDensity,hs,show r.A = a.H-1 from hh]
    ring
  · have hh : 3 < a.H-1 := by linarith only [hp,hs,a.h]
    have hclip : a.m < (2*(a.H-1)-1)/5 := by linarith only [g.m,a.h,hs]
    let r := LogDensity.upperPair (a.H-1) a.m hh hm
    refine ⟨r,(LogDensity.upper_clip hh hm hclip).2,?_⟩
    have hi : a.σ ≠ 1 := by linarith only [hs]
    have hr : r.s = a.cap := by simp only [r,LogDensity.upperPair,sub_add_cancel,cap,ite_eq_right hi]
    intro z
    have he : 1-r.t*z = a.N (a.cap*z)/a.m := by
      rw [N,cap,ite_eq_right hi]
      simp only [r,LogDensity.upperPair,sub_add_cancel,show 1+a.m = a.j by linarith only [hs,a.mEq]]
      field_simp
    rw [LogDensity.L,he,hr,logDensity,hs,show r.A = a.H-1-2 from rfl]
    ring

end Regular
end Angular

namespace Frame
variable {p : DoubleParams} {a : Angular} (f : Frame a p) {x : ℝ}

include f in
theorem scale (hx : x < 1) (hn : 0 < a.N x) :
    a.density p x/(1-x) = p.S a.middle/(a.m^2*a.j)*x*Real.exp (a.logDensity x) := by
  have hj := a.jPos
  have hm := a.mPos
  have hs := a.scale_pos
  have hu := sub_pos.mpr hx
  have hv := div_pos hn hm
  have hz : 0 < a.middle := div_pos (mul_pos hs hj) hm
  have hy := a.ordinate_pos hx hn
  have he : a.ordinate x = a.middle*(1-x)/(a.N x/a.m) := by
    unfold Angular.ordinate Angular.middle Angular.Z
    field_simp
  have hr : Real.log (a.ordinate x) = Real.log a.middle + Real.log (1-x)-Real.log (a.N x/a.m) := by
    rw [he,Real.log_div (mul_ne_zero hz.ne' hu.ne') hv.ne',Real.log_mul hz.ne' hu.ne']
  have hh : Real.log (a.ordinate x)*p.k =
      Real.log a.middle*p.k+a.logDensity x+3*Real.log (1-x)+Real.log (a.N x/a.m) := by
    rw [hr,Angular.logDensity,DoubleParams.k,f.q,Angular.Q]
    ring
  have hS : p.S (a.ordinate x) = p.S a.middle*Real.exp (a.logDensity x)*(1-x)^3*(a.N x/a.m) := by
    unfold DoubleParams.S
    rw [Real.rpow_def_of_pos hy,Real.rpow_def_of_pos hz,hh,Real.exp_add,Real.exp_add,Real.exp_add,
      show 3*Real.log (1-x) = (3:ℕ)*Real.log (1-x) by norm_num,Real.exp_nat_mul,Real.exp_log hu,Real.exp_log hv]
  rw [Angular.density,hS]
  field_simp

end Frame

namespace Band

open Motion
variable {p : DoubleParams} {a : Angular} {s : Side p.chart}
  (q : Band a s 1 a.cap) (g : a.Regular) {M τ : ℝ → ℝ} {E T d H : ℝ}
  (v : s.Data M τ E H) (ht : v.v.h < a.row 1 a.cap)
  (u : Leg v.v T d) (hf : u.fold = q.fold v ht)

include hf in
theorem reach {x : ℝ} (hx : x ∈ Ioc 0 u.fold.H) : x ∈ Ioo 0 (q.ω a.cap) := by
  rw [hf] at hx
  exact q.lifted v ht hx

include g hf in
theorem density (hγ : 6/25 < gamma a.P) : Nonempty (ProjectedDensity u.fold.W u.fold.H) := by
  let r := q.law v ht u hf
  have hc := q.width
  have hm := a.mPos
  have hj := a.jPos
  have hp : 0 < a.middle := div_pos (mul_pos a.scale_pos hj) hm
  have hd := p.S_pos hp
  have htop := q.reach v ht u hf (right_mem_Ioc.mpr u.fold.pos)
  let b := q.rev.x u.fold.H
  have hb : b ∈ Ioo 0 a.cap := q.rev.interior htop
  have he : q.ω b = u.fold.H := q.rev.right _ (Ioo_subset_Icc_self htop)
  let z := b/a.cap
  have hz : z ∈ Ioc (0:ℝ) 1 := ⟨div_pos hb.1 hc,(div_le_one hc).mpr hb.2.le⟩
  have hez : a.cap*z = b := mul_div_cancel₀ _ hc.ne'
  let A := p.S a.middle/(a.m^2*a.j)*a.cap^2/2
  let Y := fun x => q.ω (a.cap*x)
  have hY : ContinuousOn Y (Icc 0 z) := by
    apply q.cont.comp (continuousOn_const.mul continuousOn_id)
    intro x hx
    exact ⟨mul_nonneg hc.le hx.1, mul_le_of_le_one_right hc.le (hx.2.trans hz.2)⟩
  have hi (x : ℝ) (hx : x ∈ Ioo 0 z) : a.cap*x ∈ Ioo 0 b :=
    ⟨mul_pos hc hx.1, (mul_lt_mul_of_pos_left hx.2 hc).trans_eq hez⟩
  obtain ⟨k,hk,hl⟩ := g.log_model hγ
  refine ⟨ProjectedDensity.ofLog (T := A) k ⟨g.domain,hk⟩ (by unfold A; positivity) hz hY
    (by simp [Y,q.origin]) (by unfold Y; rw [hez,he]) ?_ ?_⟩
  · intro x hx
    have hi' := hi x hx
    have hh : a.cap*x ∈ Icc 0 a.cap := ⟨hi'.1.le,(hi'.2.trans hb.2).le⟩
    have hd' := q.hd hh
    have hs := q.frame.scale (q.small _ hh) (q.high _ hh)
    simp only [one_mul] at hd' hs
    apply (hd'.comp x ((hasDerivAt_id' x).const_mul a.cap)).congr_deriv
    rw [hs,hl]
    unfold A
    ring
  · intro x hx
    have hi' := hi x hx
    have hm' : a.cap*x ∈ Ioo 0 a.cap := ⟨hi'.1,hi'.2.trans hb.2⟩
    have hh := Ioo_subset_Icc_self hm'
    have hlim : Y x ∈ Ioo 0 u.fold.H := by
      have h₁ := q.mono (left_mem_Icc.mpr hc.le) hh hi'.1
      have h₂ := q.mono hh (Ioo_subset_Icc_self hb) hi'.2
      exact ⟨q.origin.symm.trans_lt h₁,h₂.trans_eq he⟩
    rw [(r.folded_deriv hlim).deriv]
    change a.slope (1*q.rev.x (q.ω (a.cap*x))) ≤ _
    rw [one_mul,q.rev.left _ hh]
    exact (g.margin hm').2.1.le

variable (hp : ∀ y ∈ Ioc 0 u.fold.H, 0 < u.fold.W y)

def deficit : Leg.Deficit (q.law v ht u hf) where
  Φ := q.Φ
  μ := gamma a.P
  below := a.gamma_bound
  positive := fun x hx => ((q.law v ht u hf).matchForce _ hx) ▸ hp x hx
  upper := fun _ hx => sub_pos.mp (q.deficit_pos g (q.reach v ht u hf hx))
  formula := fun _ hx => q.power_eq g (q.reach v ht u hf hx)
  nonneg := q.Φ_zero.ge
  chord := q.chord g (q.reach v ht u hf (right_mem_Ioc.mpr u.fold.pos)).2

def incoming : Incoming :=
  (q.deficit g v ht u hf hp).incoming (by
    intro x hx
    have hh := q.reach v ht u hf (Ioo_subset_Ioc_self hx)
    change 0 ≤ deriv q.l x
    rw [(q.curvature g hh).deriv]
    exact (q.regular g hh).B.le) (q.density g v ht u hf)

variable {σ x : ℝ}

def outerData (hs : σ^2=1) (hx : point σ x ∈ Ioo (0:ℝ) 1) : RootData u.F σ x :=
  let r := q.path g
  let hh := q.reach v ht u hf (u.height_pos hx)
  u.visits.rootData (M := r.blend.M) (d := r.blend.d) hs hx (Profiles.root_pos _)
    (Eventually.mono (isOpen_Ioo.mem_nhds hh) (fun _ hy => (q.regular g hy).slope))
    (q.regular g hh).next.differentiableAt

variable (hs : σ^2=1) (hx : point σ x ∈ Ioo (0:ℝ) 1)

def exterior : (q.outerData g v ht u hf hs hx).ExteriorBounds := by
  let t := q.outerData g v ht u hf hs hx
  have hy : t.y ∈ Ioc 0 u.fold.H := u.height_pos hx
  have hd := q.reach v ht u hf hy
  let r := q.law v ht u hf
  have hl : t.l = a.slope (q.w t.y) := r.a t.time
  have hW : t.W = q.W t.y := r.matchForce _ hy
  exact g.exterior (A := q.A) t (q.outer_w hd) (q.regular g hd) (EventuallyEq.refl _ _) hl
    (by rw [hW,q.ratio hd]) (hp _ hy)

include hp in
theorem speed_bound :
    let b := q.outerData g v ht u hf hs hx
    (-5*b.W/3 < b.v) := by
  let b := q.outerData g v ht u hf hs hx
  exact (q.incoming g v ht u hf hp).root_speed b (u.height_pos hx) rfl (Leg.returning b.time)

include g hf in
theorem outer_b {t : ℝ} (ht' : t ∈ Ioo 0 u.F.C.t) :
    u.F.b t = (q.path g).blend.B (u.fold.Y t) := by
  rw [(q.law v ht u hf).b ht']
  exact (q.curvature g (q.reach v ht u hf (u.fold.Y_mem ht'))).deriv

include g hf in
theorem outer_Z {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : 0 < u.F.Z x := by
  obtain ⟨s,hs,rfl⟩ := u.F.C.r_image_open.symm ▸ hx
  have hr := u.F.C.y_pos (Ioo_subset_Icc_self hs)
  have hj := u.F.rate.pos (Ioo_subset_Icc_self hx)
  have hh := (q.regular g (q.reach v ht u hf (u.fold.Y_mem hs))).B
  rw [u.F.rate.eqCurvature _ hs,q.outer_b g v ht u hf hs]
  positivity

theorem true_root :
    let b := q.outerData g v ht u hf hs hx
    b.M b.y^5*u.F.b b.s = 1 := by
  let b := q.outerData g v ht u hf hs hx
  change b.M b.y^5*u.F.b b.s = 1
  rw [q.outer_b g v ht u hf b.time]
  exact Profiles.root_pow (q.regular g (q.reach v ht u hf (u.height_pos hx))).B

include hp in
/-- The two signs asserted in Lemma 14.2, on either leg and at
the turn. -/
theorem outer_test :
    let b := q.outerData g v ht u hf hs hx
    0 < b.d b.y ∧ b.test < 0 := by
  let h := q.exterior g v ht u hf hp hs hx
  exact ⟨h.slope,h.negative (q.speed_bound g v ht u hf hp hs hx)⟩

end Band

namespace Angular.Regular

variable {a : Angular} (g : a.Regular) {w : ℝ}
include g

theorem c_pos : 0 < a.c :=
  pos_of_mul_pos_right ((div_pos_iff_of_pos_right a.hPos).mp (g.pole.trans g.size)) g.width.2.1.le

theorem exterior_cubic (hw : w ∈ Ioo 0 a.cap) :
    a.B*(a.Z w)^2*(a.D-a.j-a.Z w) < gamma a.P - a.slope w := by
  let r := g.residues hw
  have hi := a.mPos
  have hj := a.jPos
  have hp := g.pole
  have hb := g.c_pos
  have hs := hw.1
  have hn : 0 < a.N w := r.nPos
  have hz : 0 < a.Z w := r.zPos
  have hm : 0 ≤ a.j*a.m-(a.H+a.m)*a.j*w :=
    by linarith only [mul_le_mul_of_nonneg_left (cut hw) hj.le]
  rw [slope,sub_sub_cancel,loss]
  exact (lt_add_of_pos_right _ (by positivity)).trans_le (le_add_of_nonneg_right (by positivity))

theorem interior_cubic (hw : w < 0) :
    gamma a.P - a.slope w < a.B*(a.Z w)^2*(a.D-a.j-a.Z w) := by
  have hi := a.mPos
  have hh := a.hPos
  have hj := a.jPos
  have hp := g.pole
  have hb := g.c_pos
  have hn : 0 < a.N w := by unfold N; exact sub_pos.mpr ((mul_neg_of_pos_of_neg hj hw).trans hi)
  have hz : 0 < a.Z w := by unfold Z; exact mul_pos hj (by linarith)
  have hu := mul_neg_of_pos_of_neg hj hw
  have hv : (a.j*w)^3 < 0 := by rw [pow_succ]; exact mul_neg_of_pos_of_neg (sq_pos_of_neg hu) hu
  have hm : 0 < a.j*a.m-(a.H+a.m)*a.j*w := sub_pos.mpr
    ((mul_neg_of_pos_of_neg (mul_pos (add_pos hh hi) hj) hw).trans (mul_pos hj hi))
  rw [slope,sub_sub_cancel,loss]
  exact (add_lt_of_neg_right _ (div_neg_of_pos_of_neg (by positivity) hv)).trans
    (add_lt_of_neg_right _ (div_neg_of_pos_of_neg (by positivity) hu))

end Angular.Regular

end FourCycles.Jacobi
