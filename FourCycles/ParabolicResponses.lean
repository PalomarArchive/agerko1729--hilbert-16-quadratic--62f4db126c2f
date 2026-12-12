module

public import FourCycles.ParabolicTurn

@[expose] public section

/-!
# The running measurements of a parabolic flight

Weighting each branch derivative by the kinetic loss removes
the velocity poles at zero elapsed time.
-/

namespace FourCycles.Quarter

open Set Filter
open scoped Topology ContDiff

noncomputable section

namespace Parabolic

def out := lift ∘ fstCut
def back := lift ∘ sndCut
def height := x ∘ out
def p := v ∘ out
def n := -(v ∘ back)
def V (u : Data) := p u+n u
def z (u : Data) := (p u-n u)/V u
def σ (u : Data) := force u.2 (height u)*V u/(4*(p u*n u))
def input (u : Data) := slope u.2 (height u)
def compA (u : Data) := -σ u-Response.Order.j (z u)
def W (u : Data) := Real.exp ((center u+other u)/2)
def Q (u : Data) := (p u^2 - n u^2)*W u
def T (u : Data) := Q u * (L (out u)-L (back u))
def G (u : Data) := Q u^2 * (D (out u)-D (back u))

variable {u : Data} {k : Plane} {t : ℝ}

@[simp] theorem out_zero (k : Plane) : out (0,k) = (0,0,k) := by simp [out,lift]
@[simp] theorem back_zero (k : Plane) : back (0,k) = (0,0,k) := by simp [back,lift]
@[simp] theorem out_flip (u : Data) : out (mirror u) = back u := by simp [out,back]
@[simp] theorem back_flip (u : Data) : back (mirror u) = out u := by simp [out,back]
@[simp] theorem h0 (k : Plane) : height (0,k) = 0 := by simp [height]
@[simp] theorem p0 (k : Plane) : p (0,k) = 0 := by simp [p]
@[simp] theorem n0 (k : Plane) : n (0,k) = 0 := by simp [n]
@[simp] theorem z0 (k : Plane) : z (0,k) = 0 := by simp [z]

theorem pair_flip (u : Data) : p (mirror u) = -n u ∧ n (mirror u) = -p u := by simp [p,n]

theorem symmetry (u : Data) : V (mirror u) = -V u ∧ z (mirror u) = -z u ∧
    T (mirror u) = T u ∧ G (mirror u) = -G u := by
  have he := pair_flip u
  have hv : V (mirror u) = -V u := by simp [V,he]
  have hw : W (mirror u) = W u := by simp [W,add_comm]
  have hq : Q (mirror u) = -Q u := by rw [Q,he.1,he.2,hw,Q]; ring
  refine ⟨hv,?_,?_,?_⟩
  · unfold z
    rw [he.1,he.2,hv,div_neg,neg_sub_neg]
  · rw [T,T,hq,out_flip,back_flip]; ring
  · rw [G,G,hq,out_flip,back_flip]; ring

theorem h_flip (k : Plane) : ∀ᶠ u in 𝓝 ((0:ℝ),k), height (mirror u) = height u := by
  filter_upwards [signed k] with u h
  rcases h with hl|hz|hr
  · rw [height,Function.comp_apply,out_flip]
    exact (cuts hl).hits.symm
  · obtain ⟨t,k⟩ := u
    change t = 0 at hz
    rw [hz,flip0]
  · have he : x (out (mirror u)) = x (back (mirror u)) := (cuts hr).hits
    rw [back_flip] at he
    exact he

structure Germ (f : Data → ℝ) : Prop where
  joint : ∀ k, ContDiffAt ℝ ∞ f (0,k)
  slice : ∀ k, ContDiffAt ℝ ω (fun t => f (t,k)) 0

namespace Germ

variable {f g : Data → ℝ}

theorem neg (h : Germ f) : Germ (-f) := ⟨fun k => (h.joint k).neg,fun k => (h.slice k).neg⟩
theorem add (h : Germ f) (q : Germ g) : Germ (f+g) :=
  ⟨fun k => (h.joint k).add (q.joint k),fun k => (h.slice k).add (q.slice k)⟩
theorem sub (h : Germ f) (q : Germ g) : Germ (f-g) :=
  ⟨fun k => (h.joint k).sub (q.joint k),fun k => (h.slice k).sub (q.slice k)⟩
theorem mul (h : Germ f) (q : Germ g) : Germ (f*g) :=
  ⟨fun k => (h.joint k).mul (q.joint k),fun k => (h.slice k).mul (q.slice k)⟩
theorem pow (h : Germ f) (m : ℕ) : Germ (f^m) :=
  ⟨fun k => (h.joint k).pow m,fun k => (h.slice k).pow m⟩
theorem div (h : Germ f) (q : Germ g) (hg : ∀ k, g (0,k) ≠ 0) : Germ (f/g) :=
  ⟨fun k => (h.joint k).div (q.joint k) (hg k),fun k => (h.slice k).div (q.slice k) (hg k)⟩
theorem reduce (h : Germ f) (h₀ : ∀ k, f (0,k) = 0) : Germ (divide f) :=
  ⟨div_smooth h.joint h₀,fun k => div_slice (h.slice k) (h₀ k)⟩
theorem transfer (h : Germ f) (he : ∀ k, g =ᶠ[𝓝 (0,k)] f) : Germ g :=
  ⟨fun k => (h.joint k).congr_of_eventuallyEq (he k),fun k => (h.slice k).congr_of_eventuallyEq
    ((continuousAt_id.prodMk continuousAt_const).eventually (he k))⟩

theorem time : Germ Prod.fst := ⟨fun _ => contDiffAt_fst,fun _ => contDiffAt_id⟩
theorem left : Germ center := ⟨center_smooth,center_slice⟩
theorem right : Germ other := left.add time

theorem evaluate (h : Germ f) (h0 : ∀ k, f (0,k)=0) {b : Phase → ℝ}
    (hb : ∀ k, ContDiffAt ℝ ω b (0,0,k)) : Germ (fun u => b (f u,0,u.2)) := by
  have ha (k) : ContDiffAt ℝ ω b (f (0,k),0,k) := by rw [h0]; exact hb k
  constructor
  · intro k
    have hs : ContDiffAt ℝ ∞ (fun u : Data => (f u, (0:ℝ),u.2)) (0,k) :=
      (h.joint k).prodMk (contDiffAt_const.prodMk contDiffAt_snd)
    have hh := ((ha k).of_le le_top).comp_of_eq (0,k) hs (mapsTo_univ _ _) rfl
    exact hh
  · intro k
    have hs : ContDiffAt ℝ ω (fun t => (f (t,k), (0:ℝ),k)) 0 := (h.slice k).prodMk contDiffAt_const
    have hh := (ha k).comp 0 hs
    exact hh

theorem pos : Germ height := left.evaluate center0 fun k => (base k).xs
theorem launch : Germ p := left.evaluate center0 fun k => (base k).vs
theorem ret : Germ n := (right.evaluate other0 fun k => (base k).vs).neg
theorem weight : Germ W :=
  ⟨fun k => ((((left.add right).joint k).div_const 2).exp),
    fun k => ((((left.add right).slice k).div_const 2).exp)⟩

end Germ

def dP := divide p
def dN := divide n
def dQ (u : Data) := (dP u^2 - dN u^2) * W u

@[simp] theorem dP0 (k : Plane) : dP (0,k) = 1/2 := by
  have hd := (vel_d (base k)).comp_of_eq 0 (center_d k) (center0 k).symm
  change HasDerivAt (fun t => p (t,k)) _ 0 at hd
  rw [dP,div0,hd.deriv,acc0]
  ring

@[simp] theorem dN0 (k : Plane) : dN (0,k) = 1/2 := by
  have h := (center_d k).add (hasDerivAt_id' 0)
  have hd := ((vel_d (base k)).comp_of_eq 0 h (by simp)).neg
  change HasDerivAt (fun t => n (t,k)) _ 0 at hd
  rw [dN,div0,hd.deriv,acc0]
  ring

theorem dp_eq (u : Data) : u.1*dP u = p u := div_eq (p0 _)
theorem dn_eq (u : Data) : u.1*dN u = n u := div_eq (n0 _)
theorem dq_eq (u : Data) : u.1^2*dQ u = Q u := by rw [Q,←dp_eq,←dn_eq,dQ]; ring

namespace Germ

theorem up : Germ dP := launch.reduce p0
theorem down : Germ dN := ret.reduce n0
theorem flux : Germ dQ := ((up.pow 2).sub (down.pow 2)).mul weight

theorem near (k : Plane) : ∀ᶠ u in 𝓝 ((0:ℝ),k), 0 < dP u ∧ 0 < dN u :=
  (continuousAt_const.eventually_lt (up.joint k).continuousAt (by simp)).and
    (continuousAt_const.eventually_lt (down.joint k).continuousAt (by simp))

theorem asymmetry : Germ z := by
  apply ((up.sub down).div (up.add down) (by intro k; norm_num)).transfer
  intro k
  filter_upwards [near k] with ⟨t,k⟩ hh
  by_cases ht : t = 0
  · simp [ht]
  change (p (t,k) - n (t,k)) / (p (t,k)+n (t,k)) = _
  rw [←dp_eq,←dn_eq,←mul_add,←mul_sub,mul_div_mul_left _ _ ht]
  rfl

theorem first : Germ T := by
  have hY (k : Plane) : ContDiffAt ℝ ω Y (0,0,k) := (base k).Ys
  have hl := (left.evaluate center0 hY).div up (by intro k; norm_num)
  have hr := (right.evaluate other0 hY).div down (by intro k; norm_num)
  apply ((time.mul flux).mul (hl.add hr)).transfer
  intro k
  filter_upwards [near k] with u hu
  change T u = u.1*dQ u*(Y (out u)/dP u + Y (back u)/dN u)
  have hp : v (out u) = u.1*dP u := (dp_eq u).symm
  have hn : v (back u) = -(u.1*dN u) := by rw [dn_eq]; simp [n]
  rw [T,←dq_eq,L,L,hp,hn]
  by_cases ht : u.1 = 0
  · simp [ht]
  have hl := hu.1.ne'
  have hr := hu.2.ne'
  field_simp
  ring

theorem second : Germ G := by
  have hY (k : Plane) : ContDiffAt ℝ ω numerator (0,0,k) := (base k).num_smooth
  have hl := (left.evaluate center0 hY).div (up.pow 3) (by intro k; norm_num)
  have hr := (right.evaluate other0 hY).div (down.pow 3) (by intro k; norm_num)
  apply ((time.mul (flux.pow 2)).mul (hl.add hr)).transfer
  intro k
  filter_upwards [near k] with u hu
  change G u = u.1*dQ u^2*(numerator (out u)/dP u^3 + numerator (back u)/dN u^3)
  have hp : v (out u) = u.1*dP u := (dp_eq u).symm
  have hn : v (back u) = -(u.1*dN u) := by rw [dn_eq]; simp [n]
  rw [G,←dq_eq,D,D,hp,hn]
  by_cases ht : u.1 = 0
  · simp [ht]
  have hl := hu.1.ne'
  have hr := hu.2.ne'
  field_simp
  ring

end Germ

def potential (k : Plane) (x : ℝ) := x+k.1*x^2/2+k.2*x^3/6
def energy (u : Data) := potential u.2 (pos u) + vel u^2/2

theorem potential_rate (k : Plane) (x : ℝ) : HasDerivAt (potential k) (force k x) x := by
  have h := hasDerivAt_id' x
  convert! (h.add (((h.pow 2).const_mul k.1).div_const 2)).add
    (((h.pow 3).const_mul k.2).div_const 6) using 1
  unfold force
  ring

theorem energy_rate (h : ExistsAt (lift u)) :
    HasDerivAt (fun t => energy (t,u.2)) (-vel u^2) u.1 := by
  have hp := (potential_rate u.2 (pos u)).comp_of_eq u.1 (pos_d h) rfl
  convert! hp.add (((vel_d h).pow 2).div_const 2) using 1
  change _ = force u.2 (pos u)*vel u + (2*vel u^(2-1)*(-vel u-force u.2 (pos u)))/2
  ring

@[simp] theorem energy_zero (k : Plane) : energy (0,k) = 0 := by simp [energy,potential]

theorem Branch.budget (h : Branch (t,k)) : StrictAntiOn (fun t => energy (t,k)) (uIcc 0 t) := by
  have hp (s : ℝ) (hs : s ∈ uIcc 0 t) := energy_rate (h _ hs).1
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun s hs => (hp s hs).continuousAt.continuousWithinAt)
  intro s hs
  have hi := interior_subset hs
  rw [(hp s hi).deriv]
  apply neg_neg_of_pos
  apply sq_pos_of_ne_zero
  have he : s ≠ 0 := by
    rw [interior_Icc] at hs
    rcases le_total 0 t with hv|hv
    · exact (by simpa only [min_eq_left hv] using hs.1 : 0<s).ne'
    · exact (by simpa only [max_eq_left hv] using hs.2 : s<0).ne
  rw [←div_eq (u := (s,k)) (vel0 _)]
  exact mul_ne_zero he (h s hi).2.ne

theorem start_vel (u : Data) : v (out u) = p u := rfl
theorem end_vel (u : Data) : v (back u) = -n u := by simp [n]

section Regular

variable (hu : u ∈ region)
include hu

theorem launched : ExistsAt (out u) := (cuts hu).left.active.1
theorem returned : ExistsAt (back u) := (cuts hu).right.active.1
theorem end_height : x (back u) = height u := (cuts hu).hits.symm
theorem low_height : height u < 0 := (cuts hu).left.below (cuts hu).before.ne

theorem positive_p : 0 < p u := (cuts hu).left.active.positive (cuts hu).before

theorem positive_n : 0 < n u := neg_pos.mpr ((cuts hu).right.active.negative (cuts hu).after)

theorem loss : n u < p u := by
  have h := cuts hu
  have hl := h.left.budget right_mem_uIcc left_mem_uIcc h.before
  have hr := h.right.budget left_mem_uIcc right_mem_uIcc h.after
  have he := hr.trans hl
  change potential u.2 (x (back u))+v (back u)^2/2 < potential u.2 (height u)+p u^2/2 at he
  rw [end_height hu,end_vel] at he
  nlinarith only [he,positive_p hu,positive_n hu]

theorem total : 0 < V u := add_pos (positive_p hu) (positive_n hu)
theorem zmem : z u ∈ Ioo 0 1 :=
  ⟨div_pos (sub_pos.mpr (loss hu)) (total hu),(div_lt_one (total hu)).mpr
    (by unfold V; linarith only [positive_n hu])⟩

theorem out_s : ContDiffAt ℝ ω out u := (positive_center hu).prodMk (contDiffAt_const.prodMk contDiffAt_snd)
theorem back_s : ContDiffAt ℝ ω back u :=
  ((positive_center hu).add contDiffAt_fst).prodMk (contDiffAt_const.prodMk contDiffAt_snd)
theorem p_s : ContDiffAt ℝ ω p u := (launched hu).vs.comp _ (out_s hu)
theorem n_s : ContDiffAt ℝ ω n u := ((returned hu).vs.comp _ (back_s hu)).neg
theorem h_s : ContDiffAt ℝ ω height u := (launched hu).xs.comp _ (out_s hu)
theorem z_s : ContDiffAt ℝ ω z u := ((p_s hu).sub (n_s hu)).div ((p_s hu).add (n_s hu)) (total hu).ne'
theorem input_s : ContDiffAt ℝ ω input u :=
  contDiffAt_snd.fst.add (contDiffAt_snd.snd.mul (h_s hu))
theorem force_s : ContDiffAt ℝ ω (fun u => force u.2 (height u)) u := by
  have hh := h_s hu
  unfold force
  fun_prop
theorem A_s : ContDiffAt ℝ ω compA u := by
  have hs := z_s hu
  have hp := p_s hu
  have hn := n_s hu
  have h₀ := positive_n hu
  have h₁ := positive_p hu
  have hd := (force_s hu).mul (hp.add hn)
  have he : ContDiffAt ℝ ω σ u := hd.div (contDiffAt_const.mul (hp.mul hn)) (by positivity)
  exact he.neg.sub ((hs.div_const 4).sub ((hs.mul (hs.log (zmem hu).1.ne')).div_const 6))
theorem Q_s : ContDiffAt ℝ ω Q u :=
  (((p_s hu).pow 2).sub ((n_s hu).pow 2)).mul
    ((((positive_center hu).add ((positive_center hu).add contDiffAt_fst)).div_const 2).exp)
theorem T_s : ContDiffAt ℝ ω T u := by
  have ho := launched hu
  have hr := returned hu
  have he : v (back u) ≠ 0 := by rw [end_vel]; exact neg_ne_zero.mpr (positive_n hu).ne'
  exact (Q_s hu).mul (((ho.Ys.div ho.vs (positive_p hu).ne').comp _ (out_s hu)).sub
    ((hr.Ys.div hr.vs he).comp _ (back_s hu)))
theorem G_s : ContDiffAt ℝ ω G u := by
  have ho := launched hu
  have hr := returned hu
  have he : v (back u) ≠ 0 := by rw [end_vel]; exact neg_ne_zero.mpr (positive_n hu).ne'
  exact ((Q_s hu).pow 2).mul (((ho.num_smooth.div (ho.vs.pow 3)
    (pow_ne_zero 3 (positive_p hu).ne')).comp _ (out_s hu)).sub
    ((hr.num_smooth.div (hr.vs.pow 3) (pow_ne_zero 3 he)).comp _ (back_s hu)))

end Regular
end Parabolic

end
end FourCycles.Quarter
