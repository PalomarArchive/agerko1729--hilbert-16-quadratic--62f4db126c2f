module

public import FourCycles.ParabolicCut

@[expose] public section

/-!
# Smooth extension through a zero-duration cut

Reversing the sign of the duration exchanges the two ends.
The signed square root of the height drop has nonzero derivative
at the turn, where the ordinary implicit equation degenerates.
-/

namespace FourCycles.Quarter

open Set Filter
open scoped Topology ContDiff

noncomputable section

namespace Parabolic

variable {u : Data} {k : Plane} {s t : ℝ}

def mirror (u : Data) : Data := (-u.1,u.2)

@[simp] theorem flip (u : Data) : mirror (mirror u) = u := by simp [mirror]
@[simp] theorem flip0 (k : Plane) : mirror (0,k) = (0,k) := by simp [mirror]

def center (u : Data) :=
  if 0 < u.1 then minus u else if u.1 < 0 then plus (mirror u) else 0

def other (u : Data) := center u+u.1
def fstCut (u : Data) : Data := (center u,u.2)
def sndCut (u : Data) : Data := (other u,u.2)

@[simp] theorem center0 (k : Plane) : center (0,k) = 0 := by simp [center]
@[simp] theorem other0 (k : Plane) : other (0,k) = 0 := by simp [other]
@[simp] theorem fst0 (k : Plane) : fstCut (0,k) = (0,k) := by simp [fstCut]
@[simp] theorem snd0 (k : Plane) : sndCut (0,k) = (0,k) := by simp [sndCut]

@[simp] theorem center_flip (u : Data) : center (mirror u) = other u := by
  obtain ⟨t,k⟩ := u
  rcases lt_trichotomy 0 t with h|rfl|h
  · simp [center,other,mirror,h,h.not_gt,plus]
  · simp
  · simp [center,other,mirror,h,h.not_gt,plus]

@[simp] theorem other_flip (u : Data) : other (mirror u) = center u := by
  rw [←center_flip,flip]
@[simp] theorem fst_flip (u : Data) : fstCut (mirror u) = sndCut u := by rw [fstCut,center_flip]; rfl
@[simp] theorem snd_flip (u : Data) : sndCut (mirror u) = fstCut u := by rw [sndCut,other_flip]; rfl

theorem cuts (h : u ∈ region) : Cut u (center u) := by
  have he := chosen h
  simpa only [center,ite_eq_left he.time] using he

theorem positive_center (h : u ∈ region) : ContDiffAt ℝ ω center u := by
  apply (smooth h).1.congr_of_eventuallyEq
  filter_upwards [(smooth h).2] with p hp
  exact (cuts hp).actual.symm

theorem signed (k : Plane) :
    ∀ᶠ u in 𝓝 ((0:ℝ),k), u ∈ region ∨ u.1=0 ∨ mirror u ∈ region := by
  have he : Tendsto mirror (𝓝 (0,k)) (𝓝 (0,k)) := by
    simpa only [flip0] using (show ContinuousAt mirror (0,k) by unfold mirror; fun_prop).tendsto
  filter_upwards [short k,he.eventually (short k)] with u hp hn
  rcases lt_trichotomy u.1 0 with h|h|h
  · exact .inr (.inr (hn (neg_pos.mpr h)))
  · exact .inr (.inl h)
  · exact .inl (hp h)

theorem center_cont (k : Plane) : ContinuousAt center (0,k) := by
  change Tendsto _ _ _
  rw [center0]
  refine squeeze_zero_norm' (a := fun u : Data => |u.1|) ?_ ?_
  · filter_upwards [signed k] with u he
    rw [Real.norm_eq_abs]
    rcases he with h|h|h
    · have hc := cuts h
      rw [abs_of_neg hc.before,abs_of_pos hc.time]
      linarith only [hc.after]
    · simp [center,h]
    · have hc := cuts h
      have hb := hc.before
      have ha := hc.after
      rw [center_flip] at hb ha
      change center u + u.1 < 0 at hb
      change 0 < center u + u.1 + -u.1 at ha
      rw [abs_of_nonneg (by linarith),abs_of_neg (by linarith)]
      linarith
  simpa using (show ContinuousAt (fun u : Data => |u.1|) (0,k) by fun_prop).tendsto

def decay := divide (divide pos)
def root (u : Data) := u.1 * Real.sqrt (-decay u)

theorem decay_eq (u : Data) : u.1^2 * decay u = pos u := by
  rw [decay,pow_two,mul_assoc,div_eq (div_pos0 _),div_eq (pos0 _)]

theorem decay_smooth (k : Plane) : ContDiffAt ℝ ∞ decay (0,k) :=
  div_smooth (div_smooth (fun k => (pos_smooth (base k)).of_le le_top) pos0) div_pos0 k

theorem pos_slice (k : Plane) : ContDiffAt ℝ ω (fun t => pos (t,k)) 0 := by
  have hs : ContDiffAt ℝ ω (fun t : ℝ => (t,k)) 0 := by fun_prop
  have hh := (pos_smooth (base k)).comp 0 hs
  exact hh

theorem decay_slice (k : Plane) : ContDiffAt ℝ ω (fun t => decay (t,k)) 0 :=
  div_slice (div_slice (pos_slice k)
    (pos0 k)) (div_pos0 k)

@[simp] theorem decay0 (k : Plane) : decay (0,k) = -1/2 := by
  let d := fun t => divide pos (t,k)
  have hs : ContDiffAt ℝ ω d 0 :=
    div_slice (pos_slice k) (pos0 k)
  have hw : (fun t => vel (t,k)) =ᶠ[𝓝 0] fun t => d t + t * deriv d t := by
    filter_upwards [hs.eventually (by simp),(continuousAt_id.prodMk continuousAt_const).eventually
      (ready0 k).near] with t ht hp
    have he := ((hasDerivAt_id' t).mul (ht.differentiableAt (by simp)).hasDerivAt).congr_of_eventuallyEq
      (show (fun s => pos (s,k)) =ᶠ[𝓝 t] fun s => s * d s from
        Eventually.of_forall fun s => (div_eq (u := (s,k)) (pos0 _)).symm)
    simpa only [one_mul] using! (pos_d hp.1).unique he
  have hh := (hs.differentiableAt (by simp)).hasDerivAt.add
    ((hasDerivAt_id' (0:ℝ)).mul ((hs.derivWithin (m := ω) le_top).differentiableAt (by simp)).hasDerivAt)
  have he := (vel_d (base k)).unique (hh.congr_of_eventuallyEq hw)
  rw [acc0,one_mul,zero_mul,add_zero] at he
  rw [decay,div0]
  change deriv d 0 = _
  linarith

@[simp] theorem root0 (k : Plane) : root (0,k) = 0 := by simp [root]

theorem root_smooth (k : Plane) : ContDiffAt ℝ ∞ root (0,k) :=
  contDiffAt_fst.mul ((decay_smooth k).neg.sqrt (by norm_num))

theorem root_slice (k : Plane) : ContDiffAt ℝ ω (fun t => root (t,k)) 0 :=
  contDiffAt_id.mul ((decay_slice k).neg.sqrt (by norm_num))

theorem root_d (k : Plane) : HasDerivAt (fun t => root (t,k)) (Real.sqrt (1/2)) 0 := by
  have h := ((decay_slice k).neg.sqrt (by norm_num)).differentiableAt (by simp)
  convert! (hasDerivAt_id' (0:ℝ)).mul h.hasDerivAt using 1
  norm_num

theorem root_sq (h : Branch (s,k)) (hs : s ≠ 0) : root (s,k)^2 = -pos (s,k) := by
  have he := decay_eq (s,k)
  have hh := h.below hs
  have hp : 0 < -decay (s,k) := by
    by_contra! hn
    exact (he.trans_lt hh).not_ge (mul_nonneg (sq_nonneg _) (neg_nonpos.mp hn))
  rw [root,mul_pow,Real.sq_sqrt hp.le,mul_neg,he]

def equation (p : Data × ℝ) := root (p.2,p.1.2)+root (p.2+p.1.1,p.1.2)

theorem positive_eq (h : u ∈ region) : equation (u,center u) = 0 := by
  have hc := cuts h
  have he := root_sq hc.left hc.before.ne
  have he' := root_sq hc.right hc.after.ne'
  rw [hc.hits] at he
  have hl : root (center u,u.2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc.before.le (Real.sqrt_nonneg _)
  have hr : 0 ≤ root (center u+u.1,u.2) := mul_nonneg hc.after.le (Real.sqrt_nonneg _)
  unfold equation
  nlinarith only [he,he',hl,hr]

theorem zero_equation (k : Plane) : ∀ᶠ u in 𝓝 ((0:ℝ),k), equation (u,center u) = 0 := by
  filter_upwards [signed k] with u h
  rcases h with h|h|h
  · exact positive_eq h
  · simp [equation,h,center]
  · have he := positive_eq h
    change root (fstCut (mirror u))+root (sndCut (mirror u)) = 0 at he
    rw [fst_flip,snd_flip,add_comm] at he
    exact he

theorem smooth_solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {n : WithTop ℕ∞} (hn : n ≠ 0) {f : E × ℝ → ℝ} {a : E} {g : E → ℝ} {d : ℝ}
    (hg : ContinuousAt g a) (h0 : g a = 0)
    (hf : ContDiffAt ℝ n f (a,0)) (he : ∀ᶠ p in 𝓝 a, f (p,g p) = 0)
    (hd : HasDerivAt (fun t => f (a,t)) d 0) (hr : d ≠ 0) : ContDiffAt ℝ n g a := by
  obtain ⟨h,_,hs,_,hu⟩ := implicit_cut hn hf (h0 ▸ he.self_of_nhds) hd hr
  rw [←h0] at hu
  apply hs.congr_of_eventuallyEq
  filter_upwards [he,(continuousAt_id.prodMk hg).eventually hu] with p hp hq
  exact (hq (hp.trans h0.symm)).symm

theorem eq_rate (k : Plane) : HasDerivAt (fun s => equation ((0,k),s))
    (Real.sqrt (1/2)+Real.sqrt (1/2)) 0 := by
  simpa only [equation,add_zero,Pi.add_def] using (root_d k).add (root_d k)

theorem center_smooth (k : Plane) : ContDiffAt ℝ ∞ center (0,k) := by
  have ha := root_smooth k
  have he : ContDiffAt ℝ ∞ equation ((0,k),0) := by
    unfold equation
    have hb : ContDiffAt ℝ ∞ root (0+0,k) := by rwa [add_zero]
    exact (ha.comp ((0,k),0) (contDiffAt_snd.prodMk contDiffAt_fst.snd)).add
      (hb.comp ((0,k),0) ((contDiffAt_snd.add contDiffAt_fst.fst).prodMk contDiffAt_fst.snd))
  exact smooth_solution (by simp) (center_cont k) (center0 k) he (zero_equation k) (eq_rate k) (by positivity)

theorem center_slice (k : Plane) : ContDiffAt ℝ ω (fun t => center (t,k)) 0 := by
  have ha := root_slice k
  have hb : ContDiffAt ℝ ω (fun t => root (t,k)) (0+0) := by rwa [add_zero]
  let f := fun p : Plane => equation ((p.1,k),p.2)
  have he : ContDiffAt ℝ ω f (0,0) := (ha.comp (0,0) contDiffAt_snd).add
    (hb.comp (0,0) (contDiffAt_snd.add contDiffAt_fst))
  have hc : ContinuousAt (fun t : ℝ => (t,k)) 0 := continuousAt_id.prodMk continuousAt_const
  exact smooth_solution (by simp) ((center_cont k).comp_of_eq hc rfl) (center0 k) he
    (hc.eventually (zero_equation k)) (eq_rate k) (by positivity)

theorem center_d (k : Plane) : HasDerivAt (fun t => center (t,k)) (-1/2) 0 := by
  have h := ((center_slice k).differentiableAt (by simp)).hasDerivAt
  have hh := ((root_d k).comp_of_eq 0 h (center0 k).symm).add
    ((root_d k).comp_of_eq 0 (h.add (hasDerivAt_id' 0)) (by simp))
  have he : (fun t => equation ((t,k),center (t,k))) =ᶠ[𝓝 0] (fun _ => 0) :=
    (continuousAt_id.prodMk continuousAt_const).eventually (zero_equation k)
  have hw := hh.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq he)
  have hv : 0 < Real.sqrt (1/2) := by positivity
  have hr : deriv (fun t => center (t,k)) 0 = -1/2 := by
    apply mul_left_cancel₀ hv.ne'
    linarith only [hw]
  rwa [hr] at h

end Parabolic

end
end FourCycles.Quarter
