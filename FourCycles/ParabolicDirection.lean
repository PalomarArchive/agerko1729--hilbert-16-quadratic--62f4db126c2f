module

public import FourCycles.ParabolicSign

@[expose] public section

/-!
# Two directions at fixed duration

One direction holds the vertical intercept of the force fixed.
The other holds the position of the section fixed. Their
separation follows from disconjugacy.
-/

namespace FourCycles.Quarter.Parabolic.Dirichlet

open Set Filter
open scoped Topology ContDiff

noncomputable section

variable {u : Data} {a : Phase} {s : ℝ}

theorem b_s : ContDiff ℝ ω b := by unfold b; fun_prop
theorem P_s (h : u ∈ region) : ContDiffAt ℝ ω P u := contDiffAt_snd.snd.mul (p_s h)
theorem N_s (h : u ∈ region) : ContDiffAt ℝ ω N u := contDiffAt_snd.snd.mul (n_s h)
theorem r_s (h : u ∈ region) : ContDiffAt ℝ ω r u := (p_s h).div (n_s h) (positive_n h).ne'

theorem diff {F : Fun} (hf : ContDiffAt ℝ ω F (s,u)) (d : Data) :
    HasDerivAt (fun t => F (s, move u d t)) (δ d F (s,u)) 0 := δ_rate hf d

theorem variation {f : Data → ℝ} (hf : ContDiffAt ℝ ω f u) (d : Data) :
    HasDerivAt (f ∘ move u d) (vary f d u) 0 := push d (hf.differentiableAt (by simp))

theorem b_eq (d u : Data) : vary b d u = d.2.2-u.2.1*d.2.1 := by
  have hp : HasDerivAt (fun t => (move u d t).2.1) d.2.1 0 := (move_rate u d).snd.fst
  have hq : HasDerivAt (fun t => (move u d t).2.2) d.2.2 0 := (move_rate u d).snd.snd
  have he := (variation (b_s.contDiffAt (x := u)) d).unique (hq.sub ((hp.pow 2).div_const 2))
  simp only [move_start] at he
  rw [he]
  ring

theorem moving {F : Fun} {d : Data} {w : ℝ → ℝ} {R v : ℝ}
    (h : ContDiffAt ℝ ω F (s,u)) (hd : HasDerivAt (eval F u) v s)
    (hw : HasDerivAt w R 0) (hs : w 0 = s) :
    HasDerivAt (fun t => F (w t,move u d t)) (R*v+δ d F (s,u)) 0 := by
  have he := (along h).unique hd
  have hp := (h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (hw.prodMk (move_rate u d)) (by simp [hs])
  rw [show (R,d) = R • ((1,0):Phase) + (0,d) by simp,map_add,map_smul,smul_eq_mul,he] at hp
  exact hp

namespace Valid
variable (h : Valid a)
include h

theorem position_d (d : Data) : HasDerivAt (eval (δ d point) a.2) (δ d speed a) a.1 :=
  mixed d h.pos_s (h.near.mono fun _ h => h.px)

theorem speed_d (d : Data) :
    HasDerivAt (eval (δ d speed) a.2) (-δ d speed a - point a * δ d point a - vary b d a.2) a.1 := by
  have hd := mixed d h.vel_s (h.near.mono fun _ h => h.pv)
  have he := (δ_rate h.fall_s d).unique
    (((δ_rate h.vel_s d).neg.sub (variation b_s.contDiffAt d)).sub (((δ_rate h.pos_s d).pow 2).div_const 2))
  simp only [move_start] at he
  rw [he] at hd
  convert! hd using 1
  ring

end Valid

namespace Good
variable (h : Good u)
include h

theorem vary_pos (d : Data) : Law u (eval (δ d point) u) (eval (δ d speed) u) (fun _ => vary b d u) :=
  ⟨fun _ hs => (h.yes hs).position_d d,fun _ hs => (h.yes hs).speed_d d⟩

theorem vary_at {f : Fun} {g : Data → ℝ} (d : Data) (hf : ContDiffAt ℝ ω f (s,u))
    (hg : ContDiffAt ℝ ω g u) (he : ∀ w, Good w → w.1 = u.1 → f (s,w)=g w)
    (hd : d.1 = 0) : δ d f (s,u) = vary g d u := by
  have hi : (fun t => f (s,move u d t)) =ᶠ[𝓝 0] g ∘ move u d :=
    ((move_lim u d).eventually h.beyond).mono fun t hu => he _ hu (move_fst u d t hd)
  exact (diff hf d).unique ((variation hg d).congr_of_eventuallyEq hi)

theorem vary0 (d : Data) (hd : d.1=0) : δ d point (0,u) = vary input d u :=
  h.vary_at d h.first.pos_s (input_s h.1.1) (fun _ h _ => h.pos0) hd

theorem vary1 (d : Data) (hd : d.1=0) : δ d point (u.1,u) = vary input d u :=
  h.vary_at d h.last.pos_s (input_s h.1.1) (fun _ h e => e ▸ h.pos1) hd

theorem vary_p (d : Data) (hd : d.1=0) : δ d speed (0,u) = vary P d u :=
  h.vary_at d h.first.vel_s (P_s h.1.1) (fun _ h _ => h.p0) hd

theorem vary_n (d : Data) (hd : d.1=0) : δ d speed (u.1,u) = -vary N d u := by
  have he := h.vary_at d h.last.vel_s (N_s h.1.1).neg (fun _ h e => e ▸ h.n1) hd
  simpa [vary,fderiv_neg] using he

theorem vary_peak (d : Data) : δ d point (-center u,u) = d.2.1 := by
  have hi := h.yes (Ioo_subset_Icc_self h.mid)
  have hd := moving (d := d) hi.pos_s hi.px (variation (positive_center h.1.1) d).neg (by simp)
  have he : (fun t => point (-center (move u d t),move u d t)) =ᶠ[𝓝 0] fun t => (move u d t).2.1 :=
    ((move_lim u d).eventually h.beyond).mono fun _ h => h.peak
  have hp : HasDerivAt (fun t => (move u d t).2.1) d.2.1 0 := (move_rate u d).snd.fst
  have he := hd.unique (hp.congr_of_eventuallyEq he)
  rwa [h.stop,mul_zero,zero_add] at he

end Good

def Bv (u : Data) : Data := (0,1,u.2.1)
def α (u : Data) := (vary input (Bv u) u)⁻¹ • Bv u
def β (u : Data) := e₂ - (vary input e₂ u) • α u

@[simp] theorem α_time (u : Data) : (α u).1=0 := by simp [α,Bv]
@[simp] theorem β_time (u : Data) : (β u).1=0 := by simp [β,e₂]
@[simp] theorem Bv_b (u : Data) : vary b (Bv u) u = 0 := by simp [b_eq,Bv]
@[simp] theorem α_b (u : Data) : vary b (α u) u = 0 := by
  unfold α vary
  rw [map_smul,show fderiv ℝ b u (Bv u) = 0 from Bv_b u,smul_zero]
@[simp] theorem β_b (u : Data) : vary b (β u) u = 1 := by
  unfold β vary
  rw [map_sub,map_smul,show fderiv ℝ b u (α u) = 0 from α_b u,smul_zero,sub_zero]
  change vary b e₂ u = 1
  simp [e₂,b_eq]

namespace Good
variable (h : Good u)
include h

theorem uniform : Law u (fun s => l (s,u)+m (s,u)) (fun s => ld (s,u)+md (s,u)) 0 := by
  refine ⟨fun _ hs => (h.yes hs).lx.add (h.yes hs).mx,?_⟩
  intro s hs
  convert! (h.yes hs).lv.add (h.yes hs).mv using 1
  simp only [Pi.zero_apply]
  ring

theorem horizontal (d : Data) (hd : d.1=0) (hb : vary b d u=0) (hs : s ∈ Icc 0 u.1) :
    δ d point (s,u) = vary input d u * (l (s,u)+m (s,u)) := by
  apply (h.vary_pos d).equal (h.uniform.scale (vary input d u)) h _ _ _ hs
  · simp [eval,h.vary0 d hd,h.left0,h.right0]
  · simp [eval,h.vary1 d hd,h.left1,h.right1]
  intro s hs
  simp [hb]

theorem Bv_pos : 0 < vary input (Bv u) u := by
  have hh := h.horizontal (Bv u) rfl (Bv_b u) (Ioo_subset_Icc_self h.mid)
  rw [h.vary_peak] at hh
  exact pos_of_mul_pos_left (hh ▸ (show 0 < (Bv u).2.1 from zero_lt_one))
    (add_pos (h.pair h.mid).1 (h.pair h.mid).2).le

theorem α_input : vary input (α u) u=1 := by
  unfold α vary
  rw [map_smul,smul_eq_mul]
  exact inv_mul_cancel₀ h.Bv_pos.ne'

theorem β_input : vary input (β u) u=0 := by
  unfold β vary
  rw [map_sub,map_smul,show fderiv ℝ input u (α u) = 1 from h.α_input,smul_eq_mul,mul_one,sub_self]

theorem α_pos (hs : s ∈ Icc 0 u.1) : δ (α u) point (s,u) = l (s,u)+m (s,u) := by
  rw [h.horizontal _ (α_time _) (α_b _) hs,h.α_input,one_mul]

theorem β_pos (hs : s ∈ Ioo 0 u.1) : 0 < δ (β u) point (s,u) := by
  apply (h.vary_pos (β u)).pos h _ _ _ hs
  · rw [eval,h.vary0 _ (β_time _),h.β_input]
  · rw [eval,h.vary1 _ (β_time _),h.β_input]
  simp

theorem α_interior (hs : s ∈ Ioo 0 u.1) : 0 < δ (α u) point (s,u) := by
  rw [h.α_pos (Ioo_subset_Icc_self hs)]
  exact add_pos (h.pair hs).1 (h.pair hs).2

end Good

def step (u : Data) (t : ℝ) := center (t,u.2) - center u

theorem shift_eq (u : Data) (t a : ℝ) :
    visit (step u t+a,u) = visit (a,(t,u.2)) := by
  unfold visit step
  congr 1
  ring

theorem shift_pos (u : Data) (t a : ℝ) :
    point (step u t+a,u) = point (a,(t,u.2)) := by rw [point,shift_eq]; rfl

theorem shift_vel (u : Data) (t a : ℝ) :
    speed (step u t+a,u) = speed (a,(t,u.2)) := by rw [speed,shift_eq]; rfl

namespace Good
variable (h : Good u) {t : ℝ}
include h

theorem back (ht : t ∈ Ioc 0 u.1) : Good (t,u.2) := ⟨family.back h.1 ht,h.2⟩

theorem step_bounds (ht : t ∈ Ioo 0 u.1) : 0 < step u t ∧ step u t+t < u.1 := by
  have reg (s) (hs : s ∈ Icc t u.1) := (h.back ⟨ht.1.trans_le hs.1,hs.2⟩).1.1
  have hl : StrictAntiOn (fun s => center (s,u.2)) (Icc t u.1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun s hs => (center_rate (reg s hs)).continuousAt.continuousWithinAt)
    intro s hs
    have hp := reg s (interior_subset hs)
    rw [(center_rate hp).deriv]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (positive_n hp)) (total hp)
  have hr : StrictMonoOn (fun s => other (s,u.2)) (Icc t u.1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun s hs => (other_rate (reg s hs)).continuousAt.continuousWithinAt)
    intro s hs
    have hp := reg s (interior_subset hs)
    rw [(other_rate hp).deriv]
    exact div_pos (positive_p hp) (total hp)
  have ha := left_mem_Icc.mpr ht.2.le
  have hb := right_mem_Icc.mpr ht.2.le
  have hi := hr ha hb ht.2
  change center (t,u.2) + t < center u + u.1 at hi
  exact ⟨sub_pos.mpr (hl ha hb ht.2),by unfold step; linarith only [hi]⟩

theorem sample (ht : t ∈ Ioo 0 u.1) (d : Data) (hd : d.1=0)
    (hx : ∀ s ∈ Ioo 0 u.1, 0 < δ d point (s,u)) : 0 < vary input d (t,u.2) := by
  let v := (t,u.2)
  have hb := h.back (Ioo_subset_Ioc_self ht)
  have hw (s : ℝ) : move v d s = (t,(move u d s).2) := Prod.ext (move_fst _ _ _ hd) rfl
  let C := vary center d v-vary center d u
  let w := fun s => center (move v d s) - center (move u d s)
  have hc : HasDerivAt w C 0 := (variation (positive_center hb.1.1) d).sub (variation (positive_center h.1.1) d)
  have hh := h.step_bounds ht
  have go (a : ℝ) (ha : a ∈ Icc 0 t) (he : ∀ w, Good w → w.1=t → point (a,w)=input w)
      (hp : 0 ≤ C*speed (a,v)) : 0 < vary input d v := by
    have hs : step u t+a ∈ Ioo 0 u.1 := ⟨by linarith only [hh.1,ha.1],by linarith only [hh.2,ha.2]⟩
    have hv := h.yes (Ioo_subset_Icc_self hs)
    have hj := moving (d := d) hv.pos_s hv.px (hc.add_const a) (by simp [w,step,v])
    have hq : input ∘ move v d =ᶠ[𝓝 0] fun s => point (w s+a,move u d s) := by
      filter_upwards [(move_lim v d).eventually hb.beyond] with s hs
      change input (move v d s) = _
      rw [←he _ hs (move_fst _ _ _ hd)]
      unfold w
      rw [hw]
      exact (shift_pos _ _ _).symm
    have hy := (variation (input_s hb.1.1) d).unique (hj.congr_of_eventuallyEq hq)
    rw [shift_vel] at hy
    exact hy.symm ▸ add_pos_of_nonneg_of_pos hp (hx _ hs)
  rcases le_total 0 C with hi|hi
  · apply go 0 ⟨le_rfl,ht.1.le⟩ (fun _ h _ => h.pos0)
    rw [hb.p0]
    exact mul_nonneg hi hb.Ppos.le
  apply go t ⟨ht.1.le,le_rfl⟩ (fun _ h e => e ▸ h.pos1)
  rw [show speed (t,v) = -N v from hb.n1]
  exact mul_nonneg_of_nonpos_of_nonpos hi (neg_nonpos.mpr hb.Npos.le)

end Good

end
end FourCycles.Quarter.Parabolic.Dirichlet
