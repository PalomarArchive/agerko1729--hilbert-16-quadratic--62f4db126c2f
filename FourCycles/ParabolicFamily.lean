module

public import FourCycles.ParabolicRates

@[expose] public section

/-!
# Realization of the running parabolic model

The functions are defined by the canonical stationary-start motion.
Reversal of duration supplies the parity in the Taylor recurrence.
-/

namespace FourCycles.Quarter

open Set Filter
open scoped Topology ContDiff

noncomputable section

namespace Parabolic

variable {u : Data} {k : Plane} {t : ℝ}

theorem short_slice (k : Plane) : ∀ᶠ t in 𝓝[>] 0, (t,k) ∈ region := by
  have he : ∀ᶠ t in 𝓝 0, 0 < t → (t,k) ∈ region :=
    (continuousAt_id.prodMk continuousAt_const).eventually (short k)
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t h ht
  exact h ht

theorem force_slice (k : Plane) : ContDiffAt ℝ ω (fun t => F (t,k)) 0 := by
  have hh := Germ.pos.slice k
  unfold F force
  fun_prop

def jets (k : Plane) : ℕ → Taylor.Series
  | 0 => ⟨fun t => F (t,k),force_slice k⟩
  | 1 => ⟨fun t => input (t,k),by
      have h := Germ.pos.slice k
      unfold input slope
      fun_prop⟩
  | 2 => ⟨fun _ => k.2,contDiffAt_const⟩
  | _+3 => ⟨fun _ => 0,contDiffAt_const⟩

def motion (k : Plane) : Taylor.Motion where
  V := ⟨fun t => V (t,k),(Germ.launch.add Germ.ret).slice k⟩
  z := ⟨fun t => z (t,k),Germ.asymmetry.slice k⟩
  T := ⟨fun t => T (t,k),Germ.first.slice k⟩
  G := ⟨fun t => G (t,k),Germ.second.slice k⟩
  F := jets k
  one := by simp [jets,F,force]
  symm := Eventually.of_forall fun s => symmetry (s,k)
  force := by
    intro j
    filter_upwards [short_slice k] with s hs
    rcases j with _|_|_|j
    · exact (F_rate hs).deriv
    · have hd := (((height_rate hs).const_mul k.2).const_add k.1).deriv
      rw [flux_eq hs,mul_comm k.2] at hd
      exact hd
    · simp [jets,Taylor.D]
    · simp [jets,Taylor.D]
  rate := by
    filter_upwards [short_slice k] with s hs
    change deriv (fun t => V (t,k)) s = F (s,k) ∧
      V (s,k) * deriv (fun t => z (t,k)) s = V (s,k)*(1-z (s,k)^2)/2-2*z (s,k)*F (s,k) ∧
      2*z (s,k)*deriv (fun t => T (t,k)) s = T (s,k)-2*z (s,k)*Response.B s (z (s,k)) ∧
      z (s,k)*deriv (fun t => G (t,k)) s = G (s,k) + z (s,k)*Response.C s (z (s,k))
    refine ⟨(V_rate hs).deriv,?_,?_,?_⟩
    · rw [(z_rate hs).deriv]
      have hn := (total hs).ne'
      field_simp
    · rw [(T_rate hs).deriv]
      have hn := (zmem hs).1.ne'
      field_simp
    · rw [(G_rate hs).deriv]
      have hn := (zmem hs).1.ne'
      field_simp

@[simp] theorem jet_data (k : Plane) : (motion k).data = k := by
  change (input (0,k),k.2) = k
  simp [input,slope]

theorem term (k : Plane) (j : Jet) (g : Taylor.Series) {l : ℝ} (he : (motion k).terms j g l) :
    ∃ W : ℝ → ℝ, ContinuousAt W 0 ∧ ∀ᶠ t in 𝓝 0, g t = t^j.n*(j.c+t^2*W t) := by
  obtain ⟨f,hf,_,h⟩ := (motion k).remainder he
  refine ⟨fun t => j.shape (t,(motion k).data)+t^4*f t,?_,h⟩
  have hh := hf.continuousAt
  unfold Jet.shape
  fun_prop

theorem z_term (k : Plane) : ∃ W : ℝ → ℝ, ContinuousAt W 0 ∧
    ∀ᶠ t in 𝓝 0, z (t,k) = t/6 + t^3*W t := by
  obtain ⟨f,hf,h⟩ := term k _ _ (motion k).z_terms
  refine ⟨f,hf,?_⟩
  filter_upwards [h] with t ht
  change z (t,k) = t^1*(1/6+t^2*f t) at ht
  rw [ht]
  ring

theorem z_limit (k : Plane) : Tendsto (fun t => z (t,k)/t) (𝓝[>] 0) (𝓝 (1/6)) := by
  obtain ⟨f,hf,h⟩ := z_term k
  have hp := (show ContinuousAt (fun t => 1/6+t^2*f t) 0 by fun_prop).tendsto
  simp only [zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero] at hp
  apply (hp.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [h.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht he
  have hn := (show 0 < t from he).ne'
  rw [ht]
  field_simp

theorem T_limit (k : Plane) : Tendsto (fun t => (T (t,k)-2/3*t^2)/t^3) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨f,hf,h⟩ := term k _ _ (motion k).T_terms
  have hp := (show ContinuousAt (fun t => t*f t) 0 by fun_prop).tendsto
  simp only [zero_mul] at hp
  apply (hp.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [h.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht he
  have hn := (show 0 < t from he).ne'
  change T (t,k) = t^2*(2/3+t^2*f t) at ht
  rw [ht]
  field_simp
  ring

def theta (u : Data) := F u * (dP u+dN u) / (4*(dP u*dN u))

@[simp] theorem theta_zero (k : Plane) : theta (0,k) = 1 := by norm_num [theta,F,force]

theorem theta_flip (k : Plane) : ∀ᶠ t in 𝓝 0, theta (-t,k) = theta (t,k) := by
  have he : ∀ᶠ t in 𝓝 0, height (-t,k)=height (t,k) :=
    (continuousAt_id.prodMk continuousAt_const).eventually (h_flip k)
  filter_upwards [he] with t ht
  by_cases h : t=0
  · simp [h]
  have hp := pair_flip (t,k)
  change p (-t,k) = -n (t,k) ∧ n (-t,k) = -p (t,k) at hp
  simp only [theta,F,dP,dN,divide,ht,ite_eq_right h,ite_eq_right (neg_ne_zero.mpr h),hp.1,hp.2,neg_div_neg_eq]
  rw [add_comm (n _ / _),mul_comm (n _ / _)]

theorem theta_slice (k : Plane) : ContDiffAt ℝ ω (fun t => theta (t,k)) 0 := by
  have hp := Germ.up.slice k
  have hn := Germ.down.slice k
  exact ((force_slice k).mul (hp.add hn)).div (contDiffAt_const.mul (hp.mul hn)) (by norm_num)

theorem theta_rate (k : Plane) : deriv (fun t => theta (t,k)) 0 = 0 := by
  have hd := ((theta_slice k).differentiableAt (by simp)).hasDerivAt
  have hh := hd.comp_of_eq 0 ((hasDerivAt_id' (0:ℝ)).neg) (by simp)
  have he := (hd.congr_of_eventuallyEq (theta_flip k)).unique hh
  linarith only [he]

theorem theta_eq (hu : u ∈ region) : theta u = u.1*σ u := by
  have h := (cuts hu).time.ne'
  have h₁ := (positive_p hu).ne'
  have h₂ := (positive_n hu).ne'
  simp only [theta,σ,F,V,dP,dN,divide,ite_eq_right h]
  field_simp

theorem companion_limit (k : Plane) :
    Tendsto (fun t => σ (t,k)-1/t) (𝓝[>] 0) (𝓝 0) := by
  let f := fun u : Data => theta u-1
  have h₀ : f (0,k)=0 := by simp [f]
  have hh := div_slice (f := f) ((theta_slice k).sub contDiffAt_const) h₀
  have ht : divide f (0,k) = 0 := by
    rw [div0]
    unfold f
    rw [deriv_sub_const,theta_rate]
  have hi := hh.continuousAt.tendsto
  rw [ht] at hi
  apply (hi.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [short_slice k] with t hu
  have hn : t ≠ 0 := (cuts hu).time.ne'
  rw [divide,ite_eq_right hn]
  unfold f
  rw [theta_eq hu]
  field_simp

theorem continuous_flight (hu : u ∈ region) {f : Data → ℝ} (a : Germ f)
    (b : ∀ {u}, u ∈ region → ContDiffAt ℝ ω f u) :
    ContinuousOn (fun t => f (t,u.2)) (Icc 0 u.1) := by
  intro s hs
  rcases hs.1.eq_or_lt with rfl|hh
  · exact (a.slice u.2).continuousAt.continuousWithinAt
  have he := (b (shorter hu ⟨hh,hs.2⟩)).continuousAt
  exact (he.comp_of_eq (continuousAt_id.prodMk continuousAt_const) rfl).continuousWithinAt

theorem expansion (h : (t,k) ∈ region) :
    ∃ w : ℝ → ℝ, ContinuousOn w (Icc 0 t) ∧ ∀ s ∈ Ioc 0 t, z (s,k) = s/6+s^3*w s := by
  obtain ⟨g,hg,he⟩ := z_term k
  let f := fun s => (z (s,k)-s/6)/s^3
  let w := Function.update f 0 (g 0)
  have hz : w =ᶠ[𝓝 0] g := by
    filter_upwards [he] with s hs
    by_cases hp : s=0
    · simp [w,hp]
    rw [show w s = f s from Function.update_of_ne hp _ _]
    unfold f
    rw [hs]
    field_simp
    ring
  refine ⟨w,?_,?_⟩
  · intro a ha
    by_cases he : a = 0
    · subst a; exact (hg.congr_of_eventuallyEq hz).continuousWithinAt
    have hh : w =ᶠ[𝓝 a] f := (eventually_ne_nhds he).mono fun _ h => Function.update_of_ne h _ _
    have hs := (z_curve (shorter h ⟨lt_of_le_of_ne ha.1 (Ne.symm he),ha.2⟩)).continuousAt
    have hi : ContinuousAt f a := (hs.sub (continuousAt_id.div_const 6)).div
      (continuousAt_id.pow 3) (pow_ne_zero 3 he)
    exact (hi.congr_of_eventuallyEq hh).continuousWithinAt
  intro a ha
  rw [show w a = f a from Function.update_of_ne ha.1.ne' _ _]
  unfold f
  rw [mul_div_cancel₀ _ (pow_ne_zero 3 ha.1.ne')]
  ring

def profile (h : (t,k) ∈ region) : Response.Order.Profile t where
  z := fun s => z (s,k)
  σ := fun s => σ (s,k)
  input := fun s => input (s,k)
  zmem := fun s hs => zmem (u := (s,k)) (shorter h hs)
  zcont := (continuous_flight (u := (t,k)) h Germ.asymmetry z_s).mono Ioc_subset_Icc_self
  zd := fun s hs => z_curve (u := (s,k)) (shorter h (Ioo_subset_Ioc_self hs))
  σd := fun s hs => companion (u := (s,k)) (shorter h (Ioo_subset_Ioc_self hs))
  zlim := z_limit k
  σlim := companion_limit k
  U := fun s => height (s,k)-height (t,k)
  p := fun s => p (s,k)
  n := fun s => n (s,k)
  W := fun y => force k (y+height (t,k))
  S := fun y => slope k (y+height (t,k))
  Uc := (continuous_flight (u := (t,k)) h Germ.pos h_s).sub continuousOn_const
  pc := continuous_flight (u := (t,k)) h Germ.launch p_s
  nc := continuous_flight (u := (t,k)) h Germ.ret n_s
  zc := continuous_flight (u := (t,k)) h Germ.asymmetry z_s
  zero := sub_self _
  p0 := p0 k
  n0 := n0 k
  speeds := fun s hs => ⟨positive_n (u := (s,k)) (shorter h hs),loss (u := (s,k)) (shorter h hs)⟩
  ratio := fun _ _ => rfl
  companion := by intro s hs; rw [sub_add_cancel]; rfl
  value := by intro s hs; rw [sub_add_cancel]; rfl
  slope := by
    intro y _
    simpa only [mul_one,Function.comp_def] using
      (force_rate k (y+height (t,k))).comp_of_eq y ((hasDerivAt_id' y).add_const (height (t,k))) rfl
  Ud := fun s hs => (height_rate (u := (s,k)) (shorter h (Ioo_subset_Ioc_self hs))).sub_const _
  pd := by
    intro s hs
    rw [sub_add_cancel]
    exact p_rate (u := (s,k)) (shorter h (Ioo_subset_Ioc_self hs))
  nd := by
    intro s hs
    rw [sub_add_cancel]
    exact n_rate (u := (s,k)) (shorter h (Ioo_subset_Ioc_self hs))
  T := fun s => T (s,k)
  Tcont := (continuous_flight (u := (t,k)) h Germ.first T_s).mono Ioc_subset_Icc_self
  Td := fun s hs => T_rate (u := (s,k)) (shorter h (Ioo_subset_Ioc_self hs))
  Tlim := T_limit k
  zexp := expansion h

theorem extend_region (h : u ∈ region) : ∃ R > u.1, (R,u.2) ∈ region := by
  have he : ∀ᶠ r in 𝓝 u.1, (r,u.2) ∈ region :=
    (continuousAt_id.prodMk continuousAt_const).eventually (smooth h).2
  exact ((show ∀ᶠ r in 𝓝[>] u.1, u.1 < r from self_mem_nhdsWithin).and
    (he.filter_mono nhdsWithin_le_nhds)).exists

def family : Family where
  region := region
  z := z
  T := T
  G := G
  A := compA
  input := input
  open_region := open_region
  pos := fun _ hu => (cuts hu).time
  earlier := fun _ hu _ ht => shorter hu ht
  z_smooth := fun _ hu => (z_s hu).of_le le_top
  T_smooth := fun _ hu => (T_s hu).of_le le_top
  G_smooth := fun _ hu => (G_s hu).of_le le_top
  A_smooth := fun _ hu => (A_s hu).of_le le_top
  input_smooth := fun _ hu => (input_s hu).differentiableAt (by simp)
  short_z := Germ.asymmetry.joint
  short_T := Germ.first.joint
  short_G := Germ.second.joint
  short_region := short
  reference := fun k => ⟨motion k,jet_data k,rfl,Eventually.of_forall fun _ => ⟨rfl,rfl,rfl⟩⟩
  flight := by
    intro u hu
    obtain ⟨R,hR,hr⟩ := extend_region hu
    refine ⟨R,hR,profile hr,?_,fun _ _ => ⟨rfl,rfl,rfl,rfl⟩⟩
    intro y _
    change slope u.2 (y+height (R,u.2)) = u.2.1+u.2.2*(y-(height (0,u.2)-height (R,u.2)))
    rw [slope,h0]
    ring
  second := fun _ hu => (Models.direction ((G_s hu).of_le le_top)).unique (G_rate hu)

end Parabolic

end
end FourCycles.Quarter
