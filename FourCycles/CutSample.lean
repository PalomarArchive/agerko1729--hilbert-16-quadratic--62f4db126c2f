module

public import FourCycles.CutTail

@[expose] public section

/-!
# Sampling a cut flight by signed remaining time

The selected time interval can be shorter than the unsigned
duration when a secondary pair contributes with opposite sign.
The squared-speed difference has derivative pn in this clock.
-/

namespace FourCycles.Excursion
open Set Filter
open scoped Topology
noncomputable section

structure TimedFlight (r : ℝ) where
  W : ℝ → ℝ
  v : CutFlight W
  x : ℝ → ℝ
  inside : MapsTo x (Ioo 0 r) (Ioo 0 v.h)
  endpoint : x r = 0
  cont : ContinuousOn x (Ioc 0 r)
  time : ∀ t ∈ Ioc 0 r, v.elapsed (x t) = r-t
  gain : ∀ t ∈ Ioc 0 r, 0 < v.n.speed (x t) ∧ v.n.speed (x t) < v.p.speed (x t)
  cut : v.loss v.h = 0
  span : r ≤ v.duration

namespace TimedFlight
variable {r t : ℝ} (u : TimedFlight r)

def p := u.v.p.speed ∘ u.x
def n := u.v.n.speed ∘ u.x
def sum (t : ℝ) := u.p t + u.n t
def z (t : ℝ) := (u.p t-u.n t)/u.sum t
def loss (t : ℝ) := u.v.loss (u.x t)
def force := u.W ∘ u.x

theorem closed : MapsTo u.x (Ioc 0 r) (Icc 0 u.v.h) := by
  intro t ht
  rcases ht.2.lt_or_eq with h | rfl
  · exact Ioo_subset_Icc_self (u.inside ⟨ht.1,h⟩)
  rw [u.endpoint]; exact left_mem_Icc.mpr u.v.h_pos.le

theorem pc : ContinuousOn u.p (Ioc 0 r) := u.v.p.cont.comp u.cont u.closed
theorem nc : ContinuousOn u.n (Ioc 0 r) := u.v.n.cont.comp u.cont u.closed

theorem speeds (ht : t ∈ Ioc 0 r) : 0 < u.n t ∧ u.n t < u.p t := u.gain t ht
theorem positive (ht : t ∈ Ioc 0 r) : 0 < u.sum t := add_pos ((u.speeds ht).1.trans (u.speeds ht).2) (u.speeds ht).1
theorem zc : ContinuousOn u.z (Ioc 0 r) := (u.pc.sub u.nc).div (u.pc.add u.nc) (fun _ ht => (u.positive ht).ne')
theorem bounds (ht : t ∈ Ioc 0 r) : u.z t ∈ Ioo 0 1 := by
  obtain ⟨hn,hp⟩ := u.speeds ht
  refine ⟨div_pos (sub_pos.mpr hp) (u.positive ht),(div_lt_one (u.positive ht)).mpr ?_⟩
  unfold sum; linarith only [hn]

theorem factors (ht : t ∈ Ioc 0 r) :
    u.p t = u.sum t*(1+u.z t)/2 ∧ u.n t = u.sum t*(1-u.z t)/2 := by
  have he := u.positive ht
  unfold z
  constructor <;> field_simp <;> unfold sum <;> ring

theorem loss_eq (ht : t ∈ Ioc 0 r) : u.loss t = u.sum t^2*u.z t/2 := by
  change u.p t^2/2-u.n t^2/2 = _
  rw [(u.factors ht).1,(u.factors ht).2]; ring

theorem lp (ht : t ∈ Ioc 0 r) : 0 < u.loss t := by
  rw [u.loss_eq ht]
  exact div_pos (mul_pos (sq_pos_of_pos (u.positive ht)) (u.bounds ht).1) zero_lt_two

theorem xd (ht : t ∈ Ioo 0 r) : HasDerivAt u.x (-(u.p t*u.n t)/u.sum t) t := by
  have hh := u.inside ht
  have hn := u.speeds (Ioo_subset_Ioc_self ht)
  have hp := hn.1.trans hn.2
  have hd := ((u.v.p.time _ hh).add (u.v.n.time _ hh)).const_sub r
  have hcont := u.cont.continuousAt (mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Ioc_self)
  have htime : ∀ᶠ s in 𝓝 t, r-u.v.elapsed (u.x s) = s := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    rw [u.time _ (Ioo_subset_Ioc_self hs)]; ring
  have he := neg_ne_zero.mpr (add_pos (one_div_pos.mpr hp) (one_div_pos.mpr hn.1)).ne'
  apply (HasDerivAt.of_local_left_inverse hcont hd he htime).congr_deriv
  change (-(1/u.p t+1/u.n t))⁻¹ = -(u.p t*u.n t)/(u.p t+u.n t)
  have := hn.1
  field_simp
  ring

theorem height_d (ht : t ∈ Ioo 0 r) : HasDerivAt u.x (-u.sum t*(1-u.z t^2)/4) t := by
  have h := Ioo_subset_Ioc_self ht
  have hp := u.positive h
  apply (u.xd ht).congr_deriv
  rw [(u.factors h).1,(u.factors h).2]
  field_simp
  ring

theorem loss_d (ht : t ∈ Ioo 0 r) : HasDerivAt u.loss (u.loss t*((1-u.z t^2)/(2*u.z t))) t := by
  have h := Ioo_subset_Ioc_self ht
  have hz := (u.bounds h).1
  apply ((u.v.loss_deriv (u.inside ht)).comp t (u.height_d ht)).congr_deriv
  change -u.sum t*(-u.sum t*(1-u.z t^2)/4) = _
  rw [u.loss_eq h]; field_simp; ring

theorem zd (ht : t ∈ Ioo 0 r) : HasDerivAt u.z ((1-u.z t^2)/2-2*u.z t*(u.force t/u.sum t)) t := by
  have h := Ioo_subset_Ioc_self ht
  have hn := (u.speeds h).1
  have hp := hn.trans (u.speeds h).2
  have hs := u.positive h
  have ha := (u.v.p.speed_deriv (u.inside ht)).comp t (u.xd ht)
  have hb := (u.v.n.speed_deriv (u.inside ht)).comp t (u.xd ht)
  refine ((ha.sub hb).fun_div (ha.add hb) hs.ne').congr_deriv ?_
  let A := (-1*u.p t-u.force t)/u.p t*(-(u.p t*u.n t)/u.sum t)
  let B := (1*u.n t-u.force t)/u.n t*(-(u.p t*u.n t)/u.sum t)
  change ((A-B)*u.sum t - (u.p t-u.n t)*(A+B))/(u.sum t)^2 = _
  unfold A B z
  field_simp
  unfold sum
  ring

def lratio (t : ℝ) := Real.log (u.p t) - Real.log (u.n t)

theorem lrc : ContinuousOn u.lratio (Ioc 0 r) :=
  (u.pc.log (fun _ ht => ((u.speeds ht).1.trans (u.speeds ht).2).ne')).sub
    (u.nc.log (fun _ ht => (u.speeds ht).1.ne'))

theorem lrd (ht : t ∈ Ioo 0 r) :
    HasDerivAt u.lratio (1-u.force t*((u.p t-u.n t)/(u.p t*u.n t))) t := by
  have h := Ioo_subset_Ioc_self ht
  have hn := (u.speeds h).1
  have hp := hn.trans (u.speeds h).2
  have hs := u.positive h
  have ha := (u.v.p.speed_deriv (u.inside ht)).comp t (u.xd ht)
  have hb := (u.v.n.speed_deriv (u.inside ht)).comp t (u.xd ht)
  refine ((ha.log hp.ne').sub (hb.log hn.ne')).congr_deriv ?_
  change (-1*u.p t-u.force t)/u.p t*(-(u.p t*u.n t)/u.sum t)/u.p t -
      (1*u.n t-u.force t)/u.n t*(-(u.p t*u.n t)/u.sum t)/u.n t = _
  field_simp
  unfold sum
  ring

variable (e i : TimedFlight r)

structure Pair : Prop where
  p : e.p r = i.p r
  n : e.n r = i.n r
  endsign : ∀ᶠ t in 𝓝[<] r, e.force t < 0 ∧ 0 < i.force t

structure Last (t : ℝ) : Prop where
  ht : t ∈ Ioo 0 r
  matchZ : e.z t = i.z t
  after : ∀ s ∈ Ioo t r, e.z s < i.z s

variable {e i}

theorem z_lt (ht : t ∈ Ioc 0 r) (h : e.lratio t < i.lratio t) : e.z t < i.z t := by
  obtain ⟨hn,hp⟩ := e.speeds ht
  obtain ⟨hm,hq⟩ := i.speeds ht
  unfold lratio at h
  rw [←Real.log_div (hn.trans hp).ne' hn.ne',←Real.log_div (hm.trans hq).ne' hm.ne'] at h
  have hw := (Real.log_lt_log_iff (div_pos (hn.trans hp) hn) (div_pos (hm.trans hq) hm)).mp h
  rw [div_lt_div_iff₀ hn hm] at hw
  apply (div_lt_div_iff₀ (e.positive ht) (i.positive ht)).mpr
  unfold sum
  linarith only [hw]

theorem Pair.terminal (h : Pair e i) (hr : 0 < r) : ∀ᶠ t in 𝓝[<] r, e.z t < i.z t := by
  obtain ⟨u,hu,h₀⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp h.endsign
  have ha := max_lt hu hr
  filter_upwards [Ioo_mem_nhdsLT ha] with t ht
  have hpos := (le_max_right _ _).trans_lt ht.1
  have hsub : Icc t r ⊆ Ioc 0 r := fun _ hx => ⟨hpos.trans_le hx.1,hx.2⟩
  have hs := rises ht.2 ((e.lrc.sub i.lrc).mono hsub) (by
    intro x hx
    change 0 < deriv (e.lratio-i.lratio) x
    have ht' : x ∈ Ioo 0 r := ⟨hpos.trans hx.1,hx.2⟩
    have h₁ := h₀ ⟨(le_max_left _ _).trans_lt (ht.1.trans hx.1),hx.2⟩
    have h₂ (v : TimedFlight r) : 0 < (v.p x-v.n x)/(v.p x*v.n x) := by
      obtain ⟨hn,hp⟩ := v.speeds (Ioo_subset_Ioc_self ht')
      exact div_pos (sub_pos.mpr hp) (mul_pos (hn.trans hp) hn)
    rw [((e.lrd ht').sub (i.lrd ht')).deriv]
    linarith only [mul_neg_of_neg_of_pos h₁.1 (h₂ e),mul_pos h₁.2 (h₂ i)])
  have he : e.lratio r = i.lratio r := by unfold lratio; rw [h.p,h.n]
  apply z_lt ⟨hpos,ht.2.le⟩
  change e.lratio t-i.lratio t < e.lratio r-i.lratio r at hs
  linarith only [he,hs]

theorem Pair.last (h : Pair e i) (ht : t ∈ Ioo 0 r) (hz : i.z t ≤ e.z t) :
    ∃ s, Last e i s := by
  obtain ⟨u,hu,h₀⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (h.terminal (ht.1.trans ht.2))
  obtain ⟨w,hw,hwr⟩ := exists_between (max_lt ht.2 hu)
  have ht' := (le_max_left _ _).trans_lt hw
  have hu' := (le_max_right _ _).trans_lt hw
  have hsub : Icc t w ⊆ Ioc 0 r := fun _ h => ⟨ht.1.trans_le h.1,h.2.trans hwr.le⟩
  let K := {s ∈ Icc t w | i.z s ≤ e.z s}
  have hc : IsCompact K := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_le (i.zc.mono hsub) (e.zc.mono hsub)) (fun _ h => h.1)
  obtain ⟨s,hs,hmax⟩ := hc.exists_isMaxOn ⟨t,⟨le_rfl,ht'.le⟩,hz⟩ continuous_id.continuousOn
  have hsr := hs.1.2.trans_lt hwr
  have hpos := ht.1.trans_le hs.1.1
  have hafter (y : ℝ) (hy : y ∈ Ioo s r) : e.z y < i.z y := by
    rcases le_or_gt y w with hh | hh
    · by_contra! hn
      exact hy.1.not_ge (hmax ⟨⟨hs.1.1.trans hy.1.le,hh⟩,hn⟩)
    exact h₀ ⟨hu'.trans hh,hy.2⟩
  have hm : s ∈ closure (Ioo s r) := by rw [closure_Ioo hsr.ne]; exact left_mem_Icc.mpr hsr.le
  have hinc : closure (Ioo s r) ⊆ Ioc 0 r := by
    rw [closure_Ioo hsr.ne]
    exact fun _ h => ⟨hpos.trans_le h.1,h.2⟩
  exact ⟨s,⟨hpos,hsr⟩,le_antisymm (le_on_closure (fun t ht => (hafter t ht).le)
    (e.zc.mono hinc) (i.zc.mono hinc) hm) hs.2,hafter⟩

def ratio (e i : TimedFlight r) (t : ℝ) := e.sum t / i.sum t

namespace Last
variable (h : Last e i t)
include h

theorem pos : 0 < e.ratio i t := div_pos (e.positive (Ioo_subset_Ioc_self h.ht))
  (i.positive (Ioo_subset_Ioc_self h.ht))

theorem equal_sum : e.ratio i t * i.sum t = e.sum t :=
  div_mul_cancel₀ _ (i.positive (Ioo_subset_Ioc_self h.ht)).ne'

theorem speeds : e.p t = e.ratio i t*i.p t ∧ e.n t = e.ratio i t*i.n t := by
  have ht := Ioo_subset_Ioc_self h.ht
  rw [(e.factors ht).1,(e.factors ht).2,(i.factors ht).1,(i.factors ht).2,h.matchZ,←h.equal_sum]
  constructor <;> ring

theorem force : e.ratio i t * i.force t ≤ e.force t := by
  have he : deriv (e.z-i.z) t ≤ 0 := by
    by_contra! hd
    have hs := eventually_nhdsWithin_sign_eq_of_deriv_pos hd (sub_eq_zero.mpr h.matchZ)
    obtain ⟨s,hs',hv⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT h.ht.2)
      (hs.filter_mono nhdsWithin_le_nhds)).exists
    have hp := sign_eq_one_iff.mp (hv.trans (sign_pos (sub_pos.mpr hs'.1)))
    exact (h.after s hs').not_gt (sub_pos.mp hp)
  rw [((e.zd h.ht).sub (i.zd h.ht)).deriv,h.matchZ] at he
  have ht := Ioo_subset_Ioc_self h.ht
  have hu : i.force t/i.sum t ≤ e.force t/e.sum t := by
    apply le_of_mul_le_mul_left _ (i.bounds ht).1
    linarith only [he]
  rw [div_le_div_iff₀ (i.positive ht) (e.positive ht)] at hu
  unfold ratio
  rw [div_mul_eq_mul_div,div_le_iff₀ (i.positive ht)]
  linarith only [hu]

theorem loss_inc : StrictMonoOn (fun s => e.loss s/i.loss s) (Icc t r) := by
  have hsub : Icc t r ⊆ Ioc 0 r := fun _ hs => ⟨h.ht.1.trans_le hs.1,hs.2⟩
  have hc (u : TimedFlight r) : ContinuousOn u.loss (Icc t r) :=
    (u.v.loss_cont.comp u.cont u.closed).mono hsub
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) ((hc e).div (hc i) (fun s hs => (i.lp (hsub hs)).ne'))
  rw [interior_Icc]
  intro s hs
  have hu : s ∈ Ioo 0 r := ⟨h.ht.1.trans hs.1,hs.2⟩
  have hv := Ioo_subset_Ioc_self hu
  have hi := i.lp hv
  have he := e.lp hv
  have hz := h.after s hs
  have he' := (e.bounds hv).1
  have hi' := i.bounds hv
  have hw : (1-i.z s^2)/(2*i.z s) < (1-e.z s^2)/(2*e.z s) := by
    have hpos := hi'.1
    have hnon := sub_pos.mpr (pow_lt_one₀ he'.le (e.bounds hv).2 (by decide : 2 ≠ 0))
    gcongr
  change 0 < deriv (fun s => e.loss s/i.loss s) s
  rw [((e.loss_d hu).fun_div (i.loss_d hu) hi.ne').deriv]
  apply div_pos _ (sq_pos_of_pos hi)
  linarith only [mul_lt_mul_of_pos_left hw (mul_pos he hi)]

theorem loss_normal : e.loss t / i.loss t = (e.ratio i t)^2 := by
  have ht := Ioo_subset_Ioc_self h.ht
  rw [div_eq_iff (i.lp ht).ne',e.loss_eq ht,i.loss_eq ht,h.matchZ,←h.equal_sum]
  ring

theorem small (b : Pair e i) : e.ratio i t < 1 := by
  have hr : r ∈ Ioc 0 r := ⟨h.ht.1.trans h.ht.2,le_rfl⟩
  have he : e.loss r = i.loss r := by
    change e.p r^2/2-e.n r^2/2=i.p r^2/2-i.n r^2/2
    rw [b.p,b.n]
  have ht := h.loss_inc (left_mem_Icc.mpr h.ht.2.le) (right_mem_Icc.mpr h.ht.2.le) h.ht.2
  change e.loss t/i.loss t < e.loss r/i.loss r at ht
  rw [h.loss_normal,he,div_self (i.lp hr).ne'] at ht
  nlinarith only [ht]

theorem sum_later {s : ℝ} (hs : s ∈ Ioo t r) : e.ratio i t * i.sum s < e.sum s := by
  have hu : s ∈ Ioc 0 r := ⟨h.ht.1.trans hs.1,hs.2.le⟩
  have ht := h.loss_inc (left_mem_Icc.mpr h.ht.2.le) (Ioo_subset_Icc_self hs) hs.1
  change e.loss t/i.loss t < e.loss s/i.loss s at ht
  rw [h.loss_normal,lt_div_iff₀ (i.lp hu),e.loss_eq hu,i.loss_eq hu] at ht
  have he : (e.ratio i t * i.sum s)^2 < e.sum s^2 := by
    apply lt_of_mul_lt_mul_right _ (i.bounds hu).1.le
    linarith only [ht,mul_lt_mul_of_pos_left (h.after s hs) (sq_pos_of_pos (e.positive hu))]
  exact (sq_lt_sq₀ (mul_pos h.pos (i.positive hu)).le (e.positive hu).le).mp he

theorem height_anti : StrictAntiOn (fun s => e.x s - e.ratio i t*i.x s) (Icc t r) := by
  have hsub : Icc t r ⊆ Ioc 0 r := fun _ hs => ⟨h.ht.1.trans_le hs.1,hs.2⟩
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    ((e.cont.sub (continuousOn_const.mul i.cont)).mono hsub)
  rw [interior_Icc]
  intro s hs
  have hu : s ∈ Ioo 0 r := ⟨h.ht.1.trans hs.1,hs.2⟩
  have hv := Ioo_subset_Ioc_self hu
  have hh := h.sum_later hs
  have he := (e.bounds hv).1
  have hi := i.bounds hv
  have hpos := sub_pos.mpr (pow_lt_one₀ hi.1.le hi.2 (by decide : 2 ≠ 0))
  have hz : e.z s^2 < i.z s^2 := (sq_lt_sq₀ he.le hi.1.le).mpr (h.after s hs)
  have hd := (e.height_d hu).sub ((i.height_d hu).const_mul (e.ratio i t))
  change HasDerivAt (fun s => e.x s-e.ratio i t*i.x s) _ s at hd
  change deriv (fun s => e.x s-e.ratio i t*i.x s) s < 0
  rw [hd.deriv]
  linarith only [mul_lt_mul_of_pos_left hz (e.positive hv),mul_lt_mul_of_pos_right hh hpos]

theorem height : e.ratio i t * i.x t < e.x t := by
  have he := h.height_anti (left_mem_Icc.mpr h.ht.2.le) (right_mem_Icc.mpr h.ht.2.le) h.ht.2
  change e.x r - e.ratio i t*i.x r < e.x t-e.ratio i t*i.x t at he
  rw [e.endpoint,i.endpoint,mul_zero,sub_self,sub_pos] at he
  exact he

end Last

end TimedFlight
end
end FourCycles.Excursion
