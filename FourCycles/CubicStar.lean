module

public import FourCycles.CubicGuide

@[expose] public section

/-!
# The affine response at slope two ninths

It has section asymmetry tanh(t/6). It bounds both the exterior
and every ordinary cubic model at all their earlier sections.
-/

noncomputable section
namespace FourCycles.Cubic.Ordinary

open Set Filter Response.Order ModelFlight
open scoped Topology

namespace Neutral

variable {r t : ℝ}

def S (t : ℝ) := 1/(6*zStar t)
def f (t : ℝ) := Real.exp (t/2)/(1+zStar t)^3

@[simp] theorem z0 : zStar 0 = 0 := by rw [zStar_exp]; norm_num
@[simp] theorem f0 : f 0 = 1 := by unfold f; simp

theorem zd (t : ℝ) : HasDerivAt zStar ((1-zStar t^2)/6) t := by
  have h := ((hasDerivAt_id' t).div_const 3).exp
  have he : zStar = fun u => (Real.exp (u/3)-1)/(Real.exp (u/3)+1) := funext zStar_exp
  rw [he]
  apply ((h.sub_const 1).div (h.add_const 1) (by positivity)).congr_deriv
  dsimp
  field_simp
  ring

theorem fd (t : ℝ) : HasDerivAt f (f t*zStar t/2) t := by
  have hu : 0 < 1+zStar t := by
    rw [zStar_exp]
    have h := Real.exp_pos (t/3)
    field_simp
    linarith
  apply ((((hasDerivAt_id' t).div_const 2).exp).div (((zd t).const_add 1).pow 3)
    (pow_ne_zero _ hu.ne')).congr_deriv
  unfold f
  dsimp
  field_simp
  ring

theorem Td (ht : 0 < t) :
    HasDerivAt TStar (TStar t/(2*zStar t)-Response.B t (zStar t)) t := by
  have hz := (Strip.endpoints ht).1
  have h₁ := sub_pos.mpr (zStar_lt_one t)
  have he : TStar = fun s => 24*zStar s^2*f s := by
    funext s; unfold TStar f; ring
  have hm : Real.exp (-t/2) = f t*(1-zStar t)^3 := by
    have hh := Strip.star_gap t
    unfold Strip.gap Closure.Motion.E Closure.Motion.M at hh
    rw [neg_div] at hh
    unfold f
    field_simp
    linarith only [hh]
  have hp : Real.exp (t/2) = f t*(1+zStar t)^3 := by unfold f; field_simp
  rw [he]
  apply ((((zd t).pow 2).const_mul 24).mul (fd t)).congr_deriv
  dsimp
  rw [Response.B,hm,hp]
  field_simp
  ring

theorem initial : Tendsto (fun t => zStar t/t) (𝓝[>] 0) (𝓝 (1/6)) := by
  have h : Tendsto (fun t => ((1-zStar t^2)/6)/t^0) (𝓝[>] 0) (𝓝 (1/6)) := by
    have hd : ContinuousAt (fun t => (1-zStar t^2)/6) 0 :=
      (continuousAt_const.sub ((zd 0).continuousAt.pow 2)).div_const 6
    simpa using hd.tendsto.mono_left nhdsWithin_le_nhds
  simpa using Response.Order.Affine.power_lim 0 z0 zd h

theorem initial3 : Tendsto (fun t => (zStar t-t/6)/t^3) (𝓝[>] 0) (𝓝 (-1/648)) := by
  have h (t : ℝ) : HasDerivAt (fun s => zStar s-s/6) (-zStar t^2/6) t :=
    ((zd t).sub ((hasDerivAt_id' t).div_const 6)).congr_deriv (by ring)
  have hh : Tendsto (fun t => (-zStar t^2/6)/t^2) (𝓝[>] 0) (𝓝 (-1/216)) := by
    convert! (initial.pow 2).neg.div_const 6 using 1
    · funext t; ring
    norm_num
  convert! Response.Order.Affine.power_lim 2 (by simp) h hh using 1; norm_num

theorem Slim : Tendsto (fun t => S t - 1/t) (𝓝[>] 0) (𝓝 0) := by
  have hi : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h := ((initial3.neg.mul hi).div initial (by norm_num))
  simp only [mul_zero, zero_div] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  have hz := (Strip.endpoints hp).1
  unfold S
  dsimp
  field_simp
  ring

theorem Tlim : Tendsto (fun t => (TStar t-2/3*t^2)/t^3) (𝓝[>] 0) (𝓝 0) := by
  have hf : Tendsto f (𝓝[>] 0) (𝓝 1) := by
    simpa only [f0] using (fd 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hz : Tendsto zStar (𝓝[>] 0) (𝓝 0) := by
    simpa only [z0] using (zd 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hi : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h₁ : Tendsto (fun t => (f t*zStar t/2)/t^0) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hf.mul hz).div_const 2
  have h₂ : Tendsto (fun t => (f t-1)/t) (𝓝[>] 0) (𝓝 0) := by
    simpa using Response.Order.Affine.power_lim 0 (by simp) (fun t => (fd t).sub_const 1) h₁
  have h := ((((initial3.const_mul 24).mul (hz.add (hi.div_const 6))).mul hf).add (h₂.const_mul (2/3)))
  simp only [zero_div,add_zero,mul_zero,zero_mul] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  have hz := (Strip.endpoints hp).1
  unfold TStar f
  field_simp
  ring

def varying (r : ℝ) : Varying r where
  z := zStar
  σ := S
  input := fun _ => 2/9
  zmem _ ht := ⟨(Strip.endpoints ht.1).1,zStar_lt_one _⟩
  zcont := Strip.star_cont.continuousOn
  zd := by
    intro t ht
    have h := (Strip.endpoints ht.1).1
    apply (zd t).congr_deriv
    unfold S
    field_simp
    ring
  σd := by
    intro t ht
    have h := (Strip.endpoints ht.1).1
    apply ((hasDerivAt_const t 1).div ((zd t).const_mul 6) (by positivity)).congr_deriv
    unfold S
    field_simp
    ring
  zlim := initial
  σlim := Slim
  T := TStar
  Tcont := fun _ ht => (Td ht.1).continuousAt.continuousWithinAt
  Td := fun _ ht => Td ht.1
  Tlim := Tlim
  zexp := by
    let w := fun t => (zStar t-t/6)/t^3
    have hc : ContinuousOn w (Ioc 0 r) :=
      (Strip.star_cont.continuousOn.sub (continuousOn_id.div_const 6)).div
        (continuousOn_id.pow 3) (fun _ ht => pow_ne_zero _ ht.1.ne')
    refine ⟨_,extend hc initial3,?_⟩
    intro t ht
    rw [Function.update_of_ne ht.1.ne']
    unfold w
    field_simp [ht.1.ne']
    ring

theorem above (p : Varying r) (h : ∀ t ∈ Ioo 0 r, p.input t < 2/9)
    (ht : t ∈ Ioc 0 r) : p.z t < zStar t ∧ TStar t < p.T t := by
  have hz (s : ℝ) (hs : s ∈ Ioc 0 r) : p.z s < zStar s :=
    p.toCurve.strict_forward (varying r).toCurve le_rfl hs (by simp)
      (fun t ht => h t ⟨ht.1,ht.2.trans_le hs.2⟩)
  have hl : p.low := fun _ ht => (h _ ht).le.trans (by norm_num)
  obtain ⟨x,hx,hx'⟩ := exists_between ht.1
  exact ⟨hz _ ht,((hl.barrier p).compare p (varying r) ht
    (fun s hs => (hz s ⟨hs.1,hs.2.le.trans ht.2⟩).le)).2
      ⟨x,⟨hx,hx'⟩,hz x ⟨hx,hx'.le.trans ht.2⟩⟩⟩

end Neutral

variable {r t γ : ℝ} {p : Profile r}

theorem Exterior.above (e : Exterior p.toWave γ) (ht : t ∈ Ioc 0 r) :
    p.z t < zStar t ∧ TStar t < p.T t :=
  Neutral.above p.toVarying (fun _ ht => (e.input ht).trans_le e.cap) ht

end FourCycles.Cubic.Ordinary
