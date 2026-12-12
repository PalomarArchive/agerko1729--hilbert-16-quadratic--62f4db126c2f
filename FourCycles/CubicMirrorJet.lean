module

public import FourCycles.CubicMirrorShort

@[expose] public section

/-!
# Fourth-order coefficients in squared time

The first nonzero coefficient of the reflected rate difference
is recovered from scalar response measurements and two moments
of a single section polynomial. This uses Taylor's formula only
on the given excursion, without a joint analytic choice of fits.
-/

noncomputable section
namespace FourCycles.Cubic.Short

open Set Filter Closure
open scoped Topology ContDiff

/-- A quadratic expansion in squared elapsed time. -/
def Jet (f : ℝ → ℝ) (a b c : ℝ) : Prop :=
  ∃ R : ℝ → ℝ, Tendsto R clock (𝓝 c) ∧ ∀ᶠ t in clock, f t = a+sq t*(b+sq t*R t)

namespace Jet
variable {f g : ℝ → ℝ} {a b c A B C : ℝ}

theorem eq (h : Jet f a b c) (hf : g =ᶠ[clock] f) (ha : a = A) (hb : b = B) (hc : c = C) : Jet g A B C := by
  subst A; subst B; subst C
  obtain ⟨r,hr,h⟩ := h
  exact ⟨r,hr,hf.and h |>.mono (fun _ h => h.1.trans h.2)⟩

theorem const (a : ℝ) : Jet (fun _ => a) a 0 0 :=
  ⟨fun _ => 0,tendsto_const_nhds, .of_forall (by intro t; ring)⟩

theorem square : Jet sq 0 1 0 :=
  ⟨fun _ => 0,tendsto_const_nhds, .of_forall (by intro t; ring)⟩

theorem lim (h : Jet f a b c) : Tendsto f clock (𝓝 a) := by
  obtain ⟨r,hr,h⟩ := h
  simpa using ((time2.mul ((time2.mul hr).const_add b)).const_add a).congr' (h.mono fun _ h => h.symm)

theorem one (h : Jet f 0 b c) : Tendsto (fun t => f t/sq t) clock (𝓝 b) := by
  obtain ⟨r,hr,h⟩ := h
  have hi := (time2.mul hr).const_add b
  rw [zero_mul,add_zero] at hi
  apply hi.congr'
  filter_upwards [pos,h] with t ht he
  rw [he,zero_add,mul_div_cancel_left₀ _ (sq_pos_of_pos ht).ne']

theorem two (h : Jet f 0 0 c) : Tendsto (fun t => f t/(sq t)^2) clock (𝓝 c) := by
  obtain ⟨r,hr,h⟩ := h
  apply hr.congr'
  filter_upwards [pos,h] with t ht he
  rw [he]
  unfold sq; field_simp; ring

theorem add (h : Jet f a b c) (k : Jet g A B C) :
    Jet (fun t => f t+g t) (a+A) (b+B) (c+C) := by
  obtain ⟨r,hr,h⟩ := h
  obtain ⟨s,hs,k⟩ := k
  refine ⟨_,hr.add hs,?_⟩
  filter_upwards [h,k] with t ht kt
  rw [ht,kt]; ring

theorem sub (h : Jet f a b c) (k : Jet g A B C) :
    Jet (fun t => f t-g t) (a-A) (b-B) (c-C) := by
  obtain ⟨r,hr,h⟩ := h
  obtain ⟨s,hs,k⟩ := k
  refine ⟨_,hr.sub hs,?_⟩
  filter_upwards [h,k] with t ht kt
  rw [ht,kt]; ring

theorem mul (h : Jet f a b c) (k : Jet g A B C) :
    Jet (fun t => f t*g t) (a*A) (a*B+b*A) (a*C+b*B+c*A) := by
  have hlim := h.lim
  obtain ⟨r,hr,h⟩ := h
  obtain ⟨s,hs,k⟩ := k
  have hi := ((hlim.mul hs).add (((time2.mul hr).const_add b).mul_const B)).add (hr.mul_const A)
  rw [zero_mul,add_zero] at hi
  refine ⟨_,hi,?_⟩
  filter_upwards [h,k] with t ht kt
  rw [ht,kt]; ring

theorem div (h : Jet f a b c) (k : Jet g A B C) (hA : A ≠ 0) :
    Jet (fun t => f t/g t) (a/A) ((b-a/A*B)/A) ((c-a/A*C-(b-a/A*B)/A*B)/A) := by
  have hlim := k.lim
  obtain ⟨r,hr,h⟩ := h
  obtain ⟨s,hs,k⟩ := k
  have hi := ((hr.sub (hs.const_mul (a/A))).sub
    (((time2.mul hs).const_add B).const_mul ((b-a/A*B)/A))).div hlim hA
  rw [zero_mul,add_zero] at hi
  refine ⟨_,hi,?_⟩
  filter_upwards [h,k,hlim.eventually (eventually_ne_nhds hA)] with t ht kt hu
  simp only [Pi.div_apply]
  field_simp
  rw [ht,kt]; ring

theorem down (h : Jet f a b c) (d : ℝ) : Jet (fun t => d+sq t*f t) d a b :=
  ((const d).add (square.mul h)).eq .rfl (by ring) (by ring) (by ring)
end Jet

private theorem exponential8 (a : ℝ) : ∃ h, Tendsto h clock (𝓝 0) ∧ ∀ᶠ t in clock,
    Real.exp (a*t) = 1+a*t+(a*t)^2/2+(a*t)^3/6+(a*t)^4/24+(a*t)^5/120+(a*t)^6/720+(a*t)^7/5040+t^7*h t := by
  let F := fun t : ℝ => Real.exp (a*t)
  have hd (t : ℝ) : HasDerivAt F (a*F t) t :=
    (((hasDerivAt_id' t).const_mul a).exp).congr_deriv (by unfold F; ring)
  have hu (n : ℕ) : iteratedDeriv n F = fun t => a^n*F t := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iteratedDeriv_succ,ih]
      funext t
      rw [((hd t).const_mul (a^n)).deriv]
      ring
  have hv (n : ℕ) : iteratedDeriv n F 0 = a^n := by rw [hu]; simp [F]
  have ha : AnalyticAt ℝ F 0 := by unfold F; fun_prop
  obtain ⟨h,hh,he⟩ := ha.exists_eventuallyEq_sum_add_pow_mul 8
  have hi := time.mul (hh.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  rw [zero_mul] at hi
  refine ⟨_,hi,?_⟩
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with t ht
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,smul_eq_mul,hv] at ht
  change F t = _
  rw [ht]
  norm_num
  ring


theorem exp_jet : Jet g (1/8) (1/384) (1/46080) ∧ Jet f (1/48) (1/3840) (1/645120) := by
  obtain ⟨u,hu,he⟩ := exponential8 (1/2)
  obtain ⟨v,hv,hm⟩ := exponential8 (-1/2)
  have h := ((time.mul (hu.add hv)).div_const 2).const_add (1/46080)
  have k := ((hu.sub hv).div_const 2).const_add (1/645120)
  simp only [sub_self,zero_div,zero_mul,add_zero] at h k
  refine ⟨⟨_,h,?_⟩,⟨_,k,?_⟩⟩
  all_goals
    filter_upwards [pos,he,hm] with t ht he hm
    simp only [g,f,P,R,Motion.E,Motion.M,sq]
    rw [show t/2 = 1/2*t by ring,show -t/2 = -1/2*t by ring,he,hm]
    field_simp; ring


def p₂ (u e : ℝ) := u^2/5040-u/3780-e/3360+1/15120
def p₃ (u e n : ℝ) := Quarter.Taylor.Motion.Ztop (u,e)+n/96768
def q₂ (u e : ℝ) := u^2/378-13*u/5670+e/630+277/544320
def q₃ (u e n : ℝ) := Quarter.Taylor.Motion.Ttop (u,e)-n/30240
def rate (w : ℝ → ℝ) (t : ℝ) := (deriv w t-1/6)/sq t

structure Flight (z T G : ℝ → ℝ) (u e n : ℝ) : Prop where
  turn : Turn z T G (leading u)
  asymmetry : Jet (a z) (leading u) (p₂ u e) (p₃ u e n)
  duration : Jet (l T) (L (leading u)) (q₂ u e) (q₃ u e n)
  speed : Jet (rate z) (3*leading u) (5*p₂ u e) (7*p₃ u e n)

variable {z T G : ℝ → ℝ} {u e n : ℝ}

private theorem rate_of_expansion {R : ℝ → ℝ} {a b c : ℝ}
    (hR : ContDiffAt ℝ ω R 0) (hg : R 0 = c)
    (hz : ∀ᶠ t in clock, z t = t/6+t^3*a+t^5*b+t^7*R t) :
    Jet (rate z) (3*a) (5*b) (7*c) := by
  have hd : ContDiffAt ℝ 1 (deriv R) 0 := hR.derivWithin le_top
  have hl := ((hR.continuousAt.tendsto.const_mul 7).mono_left nhdsWithin_le_nhds).add
    (time.mul (hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
  rw [hg,zero_mul,add_zero] at hl
  refine ⟨_,hl,?_⟩
  have he := (eventually_nhdsWithin_iff.mp hz).eventually_nhds
  have hf : ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ R t :=
    hR.analyticAt.eventually_analyticAt.mono (fun _ h => h.differentiableAt)
  filter_upwards [pos,he.filter_mono nhdsWithin_le_nhds,hf.filter_mono nhdsWithin_le_nhds] with t ht he hf
  have heq : z =ᶠ[𝓝 t] fun t => t/6+t^3*a+t^5*b+t^7*R t :=
    (he.and (lt_mem_nhds ht)).mono fun _ h => h.1 h.2
  have hx := hasDerivAt_id' t
  have hp := (((hx.div_const 6).fun_add ((hx.pow 3).mul_const a)).fun_add
    ((hx.pow 5).mul_const b)).fun_add ((hx.pow 7).fun_mul hf.hasDerivAt)
  unfold rate sq
  simp only [Pi.pow_apply] at hp
  rw [heq.deriv_eq,hp.deriv]
  norm_num
  field_simp; ring

theorem flight (m : Quarter.Taylor.Motion) (hz : m.z.f =ᶠ[clock] z)
    (hT : m.T.f =ᶠ[clock] T) (hG : m.G.f =ᶠ[clock] G) : Flight z T G m.slope m.bend m.third := by
  obtain ⟨R,hR,h₀,hr⟩ := m.remainder m.z_terms
  obtain ⟨Q,hQ,h₁,hq⟩ := m.remainder m.T_terms
  have h₂ : R 0 = p₃ m.slope m.bend m.third := by
    rw [h₀]; unfold p₃ Quarter.Jet.z Quarter.Taylor.Motion.data; dsimp; ring
  have h₃ : Q 0 = q₃ m.slope m.bend m.third := by
    rw [h₁]; unfold q₃ Quarter.Jet.T Quarter.Taylor.Motion.data; dsimp; ring
  have he : ∀ᶠ t in clock, z t = t/6+t^3*leading m.slope+t^5*p₂ m.slope m.bend+t^7*R t := by
    filter_upwards [hz,hr.filter_mono nhdsWithin_le_nhds] with t ht hh
    rw [←ht,hh]
    unfold Quarter.Jet.value Quarter.Jet.shape Quarter.Jet.z Quarter.Taylor.Motion.data p₂ leading
    dsimp; ring
  refine ⟨turn m hz hT hG,⟨R,h₂ ▸ hR.continuousAt.continuousWithinAt,?_⟩,
    ⟨Q,h₃ ▸ hQ.continuousAt.continuousWithinAt,?_⟩,rate_of_expansion hR h₂ he⟩
  · filter_upwards [pos,he] with t ht he
    unfold a x sq
    rw [he]; field_simp; ring
  filter_upwards [pos,hT,hq.filter_mono nhdsWithin_le_nhds] with t ht hp hq
  unfold l sq
  rw [←hp,hq]
  unfold Quarter.Jet.value Quarter.Jet.shape Quarter.Jet.T Quarter.Taylor.Motion.data q₂ L leading
  dsimp; field_simp; ring


def b₀ (u : ℝ) := -(9*u-2)/360
def b₁ (u e : ℝ) := (9*e+162*u^2-27*u-2)/60480
def b₂ (u e n : ℝ) := -(2601*e*u-588*e-45*n+432*u^3+228*u^2+45*u-26)/14515200
def j₀ (u : ℝ) := -(9*u-2)/540
def j₁ (u e : ℝ) := -(-27*e+18*u^2-31*u+6)/30240
def j₂ (u e n : ℝ) := -(-333*e*u+444*e+225*n+144*u^3-644*u^2+415*u-62)/7257600
def h₁ (u : ℝ) := -(48*u-29)/17280
def h₂ (u e : ℝ) := -(-2160*e+96*u^2-2256*u+809)/14515200

theorem p_jet : Jet P 1 (1/8) (1/384) := by
  apply (exp_jet.1.down 1).eq _ rfl rfl rfl
  filter_upwards [pos] with t ht; unfold g sq; field_simp; ring

theorem r_jet : Jet R (1/2) (1/48) (1/3840) := by
  apply (exp_jet.2.down (1/2)).eq _ rfl rfl rfl
  filter_upwards [pos] with t ht; unfold f sq; field_simp; ring

namespace Flight
variable (v : Flight z T G u e n)
include v

theorem X : Jet (x z) (1/6) (leading u) (p₂ u e) := by
  apply (v.asymmetry.down (1/6)).eq _ rfl rfl rfl
  filter_upwards [pos] with t ht; unfold a sq; field_simp; ring

theorem Y : Jet (y z) 1 (-1/36) (-leading u/3) := by
  apply ((Jet.const 1).sub (Jet.square.mul (v.X.mul v.X))).eq _ (by ring) (by ring) (by ring)
  filter_upwards [pos] with t ht; unfold y x sq; field_simp

theorem even : Jet (h z) (-1/24) (h₁ u) (h₂ u e) := by
  have X := v.X
  have X₂ := X.mul X
  have he := (exp_jet.1.add (((Jet.const 3).mul p_jet).mul X₂)).sub
    (r_jet.mul (((Jet.const 3).mul X).add (Jet.square.mul (X₂.mul X))))
  apply he.eq
  · filter_upwards [pos] with t ht
    unfold h H Strip.H Chart.H g P R x sq
    field_simp; ring
  all_goals dsimp -failIfUnchanged only [leading,p₂,h₁,h₂]; ring

theorem symmetric : Jet (fun t => H t (z t)) 1 (-1/24) (h₁ u) := by
  apply (v.even.down 1).eq _ rfl rfl rfl
  filter_upwards [pos] with t ht; unfold h sq; field_simp; ring

theorem odd : Jet (j z) (j₀ u) (j₁ u e) (j₂ u e n) := by
  have X := v.X
  have X₂ := X.mul X
  have he := (((exp_jet.2.sub ((Jet.const 3).mul v.asymmetry)).sub
    (((Jet.const 3).mul exp_jet.1).mul X)).add (((Jet.const 3).mul r_jet).mul X₂)).sub (p_jet.mul (X₂.mul X))
  apply he.eq
  · filter_upwards [pos] with t ht
    unfold j J Strip.K Chart.J f g a P R x sq
    field_simp; ring
  all_goals dsimp only [leading,p₂,p₃,Quarter.Taylor.Motion.Ztop,j₀,j₁,j₂]; ring

theorem first : Jet (b z T) (b₀ u) (b₁ u e) (b₂ u e n) := by
  have X := v.X
  have Y := v.Y
  have X₂ := X.mul X
  have Y₂ := Y.mul Y
  have hv := (v.duration.mul (Y₂.mul Y)).sub
    (((Jet.const (2/3)).mul X₂).mul (((Jet.const 1).add Y).add Y₂))
  have hw := ((((X.add (Jet.const (1/6))).mul v.asymmetry).add (X.mul v.odd)).add (X₂.mul v.even))
  have hd := ((Jet.const 16).mul X).mul Y
  have he := (hv.sub ((Jet.const 24).mul hw)).div hd (by norm_num)
  apply he.eq
  · filter_upwards [pos,X.lim.eventually (eventually_ne_nhds (by norm_num : (1:ℝ)/6 ≠ 0)),
      Y.lim.eventually (eventually_ne_nhds (by norm_num : (1:ℝ) ≠ 0))] with t ht hx hy
    have hu : z t ≠ 0 := by intro hh; exact hx (by simp [x,hh])
    change 1-z t^2 ≠ 0 at hy
    change (T t*(1-z t^2)^3-24*z t*(J t (z t)+z t*H t (z t)))/(16*z t*(1-z t^2))/t^3 = _
    unfold l y j h a x sq
    field_simp; ring
  all_goals
    dsimp only [L,leading,p₂,p₃,q₂,q₃,Quarter.Taylor.Motion.Ztop,Quarter.Taylor.Motion.Ttop,
      j₀,j₁,j₂,h₁,h₂,b₀,b₁,b₂]
    ring
end Flight


/-- Numerators used in comparing the measured asymmetry rate
with the rate at scale A. -/
def W (z : ℝ → ℝ) (t : ℝ) := rate z t+(x z t)^2/6
def weight (z : ℝ → ℝ) (t : ℝ) := 9*x z t*W z t
def numerator (z T : ℝ → ℝ) (t A : ℝ) :=
  weight z t*A-3*sq t*b z T t*W z t+y z t*b z T t
def upper (z T : ℝ → ℝ) (t : ℝ) := numerator z T t (H t (z t))

def w₁ (u e : ℝ) := (-135*e+90*u^2-92*u+16)/90720
def w₂ (u e n : ℝ) := (-2331*e*u+2118*e+1575*n+1008*u^3-2168*u^2+1080*u-144)/21772800
def r₁ (u e : ℝ) := (-225*e+234*u^2-214*u+36)/100800
def r₂ (u e n : ℝ) := (-1353*e*u+934*e+525*n+720*u^3-1312*u^2+616*u-80)/4838400
def k₁ (u e : ℝ) := (-9*e+27*u^2-15*u+2)/4320
def k₂ (u e n : ℝ) := (-6291*e*u+3798*e+1215*n+648*u^3-5679*u^2+3003*u-394)/10886400
def s₁ (u e : ℝ) := -(-9*e+27*u^2-15*u+2)/3780
def s₂ (u e n : ℝ) := (45*e*u-24*e-9*n+27*u^2-15*u+2)/90720
def mass (u : ℝ) := -(9*u-2)/216
def correction (u e : ℝ) := mass u*(8/175)/24+(64/2625)*s₁ u e/(15*(8/175))
def curvature (u e n : ℝ) := (9*n*u-2*n-15*e^2)/12700800

namespace Flight
variable (v : Flight z T G u e n)
include v

theorem adjusted : Jet (W z) (-j₀ u) (w₁ u e) (w₂ u e n) := by
  apply (v.speed.add ((Jet.const (1/6)).mul (v.X.mul v.X))).eq
  · exact .of_forall (by intro t; unfold W; ring)
  all_goals dsimp only [leading,p₂,p₃,Quarter.Taylor.Motion.Ztop,w₁,w₂,j₀]; ring

theorem weighted : Jet (weight z) (-b₀ u) (r₁ u e) (r₂ u e n) := by
  apply (((Jet.const 9).mul v.X).mul v.adjusted).eq .rfl
  all_goals dsimp only [leading,p₂,w₁,w₂,j₀,b₀,r₁,r₂]; ring

theorem reference : Jet (upper z T) 0 (k₁ u e) (k₂ u e n) := by
  have he := ((v.weighted.mul v.symmetric).sub
    ((((Jet.const 3).mul Jet.square).mul v.first).mul v.adjusted)).add (v.Y.mul v.first)
  apply he.eq .rfl
  all_goals dsimp only [leading,h₁,b₀,b₁,b₂,w₁,w₂,j₀,r₁,r₂,k₁,k₂]; ring

theorem balance : Jet (slack z T) 0 (s₁ u e) (s₂ u e n) := by
  apply (((Jet.const 3).mul v.odd).sub ((Jet.const 2).mul v.first)).eq .rfl
  all_goals dsimp only [j₀,j₁,j₂,b₀,b₁,b₂,s₁,s₂]; ring

theorem sum : Jet (total z T) (mass u) (b₁ u e+j₁ u e) (b₂ u e n+j₂ u e n) :=
  (v.first.add v.odd).eq .rfl (by unfold b₀ j₀ mass; ring) rfl rfl

theorem combined : Jet (fun t => weight z t*slack z T t-15*(8/175)*total z T t*upper z T t)
    0 0 (curvature u e n+15*k₁ u e*correction u e) := by
  apply ((v.weighted.mul v.balance).sub (((Jet.const (15*(8/175))).mul v.sum).mul v.reference)).eq .rfl
  all_goals dsimp only [curvature,correction,mass,k₁,k₂,s₁,s₂,r₁,r₂,b₀,b₁,j₁]; ring
end Flight

end FourCycles.Cubic.Short
