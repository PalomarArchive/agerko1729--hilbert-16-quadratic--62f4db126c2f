module

public import FourCycles.JacobiDuration

@[expose] public section

/-!
# The force and height bounds at a low interior cut

The section normalization in the lower chart contributes the
same factor `p.S a.scale` to all heights and speeds. Keeping
this factor in the comparison preserves the actual duration.
-/

noncomputable section
namespace FourCycles.Jacobi
open Set Filter
open scoped Topology

namespace Angular
variable (a : Angular) {z z' : ℝ}

def majorant (p : DoubleParams) (z : ℝ) := -a.m*a.K₁ p z/((1+a.H)*x z)

theorem x_range (hz : 0 < z) : x z ∈ Ioo (0:ℝ) 1 :=
  ⟨div_pos hz (by linarith),(div_lt_one (by linarith)).mpr (by linarith)⟩

theorem x_mono (hz : 0 < z) (h : z ≤ z') : x z ≤ x z' := by
  unfold x
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith only [h]

theorem x_deriv (hz : 0 < z) : HasDerivAt x (1/(1+z)^2) z := by
  have he := hasDerivAt_id' z
  apply (he.div (he.const_add 1) (by linarith)).congr_deriv
  ring

theorem y_eq (hs : a.σ = 1) : a.y z = a.scale*x z := by unfold y x; rw [hs,add_comm z]; ring

end Angular

namespace ExtraCut
variable {a : Angular} {p : DoubleParams} (g : ExtraCut a) (f : Frame a p) {z Z : ℝ}
include g f

theorem K (hz : a.j < z) :
    a.m*a.K₁ p z = p.S a.scale*(1/Angular.x z)^(1+a.D) := by
  have he : p.k = -(1+a.D) := by rw [DoubleParams.k,f.q,Angular.Q,g.side,g.H]; ring
  have hp := (Angular.x_range (a.jPos.trans hz)).1
  rw [Angular.K₁,mul_div_cancel₀ _ a.mPos.ne',a.y_eq g.side]
  unfold DoubleParams.S
  rw [Real.mul_rpow a.scale_pos.le hp.le,he,one_div,Real.inv_rpow hp.le,Real.rpow_neg hp.le]

theorem reference_deriv (hz : a.j < z) :
    HasDerivAt (a.majorant p) (a.m*a.K₁ p z/z^2) z := by
  have he := a.jPos.trans hz
  have hx := (Angular.x_range he).1
  have hp := a.hPos
  have hh := (f.dK hz).const_mul (-a.m)
  apply (hh.div ((Angular.x_deriv he).const_mul (1+a.H))
    (show (1+a.H)*Angular.x z ≠ 0 by positivity)).congr_deriv
  rw [g.side]
  unfold Angular.x
  field_simp
  ring

theorem height_bound (hz : a.j < z) (he : z ≤ Z) :
    (2+a.D)*(a.Φ p Z-a.Φ p z) ≤ p.S a.scale*(1/Angular.x z)^(2+a.D) := by
  have hd (y : ℝ) (hy : y ∈ Icc z Z) := (g.reference_deriv f (hz.trans_le hy.1)).sub (f.dΦ (hz.trans_le hy.1))
  have hm : MonotoneOn (a.majorant p - a.Φ p) (Icc z Z) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun _ hy => (hd _ hy).continuousAt.continuousWithinAt)
    · exact fun _ hy => (hd _ (interior_subset hy)).differentiableAt.differentiableWithinAt
    intro y hy
    have hi := interior_subset hy
    have hh := hz.trans_le hi.1
    have ht := a.jPos.trans hh
    have hk := a.Kpos p hh
    rw [(hd _ hi).deriv,Angular.L,g.side,g.m]
    have hj := a.jPos
    field_simp
    have he : 0 ≤ (1+a.j)*y*(y+1)-(y-a.j) := by
      linarith only [hj,sq_nonneg y,mul_pos hj ht,mul_nonneg hj.le (sq_nonneg y)]
    linarith only [mul_nonneg hk.le he]
  have ha := hm (left_mem_Icc.mpr he) (right_mem_Icc.mpr he) he
  have hpos := a.hPos
  have hZ := hz.trans_le he
  have h₁ : a.majorant p Z ≤ 0 :=
    (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos a.mPos) (a.Kpos p hZ))
      (mul_pos (by positivity) (Angular.x_range (a.jPos.trans hZ)).1)).le
  have h₂ : a.Φ p Z-a.Φ p z ≤ -a.majorant p z := by
    simp only [Pi.sub_apply] at ha
    linarith only [ha,h₁]
  have hx := (Angular.x_range (a.jPos.trans hz)).1
  have hu : 0 < 2+a.D := by linarith only [g.D]
  refine (mul_le_mul_of_nonneg_left h₂ hu.le).trans_eq ?_
  rw [Angular.majorant,g.H,neg_mul,g.K f hz,
    show 2+a.D=1+a.D+1 by ring,Real.rpow_add (one_div_pos.mpr hx) (1+a.D) 1,Real.rpow_one]
  have hp := g.D
  field_simp
  ring

end ExtraCut

namespace Band
variable {a : Angular} {p : DoubleParams} {s : Response.Side p.chart} {B : ℝ}
  (q : Band a s (-1) B) {y : ℝ}

theorem height_eq (hy : y ∈ Ioo 0 (q.ω B)) : y = a.Φ p (q.z y)+a.σ*p.F a.middle := by
  have he := q.rev.right _ (Ioo_subset_Icc_self hy)
  change -a.σ*(p.F (a.ordinate (q.w y))-p.F a.middle) = y at he
  rw [←q.wz y,a.y_wZ] at he
  unfold Angular.Φ
  linarith only [he]

end Band

namespace ExtraCut
variable {a : Angular} (g : ExtraCut a)
include g

def b (_ : ExtraCut a) := a.B/(a.m*a.S)
def delta (_ : ExtraCut a) := a.c/(a.H*a.S)

theorem b_bounds : 0 < g.b ∧ g.b < 1 :=
  ⟨div_pos g.reg.cubic (mul_pos a.mPos g.S),(div_lt_one (mul_pos a.mPos g.S)).mpr g.strength⟩

theorem delta_bounds : g.delta < a.c₁ ∧ a.V/a.S < 2*a.j*a.c₁/5 ∧ 1-g.b < a.c₁+a.D*a.j := by
  have hd := g.D
  have hs := g.S
  have hb := g.reg.cubic
  have hp := a.pPos
  have hm := a.mPos
  have hh := a.hPos
  have hj := a.jPos
  have hc := g.reg.c_pos
  have hv := g.reg.pole
  have ha : 0 < g.delta := div_pos hc (mul_pos hh hs)
  have h₁ : g.delta < a.c₁ := by
    unfold delta Angular.c₁
    have ht : a.B < a.H*a.S*a.m := by
      linarith only [g.strength,mul_lt_mul_of_pos_right g.reg.H (mul_pos hm hs)]
    field_simp
    linarith only [mul_lt_mul_of_pos_right ht hc,show 0 < a.H*a.S*a.m*a.V*(a.H+a.m) by positivity]
  have h₂ : a.V/a.S < 2*a.j*g.delta/5 := by
    have hw := g.reg.size
    rw [Angular.ρ,ite_eq_left g.side] at hw
    unfold delta
    field_simp at hw ⊢
    linarith only [hw,mul_lt_mul_of_pos_right (show 5 < a.P by linarith only [g.P,hd]) (mul_pos hh hv)]
  have h₃ : 1-g.b = g.delta+g.b*a.j*(a.D-a.j)/a.H := by
    unfold b delta Angular.c
    field_simp
    rw [g.H,g.m]
    ring
  have hu : g.b*(a.D-a.j) ≤ a.D*a.H := by
    linarith only [mul_lt_mul_of_pos_right g.b_bounds.2 hd,mul_pos g.b_bounds.1 hj,
      mul_lt_mul_of_pos_right g.reg.H hd]
  have hi : g.b*a.j*(a.D-a.j)/a.H ≤ a.D*a.j := by
    rw [div_le_iff₀ hh]
    linarith only [mul_le_mul_of_nonneg_left hu hj.le]
  exact ⟨h₁,by linarith only [h₂,mul_lt_mul_of_pos_right h₁ hj],by linarith only [h₃,h₁,hi]⟩

variable {z Z : ℝ} (hD : a.D < 2/25) (hz : a.j < z) (hl : a.lam z < gamma a.P+16*a.D/a.P^2)
include hD hz hl

theorem penalty (hZ : z ≤ Z) :
    1-g.b+a.V/a.S/(a.m*Angular.x Z-a.j) < 7/5*a.D*Angular.x Z := by
  let x := Angular.x z
  let X := Angular.x Z
  let v := a.cutRatio z
  have hs := g.S
  have hd := g.D
  have hj := a.jPos
  have hp : 0 < x := (Angular.x_range (hj.trans hz)).1
  have hh : x ≤ X := Angular.x_mono (hj.trans hz) hZ
  have hc : a.j = v*x := (div_mul_cancel₀ _ hp.ne').symm
  obtain ⟨hv,hu⟩ := g.ratio hD hz hl
  change v ∈ Ioo (0:ℝ) (3/20) at hv
  change a.c₁/x < 4*a.D*(1-v)/3 at hu
  rw [div_lt_iff₀ hp] at hu
  have hm : x*(1-v) ≤ a.m*X-a.j := by
    rw [g.m]
    linarith only [hh,hc,mul_pos hj (hp.trans_le hh)]
  have hu' : 0 < a.m*X-a.j := (mul_pos hp (by linarith only [hv.2])).trans_le hm
  have ht : a.V/a.S/(a.m*X-a.j) < 8/15*a.j*a.D := by
    rw [div_lt_iff₀ hu']
    linarith only [g.delta_bounds.2.1,mul_lt_mul_of_pos_left hu hj,
      mul_le_mul_of_nonneg_left hm (mul_pos hj hd).le]
  change 1-g.b+a.V/a.S/(a.m*X-a.j) < 7/5*a.D*X
  linarith only [ht,g.delta_bounds.2.2,hu,congrArg (fun y => a.D*y) hc,
    mul_lt_mul_of_pos_right hv.2 (mul_pos hd hp),mul_le_mul_of_nonneg_left hh hd.le,mul_pos hd hp]

theorem T_lower (hZ : z ≤ Z) :
    a.m*a.S*Angular.x Z*(1-7/5*a.D) < a.B*a.T Z := by
  let x := Angular.x Z
  have hj := a.jPos
  have hh := hz.trans_le hZ
  have ht := hj.trans hh
  have hv := sub_pos.mpr hh
  have hm := a.mPos
  have hs := g.S
  have hb := g.reg.cubic
  obtain ⟨hp,hx⟩ := Angular.x_range ht
  have he : a.m*x-a.j = (Z-a.j)/(1+Z) := by
    rw [g.m]; unfold x Angular.x; field_simp; ring
  have hu : 0 < a.m*x-a.j := he.symm ▸ div_pos hv (by linarith)
  have hw : 0 < a.V/a.S/(a.m*x-a.j) := div_pos (div_pos g.reg.pole hs) hu
  have h := g.penalty hD hz hl hZ
  change 1-g.b+a.V/a.S/(a.m*x-a.j) < 7/5*a.D*x at h
  have hi : 0 < x-(1-g.b) := by
    linarith only [h,hw,mul_pos (show 0 < 1-7/5*a.D by linarith only [hD]) (show 0 < x from hp)]
  have hq : a.B*a.T Z = a.m*a.S*((x-(1-g.b))*(1+Z) - a.V/a.S/(a.m*x-a.j)) := by
    rw [he,Angular.T,g.side]
    unfold b x Angular.x
    field_simp
    ring
  rw [hq,mul_assoc (a.m*a.S)]
  apply mul_lt_mul_of_pos_left _ (mul_pos hm hs)
  change x*(1-7/5*a.D) < _
  linarith only [h,mul_pos hi ht]

end ExtraCut

namespace ExtraCut
variable {a : Angular} {p : DoubleParams} (g : ExtraCut a) (f : Frame a p) {z Z : ℝ}
include g f

theorem primitive (hz : a.j < Z) :
    -a.m*a.K₁ p Z*((1+1/p.K)/((a.H+1)*Angular.x Z)) ≤ a.Φ p Z := by
  have hp := a.hPos
  have hm := a.mPos
  have hK := zero_lt_one.trans f.regular.1
  have hy := a.ypos hz
  have hS := p.S_pos hy
  have hx := (Angular.x_range (a.jPos.trans hz)).1
  have hq : p.q = 1+a.H := by rw [f.q,Angular.Q,g.side,one_mul]
  have hu : a.y Z = p.K*Angular.x Z := by rw [a.y_eq g.side,Angular.scale,ite_eq_left g.side,(f.lower g.side).1]
  have he : (1+p.K)/(p.q*a.y Z) = (1+1/p.K)/((a.H+1)*Angular.x Z) := by
    rw [hq,hu]
    field_simp
    ring
  have hc : 1/p.k ≤ 0 := by rw [DoubleParams.k,hq]; exact (one_div_neg.mpr (by linarith)).le
  have hh : 0 ≤ p.K/((1+p.q)*a.y Z^2) := by rw [hq]; positivity
  unfold Angular.Φ Angular.K₁ DoubleParams.F
  rw [g.side,neg_one_mul,neg_mul,mul_div_cancel₀ _ hm.ne',he]
  linarith only [mul_nonpos_of_nonneg_of_nonpos hS.le hc,mul_nonneg hS.le hh]

variable (hD : a.D < 2/25) (hz : a.j < z) (hl : a.lam z < gamma a.P+16*a.D/a.P^2)
include hD hz

theorem correction (hZ : z ≤ Z) :
    -(16/5*(a.cutRatio z)^2)*a.m*a.K₁ p Z*a.S*Angular.x Z ≤ gamma a.P*a.Φ p Z := by
  let v := a.cutRatio z
  let X := Angular.x Z
  have hj := a.jPos
  have hm := a.mPos
  have hh := a.hPos
  have hs := g.S
  have hz' := hj.trans hz
  have hx := (Angular.x_range hz').1
  have he : Angular.x z ≤ X := Angular.x_mono hz' hZ
  have hv : 0 < v := div_pos hj hx
  have hpos := hx.trans_le he
  have h₁ : a.j ≤ v*X := (div_mul_cancel₀ _ hx.ne').symm.trans_le (mul_le_mul_of_nonneg_left he hv.le)
  have h₂ : 1+1/p.K ≤ 101/100 := by
    rw [(f.lower g.side).1,one_div,inv_div]
    have hu : a.j/a.m < 1/100 := (div_lt_iff₀ hm).mpr (by linarith only [g.m,g.narrow,hD])
    linarith
  have h₃ : gamma a.P*(1+1/p.K) ≤ 101/400 := by
    linarith only [mul_le_mul_of_nonneg_left h₂ g.reg.gamma_pos.le,a.gamma_bound]
  have h₄ : 1 < 25*a.S*(v*X)^2 :=
    by linarith only [g.amplitude hD,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hj.le h₁ 2) hs.le]
  have h₅ : gamma a.P*((1+1/p.K)/((a.H+1)*X)) ≤ 16/5*v^2*a.S*X := by
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [h₃,h₄,mul_nonneg (show 0 ≤ a.H-1 by linarith only [g.reg.H])
      (mul_nonneg hs.le (sq_nonneg (v*X)))]
  have h₆ := g.primitive f (hz.trans_le hZ)
  change -a.m*a.K₁ p Z*((1+1/p.K)/((a.H+1)*X)) ≤ _ at h₆
  change -(16/5*v^2)*a.m*a.K₁ p Z*a.S*X ≤ _
  linarith only [mul_le_mul_of_nonneg_left h₅ (mul_pos hm (a.Kpos p (hz.trans_le hZ))).le,
    mul_le_mul_of_nonneg_left h₆ g.reg.gamma_pos.le]

include hl in
theorem lower (hZ : z ≤ Z) :
    Extra.force a.D (a.cutRatio z)*p.S a.scale*a.S*(1/Angular.x Z)^a.D ≤ a.G p Z := by
  have hh := hz.trans_le hZ
  have hx := (Angular.x_range (a.jPos.trans hh)).1
  have he : p.S a.scale*(1/Angular.x Z)^a.D = a.m*a.K₁ p Z*Angular.x Z := by
    rw [g.K f hh,Real.rpow_add (one_div_pos.mpr hx),Real.rpow_one]
    field_simp
  rw [f.restored g.reg.cubic hh]
  have ht := mul_lt_mul_of_pos_right (g.T_lower hD hz hl hZ) (a.Kpos p hh)
  have hg := g.correction f hD hz hZ
  unfold Extra.force
  linarith only [ht,hg,congrArg (fun u => (1-7/5*a.D-16/5*(a.cutRatio z)^2)*u*a.S) he]

end ExtraCut

namespace Stage

variable {p : DoubleParams} {a : Angular} {B E T d : ℝ} {M τ : ℝ → ℝ}
  (i : Stage p a (-1) B M τ E T d) (g : ExtraCut a) {t : ℝ}

def z := i.b.z ∘ i.leg.visits.heightOf

theorem z_high (ht : t ∈ Ico 0 T) : a.j < i.z t := i.b.z_in (i.reach (i.heightOf_pos ht))
theorem z_anti : StrictAntiOn i.z (Ico 0 T) := by
  intro x hx y hy hxy
  exact i.b.z_mono (i.reach (i.heightOf_pos hy)) (i.reach (i.heightOf_pos hx))
    (i.heightOf_anti (Ico_subset_Icc_self hx) (Ico_subset_Icc_self hy) hxy)

theorem z_height (ht : t ∈ Ico 0 T) : i.leg.visits.heightOf t = a.Φ p (i.z t)+a.σ*p.F a.middle :=
  i.b.height_eq (i.reach (i.heightOf_pos ht))

theorem z_force (ht : t ∈ Ico 0 T) : i.leg.visits.W (i.leg.visits.heightOf t) = a.G p (i.z t) :=
  (i.law.matchForce _ (i.heightOf_pos ht)).trans (i.b.W_eq _)

theorem z_input (g : a.Regular) (ht : t ∈ Ioo 0 T) : i.leg.visits.input t = a.lam (i.z t) :=
  (i.input_at ht).trans (i.b.l_eq g (i.reach (i.heightOf_pos (Ioo_subset_Ico_self ht))))

def ray (hd : a.D < 2/25) (ht : t ∈ Ioo 0 T) (hl : a.lam (i.z t) < gamma a.P+16*a.D/a.P^2) :
    Extra.Ray i.leg.visits t := by
  have hx := Ioo_subset_Ico_self ht
  have h₀ := left_mem_Ico.mpr (ht.1.trans ht.2)
  have hh : ∀ x ∈ Ioc 0 t, x ∈ Ico 0 T := fun _ h => ⟨h.1.le,h.2.trans_lt ht.2⟩
  have hz := i.z_high hx
  have hi := a.jPos.trans hz
  have hc := (Angular.x_range hi).1
  refine ⟨a.D,a.cutRatio (i.z t),Real.sqrt a.S,p.S a.scale,Angular.x ∘ i.z,ht,g.D,hd,(g.ratio hd hz hl).1,
    Real.sqrt_pos.mpr g.S,p.S_pos a.scale_pos,hc,?_,?_,i.heightOf_cont.mono (Icc_subset_Icc_right ht.2.le),
    ?_,?_,?_⟩
  · intro x hu
    exact Angular.x_mono hi (i.z_anti.antitoneOn (hh _ hu) hx hu.2)
  · change 1/Angular.x (i.z t) ≤ _
    unfold Angular.cutRatio
    field_simp
    linarith only [g.sqrt_bound hd]
  · intro x hu
    exact i.heightOf_anti (Ico_subset_Icc_self h₀) (Ico_subset_Icc_self (hh _ hu)) hu.1
  · intro x hu
    have hp := hh _ hu
    rw [i.z_height h₀,i.z_height hp,add_sub_add_right_eq_sub]
    exact g.height_bound i.b.frame (i.z_high hp) (i.z_anti h₀ hp hu.1).le
  · intro x hu
    have hp := hh _ hu
    rw [Real.sq_sqrt g.S.le,i.z_force hp]
    exact g.lower i.b.frame hd hz hl (i.z_anti.antitoneOn hp hx hu.2)

include g in
/-- The two partial-duration inequalities of Lemma 14.9. -/
theorem extra_cut (hd : a.D < 2/25) (ht : t ∈ Ioo 0 T) : Bump.Deficit a.D t (i.leg.visits.input t) := by
  rw [Bump.Deficit,←g.P,i.z_input g.reg ht]
  have ha := g.D
  have hp := a.pPos
  refine ⟨fun h => (i.ray g hd ht h).short,?_⟩
  intro h
  have hz := i.z_high (Ioo_subset_Ico_self ht)
  obtain ⟨hu,hv⟩ := g.low_deficit hd hz h
  let r := i.ray g hd ht (h.trans (lt_add_of_pos_right _ (by positivity)))
  apply r.small_deficit hu
  change _ < 101/100*Real.sqrt a.S^2*(Angular.x (i.z t))^2*a.D*(1-8*a.cutRatio (i.z t))
  rwa [Real.sq_sqrt g.S.le]

namespace Shape
variable {Mi Me ti te : ℝ → ℝ} {o : Stage p a (-1) B Mi ti E (te E) d}
  {e : Stage p a 1 a.cap Me te E (te E) d} (j : Shape o e)

/-- The quantitative input in the positive-turn comparison is now
a consequence of the small section ratio. -/
theorem stationary (h : 0 < j.cutoff → ExtraCut a) : j.Stationary := by
  intro hc hl
  obtain g := h hc
  let w := e.b.w e.leg.fold.H
  have he : e.leg.F.C.a e.leg.F.C.τ = a.slope w := e.turn
  obtain ⟨hd,ha⟩ := g.small (e.b.outer_w (e.reach (right_mem_Ioc.mpr e.leg.fold.pos))) (he ▸ hl)
  exact ⟨a.D,⟨g.D,hd⟩,he.trans_lt ha,fun _ ht => o.extra_cut g hd ht⟩

end Shape

end Stage

end FourCycles.Jacobi
