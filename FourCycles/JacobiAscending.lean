module

public import FourCycles.JacobiValley

@[expose] public section

/-!
# The force and the modification inequality on the rising branch

This argument for the endpoint test of §14 uses the minimum rather
than a matched pair of positions. The product of the pole sum and
distance from the section decreases. Together with positivity of
the drift, this gives a common lower bound on the force in the two
charts. We can therefore use the modified profile once the slope
reaches the reference value.
-/

noncomputable section
namespace FourCycles.Jacobi

open Set Filter Response Motion
open scoped Topology

namespace Angular
variable (a : Angular)

def s₀ := a.D-2*a.j
def force (z : ℝ) := -a.Y (a.wZ z)
def f (z : ℝ) := z*a.c' z/a.lam₁ z
def SlopeShape (z : ℝ) := 6-5*a.c'' z*a.lam₁ z/(a.c' z)^2

theorem base : a.P-2*a.m-(a.H-2*a.j) = a.H+a.σ := by rw [a.h,a.mEq]; ring

namespace Regular
variable {a} (g : a.Regular) {z : ℝ}
include g

theorem ref_size : 2 < a.H+a.σ := by
  rcases a.sign with h|h
  · linarith only [g.H,h]
  · linarith only [(g.upper h).1,h]

theorem s₀_large : a.j/2 < a.s₀ := by unfold s₀; linarith only [g.clip]

theorem moment : StrictAntiOn (fun s => s*a.R s) (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _) (fun _ h =>
    (continuousAt_id.mul (a.dR h.ne').continuousAt).continuousWithinAt)
  rw [interior_Ioi]
  intro x hx
  have he := (hasDerivAt_id' x).mul (a.dR hx.ne')
  change deriv ((fun s : ℝ => s)*a.R) x < 0
  rw [he.deriv]
  linarith only [(g.pole_signs hx).2.2.2]

theorem beta_pos : 0 < a.β := by
  obtain ⟨_,hr,hu,hk⟩ := g.width
  have hs := g.size
  rw [a.determinant] at hs
  apply wall_coefficient a.hPos a.jPos hr hu _ hs hk
  rw [←a.wall_eq]
  exact mul_pos a.mPos g.wall

theorem force_eq (hz : a.j < z) :
    a.force z = -a.Y₀ (a.wZ z) + (z+a.σ)*z^2/a.H*
      (a.β*(a.H+a.j*a.m/(z-a.j))-a.B*a.R (z-a.j)) +
      a.m^2*a.V*(z+a.σ)^2*z^3/(a.H*(z-a.j)^3) := by
  have hs := sub_pos.mpr hz
  have hh := a.hPos
  have hm := a.mPos
  have hb := g.cubic
  rw [force,Y,a.Z_wZ,a.N_wZ,mul_assoc a.β,a.zw]
  unfold R c₁ c₂ c₃
  rw [a.determinant,show z+a.σ=z-a.j+a.m by rw [a.mEq]; ring]
  field_simp
  ring

theorem force_min (hz : a.j < z) :
    -a.Y₀ (a.wZ z)+(z+a.σ)*z^2/a.H*
      (a.β*(a.H+a.j*a.m/(z-a.j))-a.B*a.R (z-a.j)) < a.force z := by
  rw [g.force_eq hz,lt_add_iff_pos_right]
  have hs := sub_pos.mpr hz
  have hh := a.hPos
  have hm := a.mPos
  have hv := g.pole
  have hn := a.Npos hz
  have hp := a.jPos.trans hz
  positivity

end Regular

theorem base_eq {z : ℝ} :
    -a.Y₀ (a.wZ z) = (z-a.j)/a.j*(z+a.σ)*(a.H+a.σ)/a.P^2 +
      (z+a.σ)*z*(z-a.j)*(a.B-a.β) := by
  have hj := a.jPos
  have hp := a.pPos
  rw [Y₀,a.N_wZ,←a.base,wZ,β,sub_sub_cancel,B₀]
  field_simp
  ring

end Angular

namespace Bottom
variable {a : Angular} {p : DoubleParams} (b : Bottom a p) {z : ℝ}

theorem moment (hz : b.z ≤ z) : 4*(z-a.j)*a.R (z-a.j) < a.s₀^2 := by
  have hs := sub_pos.mpr b.high
  have hd := b.depth
  change 0 < a.D-a.j-b.z-a.R (b.z-a.j) at hd
  have ht := b.reg.moment.antitoneOn hs (sub_pos.mpr (b.high.trans_le hz)) (sub_le_sub_right hz a.j)
  unfold Angular.s₀
  linarith only [ht,sq_nonneg (a.D-2*b.z),mul_pos hs hd]

theorem ratio (hz : b.z ≤ z) : a.R (z-a.j) < z-a.j := by
  have hj := b.high.trans_le hz
  have hs := sub_pos.mpr hj
  have hu := b.drift.trans_le (b.reg.drift.monotoneOn b.high hj hz)
  change 0 < 1+a.R₁ (z-a.j) at hu
  linarith only [(b.reg.pole_signs hs).2.2.2,mul_pos hs hu]

theorem radius (hz : b.z ≤ z) : 2*a.R (z-a.j) < a.s₀ := by
  have hh := b.reg.s₀_large
  have hp := (b.reg.pole_signs (sub_pos.mpr (b.high.trans_le hz))).1
  nlinarith only [mul_lt_mul_of_pos_right (b.ratio hz) hp,b.moment hz,hh,a.jPos]

theorem radial (hz : b.z ≤ z) : z*a.R (z-a.j) < a.H*(z-a.j) := by
  have hs := sub_pos.mpr (b.high.trans_le hz)
  have hh : a.s₀ < a.H-a.j := by
    unfold Angular.s₀ Angular.D
    linarith only [a.mPos,a.mEq]
  have he := (b.reg.pole_signs hs).1
  have hv := mul_lt_mul_of_pos_left (show a.R (z-a.j) < a.H-a.j by linarith only [hh,b.radius hz,he]) hs
  linarith only [hv,mul_lt_mul_of_pos_left (b.ratio hz) a.jPos]

/-- Common restoring force on the whole ascending branch. -/
theorem force (hz : b.z ≤ z) :
    (z-a.j)/a.j*(z+a.σ)*(a.H+a.σ) < a.P^2*a.force z := by
  have hj := b.high.trans_le hz
  have hp := a.jPos.trans hj
  have hs := sub_pos.mpr hj
  have hn := a.Npos hj
  have hv := mul_lt_mul_of_pos_left (b.radial hz) b.reg.cubic
  have ht := mul_pos b.reg.beta_pos
    (add_pos (mul_pos a.hPos a.jPos) (mul_pos hp (div_pos (mul_pos a.jPos a.mPos) hs)))
  have hu : 0 < (z-a.j)*(a.B-a.β)+z/a.H*
      (a.β*(a.H+a.j*a.m/(z-a.j))-a.B*a.R (z-a.j)) := by
    apply pos_of_mul_pos_left _ a.hPos.le
    rw [add_mul, mul_right_comm (z/a.H),div_mul_cancel₀ _ a.hPos.ne']
    linarith only [hv,ht]
  have hw := b.reg.force_min hj
  rw [a.base_eq] at hw
  rw [mul_comm (a.P^2),←div_lt_iff₀ (sq_pos_of_pos a.pPos)]
  simp only [div_eq_mul_inv] at hu hw ⊢
  linarith only [hw,mul_pos (mul_pos hn hp) hu]

theorem force_pos (hz : b.z ≤ z) : 0 < a.force z := by
  have hj := b.high.trans_le hz
  have hs := div_pos (sub_pos.mpr hj) a.jPos
  exact pos_of_mul_pos_right ((mul_pos (mul_pos hs (a.Npos hj))
    ((by norm_num : (0:ℝ)<2).trans b.reg.ref_size)).trans (b.force hz)) (sq_nonneg _)

end Bottom

namespace Bottom
variable {a : Angular} {p : DoubleParams} (b : Bottom a p) {z : ℝ}

theorem f_eq (hz : b.z < z) :
    a.f z=5+a.D/(z+a.σ)+z*(a.U₁ z/a.U z-1/(z-a.j)) := by
  have hu := (b.above hz).2.1
  have hp := b.pos.trans hz
  have hh := b.reg.cubic
  rw [Angular.f,Angular.c',a.lam₂_eq,a.lam₁_eq,Angular.rate]
  field_simp
  ring

theorem five (hz : b.z < z) (he : z ≤ 2*a.j) : 5+a.D/(z+a.σ) ≤ a.f z := by
  have hj := b.high.trans hz
  have hs := sub_pos.mpr hj
  have hu := (b.above hz).2.1
  have hh : 2*(z-a.j) ≤ z := by linarith only [he]
  rw [b.f_eq hz,le_add_iff_nonneg_right]
  apply mul_nonneg (b.pos.trans hz).le
  rw [sub_nonneg,div_le_div_iff₀ hs hu]
  linarith only [b.reg.upper_U hj hh,mul_le_mul_of_nonneg_right (b.reg.lower_U₁ hj hh) hs.le]

theorem three (hz : b.z < z) : 3 < a.f z := by
  have hj := b.high.trans hz
  have hd : 0 < a.D/(z+a.σ) := div_pos (by linarith only [a.jPos,b.reg.clip]) (a.Npos hj)
  rcases le_or_gt z (2*a.j) with hh|hh
  · linarith only [b.five hz hh,hd]
  obtain ⟨hv,hu,_⟩ := b.above hz
  have he := mul_pos (b.pos.trans hz) (div_pos (b.reg.U₁pos hj hv.le) hu)
  have ht : z/(z-a.j) < 2 := (div_lt_iff₀ (sub_pos.mpr hj)).mpr (by linarith only [hh])
  rw [b.f_eq hz,mul_sub,mul_one_div]
  linarith only [ht,he,hd]

theorem away (hz : b.z ≤ z) (hh : gamma a.P ≤ a.lam z) : 1/4 < (z-a.j)/a.j := by
  have h := mul_pos b.reg.cubic (sq_pos_of_pos (b.pos.trans_le hz))
  have ht : a.depth z ≤ 0 := by
    unfold Angular.lam at hh
    exact nonpos_of_mul_nonpos_right (by linarith only [hh]) h
  unfold Angular.depth at ht
  rw [lt_div_iff₀ a.jPos]
  linarith only [ht,b.ratio hz,b.reg.clip]

theorem late (hz : b.z < z) (hh : gamma a.P ≤ a.lam z) :
    9*(1/4-a.lam z) < a.f z*a.force z := by
  have hu := b.away hz.le hh
  have hv := b.reg.ref_size
  have hp := b.pos.trans hz
  have ht : (2:ℝ)*(1/4) < (a.H+a.σ)*((z-a.j)/a.j) :=
    mul_lt_mul hv hu.le (by norm_num) (by linarith only [hv])
  have hn := a.Npos (b.high.trans hz)
  have hs : (z+a.σ)/2 < a.P^2*a.force z := by
    linarith only [mul_lt_mul_of_pos_right ht hn,b.force hz.le]
  have hf := b.three hz
  have hm : 9/4 < a.P^2*(a.f z*a.force z) := by
    rcases le_or_gt z (2*a.j) with h|h
    · have ha : 9/2 < 5*(z+a.σ)+a.D := by
        rcases b.reg.range with ⟨he,hd⟩|⟨he,hd,hj⟩
        · linarith only [he,hd,hp]
        · linarith only [he,hd,hj,b.high,hz]
      have hw := mul_le_mul_of_nonneg_right (b.five hz h) hn.le
      rw [add_mul,div_mul_cancel₀ _ hn.ne'] at hw
      linarith only [ha,hw,mul_lt_mul_of_pos_left hs (show 0<a.f z by linarith only [hf])]
    · have he : 1 < z+a.σ := by
        rcases b.reg.range with ⟨he,_⟩|⟨he,_,hj⟩
        · linarith only [he,hp]
        · linarith only [he,hj,h]
      have hw : 1 < (z-a.j)/a.j := (one_lt_div a.jPos).mpr (by linarith only [h])
      have hy : 2 < a.P^2*a.force z := by
        have hl := mul_lt_mul hw he.le zero_lt_one (by linarith only [hw])
        linarith only [mul_lt_mul hl hv.le (by norm_num) (by linarith only [hl]),b.force hz.le]
      linarith only [mul_lt_mul hf hy.le (by norm_num) (by linarith only [hf])]
  have hP := a.pPos
  apply lt_of_mul_lt_mul_left _ (sq_nonneg a.P)
  have he : a.P^2*(9*(1/4-gamma a.P)) = 9/4 := by unfold gamma; field_simp; ring
  linarith only [he,hm,mul_le_mul_of_nonneg_left hh (sq_nonneg a.P)]

end Bottom

theorem Frame.force_position {a : Angular} {p : DoubleParams} (q : Frame a p) {z : ℝ} (hz : a.j < z) :
    a.G p z = a.force z*z*a.L p z := by
  have hn := a.w_neg hz
  have h := q.force_ratio (hn.trans zero_lt_one) ((a.N_wZ _).symm ▸ a.Npos hz) hn.ne
  have hl := a.Lpos p hz
  have hp := a.jPos.trans hz
  rw [a.y_wZ,a.densityZ _ hz] at h
  rw [Angular.G,Angular.force,←h]
  field_simp

namespace Angular
variable (a : Angular)

def Discriminant (z : ℝ) : Prop := ∃ α : ℝ, α < 1 ∧ 0 < a.SlopeShape z+1-α ∧
  (1+3*α)^2/100 < (a.lam z-6/25+α*a.f z*a.force z/5)*(a.SlopeShape z+1-α)

def Late (z : ℝ) : Prop := 9*(1/4-a.lam z) < a.f z*a.force z

end Angular

namespace Stage.Valley
variable {a : Angular} {p : DoubleParams} {M τ : ℝ → ℝ} {B T E d : ℝ}
  {i : Stage p a (-1) B M τ E T d} (b : i.Valley) (g : a.Regular) {y : ℝ}
include b g

theorem transfer (hy : y ∈ Ioc b.low i.leg.fold.H) :
    0 < i.law.W y ∧ i.law.D y*i.law.W y=a.f (i.b.z y)*a.force (i.b.z y)/5 ∧
    i.law.S y=a.SlopeShape (i.b.z y) := by
  let t := b.bottom g
  let z := i.b.z y
  have hx := i.reach ⟨b.mem.1.trans hy.1,hy.2⟩
  have hz : t.z < z := i.b.z_mono b.reach hx hy.1
  have hj := t.high.trans hz
  have hw : i.law.W y=a.force z*z*a.L p z := (i.b.W_eq y).trans (i.b.frame.force_position hj)
  have hu := t.pos.trans hz
  have hl := a.Lpos p hj
  have h₁ := (t.above hz).2.2
  have h₂ := t.c'pos hz
  have d₁ : deriv i.law.l y=a.lam₁ z/a.L p z := (i.b.ld g hx).deriv
  have d₂ : deriv (deriv i.law.l) y=a.c' z/(a.L p z)^2 := (i.b.ld₂ g hx).deriv
  have d₃ : deriv (deriv (deriv i.law.l)) y=a.c'' z/(a.L p z)^3 := (i.b.ld₃ g hx).deriv
  change 0 < i.law.W y ∧ i.law.D y*i.law.W y=a.f z*a.force z/5 ∧ i.law.S y=a.SlopeShape z
  rw [hw,Leg.Law.D,Leg.Law.S,d₁,d₂,d₃,Angular.f,Angular.SlopeShape]
  exact ⟨mul_pos (mul_pos (t.force_pos hz.le) hu) hl,by field_simp,by field_simp⟩

theorem origin (hy : y ∈ Ioc b.low i.leg.fold.H) (h : a.Discriminant (i.b.z y)) : i.law.Original y := by
  obtain ⟨_,hd,hs⟩ := b.transfer g hy
  obtain ⟨α,hα,hp,he⟩ := h
  have hl : i.law.l y = _ := i.b.l_eq g (i.reach ⟨b.mem.1.trans hy.1,hy.2⟩)
  refine ⟨α,hα,by rwa [hs],?_⟩
  rw [hs,hl,mul_assoc α,hd]
  linarith only [he]

theorem modified (hy : y ∈ Ioc b.low i.leg.fold.H) (h : a.Late (i.b.z y)) :
    i.law.ξ y < i.law.D y*i.law.W y := by
  have hl : i.law.l y = _ := i.b.l_eq g (i.reach ⟨b.mem.1.trans hy.1,hy.2⟩)
  rw [(b.transfer g hy).2.1,Leg.Law.ξ,hl]
  unfold Angular.Late at h
  linarith only [h]

theorem rise : StrictMonoOn i.law.l (Icc b.low i.leg.fold.H) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun _ h =>
    (i.law.slope _ ⟨b.mem.1.trans_le h.1,h.2⟩).continuousAt.continuousWithinAt)
  rw [interior_Icc]
  exact fun _ h => (b.ascending g (Ioo_subset_Ioc_self h)).1

/-- A continuous transition function selects the cut. The
reference slope itself is always an admissible final cut. -/
theorem tests {l : ℝ} (lo : i.law.l b.low < l) (hi : l < gamma a.P)
    (top : gamma a.P < i.law.l i.leg.fold.H) (Q : ℝ → ℝ)
    (qc : ContinuousOn Q (Ici (b.bottom g).z))
    (qm : MonotoneOn Q (Ici (b.bottom g).z))
    (qhigh : ∀ z ≥ (b.bottom g).z, 0 ≤ Q z → l ≤ a.lam z)
    (old : ∀ z > (b.bottom g).z, a.lam z < gamma a.P → Q z < 0 → a.Discriminant z)
    (new : ∀ z > (b.bottom g).z, a.lam z < gamma a.P → 0 ≤ Q z → a.Late z) :
    b.Tests l := by
  let I := Icc b.low i.leg.fold.H
  let T := fun y => max (Q (i.b.z y)) (i.law.l y-gamma a.P)
  have hr (y : ℝ) (hy : y ∈ I) := i.reach ⟨b.mem.1.trans_le hy.1,hy.2⟩
  have hl (y : ℝ) (hy : y ∈ I) : i.law.l y = a.lam (i.b.z y) := i.b.l_eq g (hr _ hy)
  have hmap : MapsTo i.b.z I (Ici (b.bottom g).z) :=
    fun _ hy => i.b.z_mono.monotoneOn b.reach (hr _ hy) hy.1
  have hz (y : ℝ) (hy : y ∈ Ioc b.low i.leg.fold.H) : (b.bottom g).z < i.b.z y :=
    i.b.z_mono b.reach (hr y (Ioc_subset_Icc_self hy)) hy.1
  have hq : ContinuousOn (Q ∘ i.b.z) I := qc.comp
    (fun _ h => (i.b.z_deriv (hr _ h)).continuousAt.continuousWithinAt) hmap
  have hc : ContinuousOn T I := hq.sup ((show ContinuousOn i.law.l I from fun _ h =>
    (i.law.slope _ ⟨b.mem.1.trans_le h.1,h.2⟩).continuousAt.continuousWithinAt).sub continuousOn_const)
  have hm : MonotoneOn T I := fun _ hx _ hy h => max_le_max
    (qm (hmap hx) (hmap hy) (i.b.z_mono.monotoneOn (hr _ hx) (hr _ hy) h))
    (sub_le_sub_right ((b.rise g).monotoneOn hx hy h) _)
  have h₀ : T b.low < 0 := by
    refine max_lt ?_ (sub_neg.mpr b.below)
    exact lt_of_not_ge (fun h => lo.not_ge ((qhigh _ le_rfl h).trans_eq (i.b.l_eq g b.reach).symm))
  have h₁ : 0 < T i.leg.fold.H := (sub_pos.mpr top).trans_le (le_max_right _ _)
  obtain ⟨v,hv,he⟩ := intermediate_value_Icc b.mem.2.le hc ⟨h₀.le,h₁.le⟩
  let S := I ∩ T ⁻¹' {0}
  have hs : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨u,⟨hu,ht⟩,hmin⟩ := hs.exists_isMinOn ⟨v,hv,he⟩ continuousOn_id
  change T u=0 at ht
  have hlow := hu.1.lt_of_ne (by rintro rfl; exact h₀.ne ht)
  have htop := hu.2.lt_of_ne (by rintro rfl; exact h₁.ne' ht)
  have hγ : i.law.l u ≤ gamma a.P := sub_nonpos.mp ((le_max_right _ _).trans_eq ht)
  refine ⟨fun _ h => (b.transfer g h).1,u,⟨hlow,htop⟩,?_,
    hγ.trans (sub_le_self _ (by positivity)),?_,?_⟩
  · rcases le_max_iff.mp ht.ge with h|h
    · exact (qhigh _ (hmap hu) h).trans_eq (hl _ hu).symm
    · exact hi.le.trans (sub_nonneg.mp h)
  · intro y hy
    have hh : y ∈ Ioc b.low i.leg.fold.H := ⟨hy.1,(hy.2.trans htop).le⟩
    have hw := Ioc_subset_Icc_self hh
    have hn : T y < 0 := ((hm hw hu hy.2.le).trans_eq ht).lt_of_ne
      (fun h => hy.2.not_ge (hmin (show y ∈ S from ⟨hw,h⟩)))
    obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hn
    exact b.origin g hh (old _ (hz _ hh) ((hl _ hw).symm.trans_lt (sub_neg.mp h₂)) h₁)
  · intro y hy
    have hh : y ∈ Ioc b.low i.leg.fold.H := ⟨hlow.trans_le hy.1,hy.2⟩
    have hw := Ioc_subset_Icc_self hh
    have hn : 0 ≤ T y := ht.ge.trans (hm hu hw hy.1)
    apply b.modified g hh
    rcases le_or_gt (gamma a.P) (a.lam (i.b.z y)) with h|h
    · exact (b.bottom g).late (hz _ hh) h
    · exact new _ (hz _ hh) h ((le_max_iff.mp hn).resolve_right (sub_neg.mpr ((hl _ hw).trans_lt h)).not_ge)

end Stage.Valley

end FourCycles.Jacobi
