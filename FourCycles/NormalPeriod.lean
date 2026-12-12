module

public import FourCycles.NormalPrimitive
public import FourCycles.Arcs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-! # Bounds for periods and diameters of the nonrepelling loops (Lemma 5.10) -/

namespace FourCycles.Confinement
open Set Filter
open scoped Topology
noncomputable section

theorem arc_deficit {f f' g g' : ℝ → ℝ} {C B a b c : ℝ}
    (hC : 0 ≤ C) (hB : ∀ t, |g t| ≤ B)
    (hf : ∀ t, HasDerivAt f (f' t) t) (hg : ∀ t, HasDerivAt g (g' t) t)
    (he : ∀ t, 0 ≤ f' t + C * |g' t|)
    (hup : ∀ t ∈ Ioo a b, 0 ≤ g' t) (hdn : ∀ t ∈ Ioo b c, g' t ≤ 0)
    {u v : ℝ} (hu : a ≤ u) (huv : u ≤ v) (hv : v ≤ c) :
    f u ≤ f v + 4*C*B := by
  have H {x y k : ℝ} (hk : |k| = C) (heq : ∀ t ∈ Ioo x y, k * g' t = C * |g' t|)
      {i j : ℝ} (hi : x ≤ i) (hij : i ≤ j) (hj : j ≤ y) :
      f i ≤ f j + 2*C*B := by
    have hd (t : ℝ) := (hf t).fun_add ((hg t).const_mul k)
    have hm : MonotoneOn (fun t => f t + k*g t) (Icc x y) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc x y)
        (fun t _ => (hd t).continuousAt.continuousWithinAt)
        (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
      intro t ht
      rw [interior_Icc] at ht
      rw [(hd t).deriv,heq t ht]
      exact he t
    have hbound (t : ℝ) : |k*g t| ≤ C*B := by
      rw [abs_mul,hk]
      exact mul_le_mul_of_nonneg_left (hB t) hC
    have hz := hm ⟨hi,hij.trans hj⟩ ⟨hi.trans hij,hj⟩ hij
    linarith only [hz,(abs_le.mp (hbound i)).1,(abs_le.mp (hbound j)).2]
  have H₁ {i j : ℝ} (hi : a ≤ i) (hij : i ≤ j) (hj : j ≤ b) :=
    H (abs_of_nonneg hC) (fun t ht => by rw [abs_of_nonneg (hup t ht)]) hi hij hj
  have H₂ {i j : ℝ} (hi : b ≤ i) (hij : i ≤ j) (hj : j ≤ c) :=
    H (show |-C| = C by simp [hC]) (fun t ht => by rw [abs_of_nonpos (hdn t ht)]; ring) hi hij hj
  have hz := mul_nonneg hC ((abs_nonneg _).trans (hB 0))
  rcases le_total v b with hv'|hv'
  · linarith only [H₁ hu huv hv',hz]
  rcases le_total u b with hu'|hu'
  · linarith only [H₁ hu hu' le_rfl,H₂ le_rfl hv' hv]
  · linarith only [H₂ hu' huv hv,hz]

variable {p : Params} (L : Loop p.field)

def accum (a t : ℝ) := ∫ s in a..t, p.field.trace (L.z s)

theorem accum_deriv (a t : ℝ) : HasDerivAt (accum L a) (p.field.trace (L.z t)) t := by
  have htr : Continuous p.field.trace := by unfold Field.trace Poly.dx Poly.dy; fun_prop
  have hc := htr.comp L.continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

def logW (s M t : ℝ) := Real.log (W s M (L.z t))

theorem logW_deriv {s M : ℝ} (hw : ∀ t, 1 ≤ W s M (L.z t)) (t : ℝ) :
    HasDerivAt (logW L s M) (W' p s (L.z t) / W s M (L.z t)) t := by
  have dx : HasDerivAt (fun t => (L.z t).1) (p.field.eval (L.z t)).1 t := (L.ode t).fst
  have dy : HasDerivAt (fun t => (L.z t).2) (p.field.eval (L.z t)).2 t := (L.ode t).snd
  exact (((dy.const_mul s).const_add M).fun_sub dx).log (zero_lt_one.trans_le (hw t)).ne'

def cost (a s l M K t : ℝ) :=
  accum L a t - l*logW L s M t + K*primitive p (L.z t)

theorem cost_estimate (S : Saddle.TwoArcs p L) {K B d s l M : ℝ}
    (hk : 0 ≤ K) (hB : 0 ≤ B)
    (hw : ∀ t, 1 ≤ W s M (L.z t))
    (hbound : ∀ t, |transverse p (L.z t)| ≤ B)
    (hmain : ∀ t, d*(1+|W' p s (L.z t) / W s M (L.z t)|) ≤
      p.field.trace (L.z t) - l*(W' p s (L.z t) / W s M (L.z t)) + K*speed p (L.z t))
    {u v : ℝ} (hu : S.a ≤ u) (huv : u ≤ v) (hv : v ≤ S.c) (hd : 0 < d) :
    d*(v-u+|logW L s M v-logW L s M u|) ≤
      cost L S.a s l M K v - cost L S.a s l M K u + 8*K*(1+B) := by
  let R (t : ℝ) := W' p s (L.z t) / W s M (L.z t)
  let g (t : ℝ) := Real.arctan (L.z t).2
  let g' (t : ℝ) := h (L.z t).2 * (p.field.eval (L.z t)).2
  have hg (t : ℝ) : |g t| ≤ 2 := by
    have hh := Real.arctan_mem_Ioo (L.z t).2
    unfold g
    exact abs_le.mpr ⟨by linarith [hh.1,Real.pi_le_four],by linarith [hh.2,Real.pi_le_four]⟩
  have hg' (t : ℝ) : HasDerivAt g (g' t) t := by
    have hy : HasDerivAt (fun t => (L.z t).2) (p.field.eval (L.z t)).2 t := (L.ode t).snd
    exact hy.arctan
  have hup : ∀ t ∈ Ioo S.a S.b, 0 ≤ g' t := fun t ht =>
    mul_nonneg (hu_bound _).1 (S.rising t ht).le
  have hdn : ∀ t ∈ Ioo S.b S.c, g' t ≤ 0 := fun t ht =>
    mul_nonpos_of_nonneg_of_nonpos (hu_bound _).1 (S.falling t ht).le
  have H (k : ℝ) (hk' : |k| = d) :
      d*(v-u) + k*(logW L s M v - logW L s M u) ≤
        cost L S.a s l M K v - cost L S.a s l M K u + 8*K*(1+B) := by
    let f (t : ℝ) := cost L S.a s l M K t - k*logW L s M t - d*t
    let f' (t : ℝ) := p.field.trace (L.z t)-l*R t+K*work p (L.z t)-k*R t-d
    have hf (t : ℝ) : HasDerivAt f (f' t) t := by
      have h1 := accum_deriv L S.a t
      have h2 := logW_deriv L hw t
      have h3 := primitive_deriv (L.ode t)
      have h4 := ((h1.fun_sub (h2.const_mul l)).fun_add (h3.const_mul K)).fun_sub (h2.const_mul k)
      have h5 := h4.fun_sub ((hasDerivAt_id' t).const_mul d)
      rw [mul_one] at h5
      exact h5
    have he (t : ℝ) : 0 ≤ f' t + K*(1+B) * |g' t| := by
      have ht := hmain t
      have h1 := mul_le_mul_of_nonneg_left (speed_bound p (L.z t) (hbound t)) hk
      have h2 := le_abs_self (k*R t)
      rw [abs_mul,hk'] at h2
      dsimp only [f',g',R] at h2 ⊢
      linarith only [ht,h1,h2]
    have hz := arc_deficit (show 0 ≤ K*(1+B) by positivity) hg hf hg' he
      hup hdn hu huv hv
    unfold f at hz
    linarith only [hz]
  rcases le_total 0 (logW L s M v-logW L s M u) with hp|hn
  · rw [abs_of_nonneg hp]
    linarith only [H d (abs_of_pos hd)]
  · rw [abs_of_nonpos hn]
    linarith only [H (-d) (by rw [abs_neg,abs_of_pos hd])]

theorem full_cost (S : Saddle.TwoArcs p L) (s l M K : ℝ) :
    cost L S.a s l M K S.c - cost L S.a s l M K S.a = accum L S.a S.c := by
  simp only [cost,logW,S.closed,accum,intervalIntegral.integral_same]
  ring

theorem total_estimate (S : Saddle.TwoArcs p L) {K B d s l M : ℝ}
    (hk : 0 ≤ K) (hB : 0 ≤ B) (hd : 0 < d)
    (hw : ∀ t, 1 ≤ W s M (L.z t)) (hbound : ∀ t, |transverse p (L.z t)| ≤ B)
    (hmain : ∀ t, d*(1+|W' p s (L.z t) / W s M (L.z t)|) ≤
      p.field.trace (L.z t) - l*(W' p s (L.z t) / W s M (L.z t)) + K*speed p (L.z t))
    (hn : accum L S.a S.c ≤ 0) :
    S.c-S.a ≤ 8*K*(1+B)/d ∧
      ∀ u v, |logW L s M v-logW L s M u| ≤ 24*K*(1+B)/d := by
  have hac := S.ab.trans S.bc
  have hc := full_cost L S s l M K
  have H {u v : ℝ} (hu : S.a ≤ u) (huv : u ≤ v) (hv : v ≤ S.c) :=
    cost_estimate L S hk hB hw hbound hmain hu huv hv hd
  constructor
  · have h := H le_rfl hac.le le_rfl
    rw [hc] at h
    apply (le_div_iff₀ hd).mpr
    linarith only [h,hn,mul_nonneg hd.le (abs_nonneg (logW L s M S.c-logW L s M S.a))]
  have hloc {u v : ℝ} (hu : S.a ≤ u) (huv : u ≤ v) (hv : v ≤ S.c) :
      |logW L s M v-logW L s M u| ≤ 24*K*(1+B)/d := by
    have h1 := H le_rfl hu (huv.trans hv)
    have h2 := H hu huv hv
    have h3 := H (hu.trans huv) hv le_rfl
    apply (le_div_iff₀ hd).mpr
    linarith only [h1,h2,h3,hn,hc,mul_pos hd (sub_pos.mpr hac),
      mul_nonneg hd.le (abs_nonneg (logW L s M u-logW L s M S.a)),
      mul_nonneg hd.le (abs_nonneg (logW L s M S.c-logW L s M v))]
  have hrepr (u : ℝ) : ∃ t ∈ Icc S.a S.c, logW L s M t = logW L s M u := by
    have h := mem_range_self (f := L.z) u
    rw [← S.periodic.image_Icc (sub_pos.mpr hac) S.a,add_sub_cancel] at h
    obtain ⟨t,ht,he⟩ := h
    exact ⟨t,ht,by simp only [logW,he]⟩
  intro u v
  obtain ⟨a,ha,hea⟩ := hrepr u
  obtain ⟨b,hb,heb⟩ := hrepr v
  rw [← hea,← heb]
  rcases le_total a b with h|h
  · exact hloc ha.1 h hb.2
  · rw [abs_sub_comm]
    exact hloc hb.1 h ha.2

/-- Nonrepulsion supplies a point in a common bounded set. -/
theorem low_point (S : Saddle.TwoArcs p L) {s l M : ℝ}
    (hw : ∀ t, 1 ≤ W s M (L.z t)) (hn : accum L S.a S.c ≤ 0) :
    ∃ t, P p s l M (L.z t) ≤ 0 := by
  let f t := accum L S.a t - l*logW L s M t
  let g t := P p s l M (L.z t) / W s M (L.z t)
  have hd (t : ℝ) : HasDerivAt f (g t) t := by
    convert! (accum_deriv L S.a t).fun_sub ((logW_deriv L hw t).const_mul l) using 1
    have h := zero_lt_one.trans_le (hw t)
    unfold g P
    field_simp
  have h := S.ab.trans S.bc
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f g h
    (fun u _ => (hd u).continuousAt.continuousWithinAt) (fun u _ => hd u)
  have hs : f S.c - f S.a ≤ 0 := by
    simp only [f,logW,S.closed,accum,intervalIntegral.integral_same]
    unfold accum at hn
    linarith only [hn]
  have ht' := div_nonpos_of_nonpos_of_nonneg hs (sub_pos.mpr h).le
  rw [← he] at ht'
  exact ⟨t,by simpa using (div_le_iff₀ (zero_lt_one.trans_le (hw t))).mp ht'⟩

theorem W_bound (z : Plane) {s M : ℝ} (hs : 1 < s) (hM : 0 < M) (hy : 0 ≤ z.2)
    (hw : 1+(s-1)*z.2 ≤ W s M z) :
    mass z ≤ 1+M+W s M z+(s+1)*(W s M z/(s-1)) := by
  have h1 : 0 ≤ W s M z := by nlinarith
  have h2 : z.2 ≤ W s M z / (s-1) := (le_div_iff₀ (by linarith)).mpr (by linarith)
  have hx : |z.1| ≤ M+s*z.2+W s M z := by
    rw [abs_le]
    unfold W at h1 ⊢
    constructor <;> nlinarith
  unfold mass
  rw [abs_of_nonneg hy]
  linarith only [hx,mul_le_mul_of_nonneg_left h2 (show 0 ≤ s+1 by linarith)]

/-- The two bounds use the physical time and coordinates of (16.3). The
common ball may be open. Its center need only exclude the marked zero. -/
theorem bounded_loops (p : Params) (hang : p.angular) {b : Plane} (hb : OtherTraces p b)
    {r : ℝ} (hr : 0 < r) :
    ∃ T Z : ℝ, ∀ᶠ v in 𝓝 p.affine, ∀ (L : Loop (slice p v).field)
      (S : Saddle.TwoArcs (slice p v) L),
      (∀ t, r ≤ dist (L.z t) b) → accum L S.a S.c ≤ 0 →
      S.c-S.a ≤ T ∧ ∀ t, mass (L.z t) ≤ Z := by
  obtain ⟨s,l,hs,hx,hy,hm⟩ := weights p hang
  obtain ⟨M,hM,hsect⟩ := sector p hang s
  obtain ⟨K,hK,d,hd,hcoer⟩ := uniform_coercivity (M := M) p hb hr hx hy hm
  obtain ⟨B,hB,hbound⟩ := transverse_bound p
  obtain ⟨e,he,R,hR,hevt⟩ := coercive (M := M) p hx hy hm
  let H := (M+(s+1)*R)*Real.exp (24*K*(1+B)/d)
  refine ⟨8*K*(1+B)/d, 1+M+H+(s+1)*(H/(s-1)),?_⟩
  filter_upwards [hsect,hcoer,hbound,hevt] with v hv hq ht hf L S hball hn
  have hw (t : ℝ) : 1 ≤ W s M (L.z t) := by
    have := hv L S.pos t
    nlinarith only [this,mul_pos (sub_pos.mpr hs) (S.pos t)]
  obtain ⟨hT,hlog⟩ := total_estimate L S hK hB.le hd hw (fun t => ht (L.z t))
    (fun t => hq (L.z t) (S.pos t).le (hw t) (hball t)) hn
  obtain ⟨t,hl⟩ := low_point L S (l := l) hw hn
  have hlt : mass (L.z t) < R := by
    by_contra! h
    exact (mul_pos he (sq_pos_of_pos (zero_lt_one.trans_le (mass_ge _)))).not_ge ((hf _ h).trans hl)
  have hW : W s M (L.z t) ≤ M+(s+1)*R := by
    unfold W
    unfold mass at hlt
    have hh : (L.z t).2 ≤ R := by linarith [le_abs_self (L.z t).2,abs_nonneg (L.z t).1]
    linarith only [mul_le_mul_of_nonneg_left hh (zero_lt_one.trans hs).le,
      neg_le_abs (L.z t).1,abs_nonneg (L.z t).2,hlt]
  refine ⟨hT,?_⟩
  intro u
  have hwh : W s M (L.z u) ≤ H := by
    have hle := (abs_le.mp (hlog t u)).2
    have hu := Real.exp_le_exp.mpr (sub_le_iff_le_add'.mp hle)
    rw [Real.exp_add,logW,logW,Real.exp_log (zero_lt_one.trans_le (hw u)),
      Real.exp_log (zero_lt_one.trans_le (hw t))] at hu
    exact hu.trans (mul_le_mul_of_nonneg_right hW (Real.exp_pos _).le)
  exact (W_bound (L.z u) hs hM (S.pos u).le (hv L S.pos u)).trans
    (add_le_add (add_le_add le_rfl hwh) (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hwh (sub_pos.mpr hs).le) (by linarith)))

end
end FourCycles.Confinement
