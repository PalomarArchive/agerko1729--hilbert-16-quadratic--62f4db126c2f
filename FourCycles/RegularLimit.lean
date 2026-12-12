module

public import FourCycles.NormalPeriod
public import FourCycles.PeriodicLimit
public import FourCycles.RegularNests
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-!
# Lemma 5.10. A regular periodic limit in the normal chart

Time on the approximating periods is rescaled linearly onto [0,1].
The bounds in `NormalPeriod` give compactness there. Two opposite
rays through the common ball distinguish two points of the limit.
-/

namespace FourCycles.Confinement
open Set Filter
open scoped Topology
noncomputable section

def lap {F : Field} (L : Loop F) (t : ℝ) := L.z (L.T*t)

theorem lap_per {F : Field} (L : Loop F) : Function.Periodic (lap L) 1 := by
  intro t
  simp only [lap,mul_add,mul_one,L.per (L.T*t)]

theorem lap_range {F : Field} (L : Loop F) : range (lap L) = range L.z := by
  ext z
  constructor
  · rintro ⟨t, rfl⟩; exact mem_range_self _
  · rintro ⟨t, rfl⟩; exact ⟨t/L.T,by simp [lap,mul_div_cancel₀ _ L.pos.ne']⟩

theorem lap_deriv {F : Field} (L : Loop F) (t : ℝ) :
    HasDerivAt (lap L) (L.T • F.eval (lap L t)) t := by
  simpa only [lap,Function.comp_def,mul_one] using!
    (L.ode (L.T*t)).scomp (h := fun u => L.T*u) t ((hasDerivAt_id' t).const_mul L.T)

theorem lap_integral {F : Field} (L : Loop F) :
    (∫ t in (0:ℝ)..1, L.T * F.trace (lap L t)) = (∫ t in 0..L.T, F.trace (L.z t)) := by
  rw [intervalIntegral.integral_const_mul]
  unfold lap
  rw [intervalIntegral.integral_comp_mul_left (fun u => F.trace (L.z u)) L.pos.ne']
  simp [L.pos.ne']

theorem limit_meets {f : ℕ → ℝ → Plane} {z : ℝ → Plane}
    (hp : ∀ n, Function.Periodic (f n) 1) (hz : Continuous z)
    (ht : TendstoUniformly f z atTop) {A : Set Plane} (hA : IsClosed A)
    (hh : ∀ n, ∃ t, f n t ∈ A) : ∃ t, z t ∈ A := by
  have h (n : ℕ) : ∃ t ∈ Icc (0:ℝ) 1, f n t ∈ A := by
    obtain ⟨t,h⟩ := hh n
    have he := mem_range_self (f := f n) t
    rw [← (hp n).image_Icc zero_lt_one 0,zero_add] at he
    obtain ⟨u,hu,he⟩ := he
    exact ⟨u,hu,he.symm ▸ h⟩
  choose u hu hm using h
  obtain ⟨t,_,φ,hφ,hconv⟩ := isCompact_Icc.tendsto_subseq hu
  have hf : TendstoUniformly (f ∘ φ) z atTop := fun s hs => hφ.tendsto_atTop.eventually (ht s hs)
  exact ⟨t,hA.mem_of_tendsto (hf.tendsto_comp hz.continuousAt hconv)
    (Eventually.of_forall (fun n => hm (φ n)))⟩

theorem limit_chords {f : ℕ → ℝ → Plane} {z : ℝ → Plane}
    (hp : ∀ n, Function.Periodic (f n) 1) (hz : Continuous z)
    (ht : TendstoUniformly f z atTop) {b : Plane} {r : ℝ} (hr : 0 < r)
    (hh : ∀ n, Surrounds (range (f n)) b) (hb : ∀ n t, r ≤ dist (f n t) b) :
    b ∉ range z ∧ ∃ s t, (z s).2 = b.2 ∧ (z t).2 = b.2 ∧ (z s).1 < b.1 ∧ b.1 < (z t).1 := by
  have hdist (t : ℝ) : r ≤ dist (z t) b :=
    ge_of_tendsto ((ht.tendsto_at t).dist tendsto_const_nhds) (Eventually.of_forall (fun n => hb n t))
  have hne : b ∉ range z := by
    rintro ⟨t,he⟩
    exact (dist_pos.mp (hr.trans_le (hdist t))) he
  let B : Frame := ⟨(0,-1),(1,0),by norm_num [wedge]⟩
  have H (e : ℝ) (he : e^2 = 1) : ∃ t, (z t).2 = b.2 ∧ 0 < e*((z t).1-b.1) := by
    let A := {x : Plane | x.2 = b.2 ∧ 0 ≤ e*(x.1-b.1)}
    have hc : IsClosed A := (isClosed_eq continuous_snd continuous_const).inter
      (isClosed_le continuous_const (continuous_const.mul (continuous_fst.sub continuous_const)))
    have hmeet (n : ℕ) : ∃ t, f n t ∈ A := by
      obtain ⟨s,hs,t,hx⟩ := B.surrounds_ray (hh n) e he
      refine ⟨t,?_⟩
      rw [hx]
      simp only [A,mem_setOf_eq,B,Frame.x,Frame.y,Frame.point,wedge,
        mul_one,mul_zero,zero_add,zero_mul,one_mul,neg_mul,zero_sub,add_zero,mul_neg,neg_neg]
      constructor
      · trivial
      · nlinarith only [congrArg (fun y : ℝ => y*s) he,hs]
    obtain ⟨t,h1,h2⟩ := limit_meets hp hz ht hc hmeet
    refine ⟨t,h1,h2.lt_of_ne ?_⟩
    intro hh
    have h₃ : (z t).1 = b.1 := sub_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_left (by nlinarith))
    exact hne ⟨t,Prod.ext h₃ h1⟩
  obtain ⟨s,hs,hs'⟩ := H (-1) (by norm_num)
  obtain ⟨t,ht,ht'⟩ := H 1 (by norm_num)
  exact ⟨hne,s,t,hs,ht,by linarith,by linarith⟩

/-- Undo the common rescaling. Noncollapse excludes a zero limiting
period, as a trajectory of the zero field is constant. -/
theorem undo_lap {p : Params} {T : ℝ} {b : Plane} {z : ℝ → Plane}
    (hT : 0 ≤ T) (hper : Function.Periodic z 1)
    (hd : ∀ t, HasDerivAt z (T • p.field.eval (z t)) t)
    (hne : b ∉ range z)
    (hch : ∃ s t, (z s).2 = b.2 ∧ (z t).2 = b.2 ∧ (z s).1 < b.1 ∧ b.1 < (z t).1) :
    ∃ L : Loop p.field, L.T = T ∧ lap L = z ∧ Surrounds (range L.z) b := by
  obtain ⟨s,t,hs,ht,hs',ht'⟩ := hch
  have hdiff : z s ≠ z t := fun he => (hs'.trans ht').ne (congrArg Prod.fst he)
  have hpos : 0 < T := by
    refine hT.lt_of_ne ?_
    intro he
    subst T
    have heq : ∀ x, deriv z x = 0 := by intro x; rw [(hd x).deriv,zero_smul]
    exact hdiff (is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) heq s t)
  let y t := z (t/T)
  have he (u : ℝ) : y (T*u) = z u := by unfold y; rw [mul_div_cancel_left₀ _ hpos.ne']
  have hy : p.field.Solution y := by
    intro u
    have hh := (hd (u/T)).scomp (h := fun t => t/T) u ((hasDerivAt_id' u).div_const T)
    simpa only [Function.comp_def,smul_smul,div_mul_cancel₀ _ hpos.ne',one_smul] using hh
  have hm : ∃ a b, y a ≠ y b := ⟨T*s,T*t,by rw [he,he]; exact hdiff⟩
  have hp : Function.Periodic y T := by
    intro u
    unfold y
    rw [add_div,div_self hpos.ne',hper]
  let L : Loop p.field := ⟨y,hy,hm,T,hpos,hp⟩
  have hl : lap L = z := funext he
  refine ⟨L,rfl,hl,Saddle.hor.chords_surrounds (Saddle.hor_T p) L ?_ ?_⟩
  · refine ⟨T*s,T*t,?_⟩
    change Saddle.hor.y (y (T*s)) = _ ∧ Saddle.hor.y (y (T*t)) = _ ∧
      Saddle.hor.x (y (T*s)) ≤ _ ∧ _ ≤ Saddle.hor.x (y (T*t))
    rw [he,he]
    simpa [Saddle.hor,Perko.Chart.frame,Frame.x,Frame.y,wedge] using
      (show (z s).2 = b.2 ∧ (z t).2 = b.2 ∧ (z s).1 ≤ b.1 ∧ b.1 ≤ (z t).1
        from ⟨hs,ht,hs'.le,ht'.le⟩)
  · rwa [← lap_range,hl]

def scaledVel (p : Params) (w : (AffineCoeffs × ℝ) × Plane) :=
  w.1.2 • (slice p w.1.1).field.eval w.2

def scaledTrace (p : Params) (w : (AffineCoeffs × ℝ) × Plane) :=
  w.1.2 * (slice p w.1.1).field.trace w.2

theorem continuous_vel (p : Params) : Continuous (scaledVel p) := by
  unfold scaledVel
  simp only [slice,sliceParams,Field.eval,Params.field,Poly.eval]
  fun_prop

theorem continuous_trace (p : Params) : Continuous (scaledTrace p) := by
  unfold scaledTrace
  simp only [slice,sliceParams,Field.trace,Params.field,Poly.dx,Poly.dy]
  fun_prop

def divergenceIntegral {F : Field} (L : Loop F) := ∫ t in 0..L.T, F.trace (L.z t)

theorem normalized_limit {p : Params} {v : ℕ → AffineCoeffs} (hv : Tendsto v atTop (𝓝 p.affine))
    (L : (n : ℕ) → Loop (slice p (v n)).field) {b : Plane} {r : ℝ} (hr : 0 < r)
    (hs : ∀ n, Surrounds (range (L n).z) b) (hb : ∀ n t, r ≤ dist ((L n).z t) b)
    {T : ℝ} (hT : Tendsto (fun n => (L n).T) atTop (𝓝 T))
    {K : Set Plane} (hK : IsCompact K) (hsub : ∀ n t, (L n).z t ∈ K) :
    ∃ U : Loop p.field, ∃ φ : ℕ → ℕ, StrictMono φ ∧ U.T = T ∧
      TendstoUniformly (fun n => lap (L (φ n))) (lap U) atTop ∧
      Surrounds (range U.z) b ∧
      Tendsto (fun n => divergenceIntegral (L (φ n))) atTop (𝓝 (divergenceIntegral U)) := by
  have htv := hv.prodMk_nhds hT
  have hk' (n : ℕ) (t : ℝ) : lap (L n) t ∈ K := hsub n _
  obtain ⟨z,φ,hφ,ht,hp,hd⟩ := compact_ode hK hk' (fun n => lap_per (L n)) htv
    (continuous_vel p) (fun n t => lap_deriv (L n) t)
  have hcont : Continuous z := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hs' (n : ℕ) : Surrounds (range (lap (L (φ n)))) b := by rw [lap_range]; exact hs _
  obtain ⟨hne,hch⟩ := limit_chords (fun n => lap_per (L (φ n))) hcont ht hr hs'
    (fun n t => hb (φ n) _)
  have ht' : 0 ≤ T := ge_of_tendsto hT (Eventually.of_forall (fun n => (L n).pos.le))
  obtain ⟨U,hUT,hUz,hU⟩ := undo_lap (p := p) ht' hp hd hne hch
  refine ⟨U,φ,hφ,hUT,hUz.symm ▸ ht,hU,?_⟩
  have hint := compose_limit hK (fun n t => hk' (φ n) t) ht (htv.comp hφ.tendsto_atTop)
    (continuous_trace p)
  have hu : TendstoUniformly (fun n t => (L (φ n)).T * (slice p (v (φ n))).field.trace (lap (L (φ n)) t))
      (fun t => U.T * p.field.trace (lap U t)) atTop := by rw [hUT,hUz]; exact hint
  have H (n : ℕ) : Continuous (fun t => (L n).T * (slice p (v n)).field.trace (lap (L n) t)) := by
    have hc : Continuous (lap (L n)) := (L n).continuous.comp (continuous_const.mul continuous_id)
    exact (continuous_trace p).comp ((show Continuous (fun _ : ℝ => (v n, (L n).T)) from continuous_const).prodMk hc)
  have hlim := TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn
    (μ := MeasureTheory.volume) (a := 0) (b := 1)
    (Eventually.of_forall (fun n => (H (φ n)).continuousOn)) hu.tendstoUniformlyOn
  simpa only [lap_integral,divergenceIntegral] using hlim

/-- Lemma 5.10. Here `hr`, `hs`, and `hb` express the common open ball
condition. The limit includes uniform convergence of complete laps, the
limiting physical period, nonpositive log multiplier and enclosure. -/
theorem regular_limit {p : Params} (hang : p.angular) (hA : 0 < p.A)
    {b : Plane} (hbpos : 0 < b.2) (ht : OtherTraces p b)
    {v : ℕ → AffineCoeffs} (hv : Tendsto v atTop (𝓝 p.affine))
    (L : (n : ℕ) → Loop (slice p (v n)).field)
    (hno : ∀ n t, t ∈ Ioo 0 (L n).T → (L n).z t ≠ (L n).z 0)
    (hpos : ∀ n t, 0 < ((L n).z t).2)
    (hn : ∀ n, divergenceIntegral (L n) ≤ 0)
    {r : ℝ} (hr : 0 < r)
    (hs : ∀ n, Surrounds (range (L n).z) b) (hb : ∀ n t, r ≤ dist ((L n).z t) b) :
    ∃ U : Loop p.field, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => (L (φ n)).T) atTop (𝓝 U.T) ∧
      TendstoUniformly (fun n => lap (L (φ n))) (lap U) atTop ∧
      Surrounds (range U.z) b ∧ (∀ t, 0 < (U.z t).2) ∧ divergenceIntegral U ≤ 0 := by
  obtain ⟨B,D,hbd⟩ := bounded_loops p hang ht hr
  have ha : ∀ᶠ n in atTop, 0 < (slice p (v n)).A :=
    hv.eventually (continuousAt_const.eventually_lt continuous_fst.continuousAt hA)
  have hq : 1+2*p.q ≠ 0 := by linarith [hang.1]
  have he : ∀ᶠ n in atTop, (L n).T ≤ B ∧ ∀ t, mass ((L n).z t) ≤ D := by
    filter_upwards [ha,hv.eventually hbd] with n han hbn
    obtain ⟨S⟩ := Saddle.upper_twoArcs (L n) han hq (hpos n)
    have hi : accum (L n) S.a S.c ≤ 0 := by
      rw [accum,S.integral_eq (hno n)]
      exact hn n
    rw [← S.period_eq (hno n)]
    exact hbn (L n) S (hb n) hi
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  let m (n : ℕ) := n+N
  have hm : StrictMono m := fun i j hij => Nat.add_lt_add_right hij N
  have hmn (n : ℕ) := hN (m n) (Nat.le_add_left _ _)
  obtain ⟨T,_,ψ,hψ,hT⟩ := isCompact_Icc.tendsto_subseq
    (show ∀ n, (L (m n)).T ∈ Icc 0 B from fun n => ⟨(L _).pos.le,(hmn n).1⟩)
  let j := m ∘ ψ
  have hj : StrictMono j := hm.comp hψ
  let K := Icc (-D) D ×ˢ Icc (-D) D
  have hk : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hsub (n : ℕ) (t : ℝ) : (L (j n)).z t ∈ K := by
    have h : mass ((L (j n)).z t) ≤ D := (hmn (ψ n)).2 t
    unfold mass at h
    exact ⟨abs_le.mp (by linarith [abs_nonneg ((L (j n)).z t).2]),
      abs_le.mp (by linarith [abs_nonneg ((L (j n)).z t).1])⟩
  obtain ⟨U,φ,hφ,heq,hconv,hsur,htrace⟩ :=
    normalized_limit (hv.comp hj.tendsto_atTop) (fun n => L (j n)) hr
      (fun n => hs (j n)) (fun n t => hb (j n) t) hT hk hsub
  obtain ⟨S⟩ := Saddle.nonempty_twoArcs_of_range hA hq U hbpos hsur
  exact ⟨U,j ∘ φ,hj.comp hφ,heq.symm ▸ hT.comp hφ.tendsto_atTop,hconv,hsur,S.pos,
    le_of_tendsto htrace (Eventually.of_forall fun n => hn _)⟩

/-- The sign of the divergence integral is independent of which
positive period is used. -/
theorem sign_period {f : ℝ → ℝ} (hf : Continuous f) {T U : ℝ} (hT : 0 < T) (hU : 0 < U)
    (ht : Function.Periodic f T) (hu : Function.Periodic f U)
    (hn : (∫ s in 0..T, f s) ≤ 0) : (∫ s in 0..U, f s) ≤ 0 := by
  by_contra! he
  have hv := hu.tendsto_atTop_intervalIntegral_of_pos he hU
  obtain ⟨c,hc⟩ := eventually_atTop.1 (hv.eventually (eventually_gt_atTop 0))
  obtain ⟨n,hn'⟩ := exists_nat_gt (c/T)
  have hp := hc (n*T) ((div_lt_iff₀ hT).mp hn').le
  have hh := ht.intervalIntegral_add_zsmul_eq (n:ℤ) 0 (fun x y => hf.intervalIntegrable x y)
  simp only [zero_add,zsmul_eq_mul,Int.cast_natCast] at hh
  rw [hh] at hp
  exact hp.not_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn)

theorem multiplier_le_one {F : Field} {L : Loop F} (hL : divergenceIntegral L ≤ 0)
    {P : ℝ → ℝ} {r : ℝ} (H : ReturnAt F (range L.z) P r) : deriv P r ≤ 1 := by
  obtain ⟨T,hT,z,hz,hp,hr,_,hd⟩ := H.multiplier
  obtain ⟨s,hs⟩ : z 0 ∈ range L.z := hr ▸ mem_range_self 0
  have he := (L.ode.shift s).unique hz (a := 0) (by simpa using hs)
  have hsh (t : ℝ) : z t = L.z (t+s) := (congrFun he t).symm
  let f t := F.trace (L.z t)
  have hcont : Continuous F.trace := by unfold Field.trace Poly.dx Poly.dy; fun_prop
  have hper : Function.Periodic f L.T := fun t => congrArg F.trace (L.per t)
  have hper' : Function.Periodic f T := by
    intro t
    have := hp (t-s)
    rw [hsh,hsh,sub_add_cancel,show t-s+T+s=t+T by ring] at this
    exact congrArg F.trace this
  have hint := sign_period (hcont.comp L.continuous) L.pos hT hper hper' hL
  rw [hd,Real.exp_le_one_iff]
  simp_rw [hsh]
  change (∫ t in 0..T, f (t+s)) ≤ 0
  rw [intervalIntegral.integral_comp_add_right,zero_add,add_comm T s,
    hper'.intervalIntegral_add_eq s 0,zero_add]
  exact hint

end
end FourCycles.Confinement
