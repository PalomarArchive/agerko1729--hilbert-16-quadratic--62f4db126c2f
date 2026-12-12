module

public import FourCycles.ParabolicBounds

@[expose] public section

/-!
# Properness of regular parabolic readings

For a bounded sequence of ordinary trajectories, analytic
dependence yields the same a priori bound on every existing
portion of its limit. The uniform local existence step on
that compact set then continues the limit to the cut.
-/

namespace FourCycles.Quarter

open Set Filter
open scoped Topology ContDiff

noncomputable section

namespace Parabolic

variable {u : Data} {k : Plane} {t : ℝ}

theorem bounded_solution (F : Field) {K : Set Plane} (hc : IsCompact K)
    (hK : ∀ s ∈ Icc (0:ℝ) 1, ∀ y : ℝ → Plane, y 0 = 0 → F.ArcODE y 0 s → y s ∈ K) :
    ∃ y : ℝ → Plane, y 0 = 0 ∧ F.ArcODE y 0 1 := by
  obtain ⟨d,hd,h⟩ := F.uniform_step hc
  let S := fun s => ∃ y : ℝ → Plane, y 0 = 0 ∧ F.ArcODE y 0 s
  have back {s t} (hs : S s) (h : t ≤ s) : S t := by
    obtain ⟨y,hy,hh⟩ := hs
    exact ⟨y,hy,fun a ha => hh _ ⟨ha.1,ha.2.trans h⟩⟩
  have advance {s} (hs : S s) (ha : s ∈ Icc (0:ℝ) 1) : S (s+d) := by
    obtain ⟨y,hy,hh⟩ := hs
    obtain ⟨z,hz,ht⟩ := h _ (hK _ ha _ hy hh)
    have hw : F.ArcODE (fun t => z (t-s)) s (s+d) := by
      intro t he
      have hp := ht (t-s) ⟨by linarith only [he.1],by linarith only [he.2]⟩
      simpa only [Function.comp_def,one_smul] using hp.scomp t ((hasDerivAt_id' t).sub_const s)
    obtain ⟨v,hv,he⟩ := F.join_arc ha.1 (le_add_of_nonneg_right hd.le) hh hw (by simp [hz])
    exact ⟨v,hv.trans hy,he⟩
  have hi (n : ℕ) : S 1 ∨ S ((n:ℝ)*d) := by
    induction n with
    | zero =>
      right
      rw [Nat.cast_zero,zero_mul]
      refine ⟨fun s => s • F.eval 0,by simp,?_⟩
      rintro t ⟨hl,hr⟩
      rw [le_antisymm hr hl]
      simpa using (hasDerivAt_id' (0:ℝ)).smul_const (F.eval 0)
    | succ n ih =>
      rcases ih with hi|hi
      · exact .inl hi
      rcases le_total 1 ((n:ℝ)*d) with hl|hr
      · exact .inl (back hi hl)
      right
      rw [Nat.cast_succ,add_mul,one_mul]
      exact advance hi ⟨by positivity,hr⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (1/d)
  exact (hi n).elim id (fun h => back h ((div_lt_iff₀ hd).mp hn).le)

theorem unscale {s : ℝ} {y : ℝ → Plane} (ht : t ≠ 0) (hs : 0 ≤ s)
    (hy : y 0 = 0) (hz : (field k t).ArcODE y 0 s) :
    ExistsAt (lift (s*t,k)) ∧ trace (lift (s*t,k)) = y s := by
  have hp : Path (lift (s*t,k)) (fun r => y (r/t)) := by
    refine ⟨by simp [hy,lift,Prod.ext_iff],?_⟩
    intro r hr
    change r ∈ uIcc 0 (s*t) at hr
    have hh : r/t ∈ Icc 0 s := by
      rcases lt_or_gt_of_ne ht with hn|hp
      · rw [uIcc_of_ge (mul_nonpos_of_nonneg_of_nonpos hs hn.le)] at hr
        exact ⟨div_nonneg_of_nonpos hr.2 hn.le,(div_le_iff_of_neg hn).mpr hr.1⟩
      · rw [uIcc_of_le (mul_nonneg hs hp.le)] at hr
        exact ⟨div_nonneg hr.1 hp.le,(div_le_iff₀ hp).mpr hr.2⟩
    have he := (hz _ hh).scomp r ((hasDerivAt_id' r).div_const t)
    simpa [field_value,lift,smul_smul,ht,Function.comp_def] using he
  exact ⟨⟨_,hp⟩,by simpa only [lift,mul_div_cancel_right₀ _ ht] using hp.actual⟩

theorem bounded_exists {K : Set Plane} (hc : IsCompact K)
    (hK : ∀ s ∈ Icc (0:ℝ) 1, ExistsAt (lift (s*t,k)) → trace (lift (s*t,k)) ∈ K) :
    ExistsAt (lift (t,k)) := by
  by_cases ht : t=0
  · rw [ht]; exact base k
  obtain ⟨y,hy,h⟩ := bounded_solution (field k t) hc (fun s hs y hy h => by
    obtain ⟨ha,hb⟩ := unscale ht hs.1 hy h
    exact hb ▸ hK s hs ha)
  simpa only [one_mul] using (unscale ht zero_le_one hy h).1

theorem exists_limit {q : ℕ → Data} {K : Set Plane} (hc : IsCompact K) (hq : Tendsto q atTop (𝓝 u))
    (hb : ∀ j s, s ∈ uIcc 0 (q j).1 → trace (lift (s,(q j).2)) ∈ K) : ExistsAt (lift u) := by
  apply bounded_exists (t := u.1) (k := u.2) hc
  intro s hs he
  have h := ((he.germ.2.1.continuousAt.comp_of_eq lift_smooth.continuous.continuousAt rfl).tendsto.comp
    ((hq.fst_nhds.const_mul s).prodMk_nhds hq.snd_nhds))
  exact hc.isClosed.mem_of_tendsto h (Eventually.of_forall fun j => hb j _ (scaled_mem hs _))

def box (M : ℝ) := Icc ((-M,-M) : Plane) (M,M)

theorem Bounds.bounded (hu : u ∈ family.domain) {e M s : ℝ} (he : 0 < e) (hz : e ≤ z u)
    (ht : u.1 ≤ M) (hs : s ∈ Icc (center u) (other u)) :
    trace (lift (s,u.2)) ∈ box (Real.exp M * Real.exp (3*level e*M)) := by
  have ha := (cuts hu.1).time
  let A := Real.exp M
  let B := Real.exp (3*level e*M)
  have hA : 1 ≤ A := Real.one_le_exp (ha.le.trans ht)
  have hB : 0 < B := Real.exp_pos _
  have hAB : B ≤ A*B := by nlinarith only [hA,hB]
  have hscale : 0 ≤ 3*level e := by unfold level; positivity
  have hg := (growth hu he hz).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hscale))
  have hh : heightDrop u ≤ B := by linarith only [hg,total hu.1]
  have hv : V u ≤ B := by linarith only [hg,Bounds.hh hu]
  have hc := segment hu hs
  have hp := velocity hu hs
  have hw := mul_le_mul (Real.exp_le_exp.mpr ht) hv (total hu.1).le (Real.exp_pos M).le
  change (-(A*B) ≤ pos (s,u.2) ∧ -(A*B) ≤ vel (s,u.2)) ∧
    pos (s,u.2) ≤ A*B ∧ vel (s,u.2) ≤ A*B
  unfold heightDrop at hh
  exact ⟨⟨by linarith only [hh,hAB,hc.2.1],by linarith only [hw,hp.1]⟩,
    hc.2.2.trans (hB.le.trans hAB),hp.2.trans (hv.trans hAB)⟩

theorem cut_limit {q : ℕ → Data} {l e M : ℝ} (hq : Tendsto q atTop (𝓝 u))
    (hl : Tendsto (fun j => center (q j)) atTop (𝓝 l)) (he : 0 < e)
    (ha : ∀ j, q j ∈ family.domain) (hz : ∀ j, e ≤ z (q j)) (ht : ∀ j, (q j).1 ≤ M) :
    u ∈ family.domain := by
  have hK : IsCompact (box (Real.exp M * Real.exp (3*Bounds.level e*M))) := isCompact_Icc
  have hd (j) := cuts (ha j).1
  have hL : Tendsto (fun j => fstCut (q j)) atTop (𝓝 (l,u.2)) := hl.prodMk_nhds hq.snd_nhds
  have hR : Tendsto (fun j => sndCut (q j)) atTop (𝓝 (l+u.1,u.2)) := (hl.add hq.fst_nhds).prodMk_nhds hq.snd_nhds
  have h₁ : ExistsAt (lift (l,u.2)) := by
    apply exists_limit hK hL
    intro j s hs
    change s ∈ uIcc 0 (center (q j)) at hs
    rw [uIcc_of_ge (hd j).before.le] at hs
    exact Bounds.bounded (ha j) he (hz j) (ht j) ⟨hs.1,hs.2.trans (hd j).after.le⟩
  have h₂ : ExistsAt (lift (l+u.1,u.2)) := by
    apply exists_limit hK hR
    intro j s hs
    change s ∈ uIcc 0 (center (q j)+(q j).1) at hs
    rw [uIcc_of_le (hd j).after.le] at hs
    exact Bounds.bounded (ha j) he (hz j) (ht j) ⟨(hd j).before.le.trans hs.1,hs.2⟩
  have h₃ : Tendsto (fun j => height (q j)) atTop (𝓝 (pos (l,u.2))) :=
    (pos_smooth h₁).continuousAt.tendsto.comp hL
  have h₄ : Tendsto (fun j => height (q j)) atTop (𝓝 (pos (l+u.1,u.2))) :=
    ((pos_smooth h₂).continuousAt.tendsto.comp hR).congr'
      (Eventually.of_forall fun j => (hd j).hits.symm)
  have hh := tendsto_nhds_unique h₃ h₄
  have h₅ : 2 ≤ Bounds.level e * -pos (l,u.2) := ge_of_tendsto (h₃.neg.const_mul _)
    (Eventually.of_forall fun j => (Bounds.parameters (ha j) he (hz j)).1)
  have hne : pos (l,u.2) ≠ 0 := by intro hn; rw [hn,neg_zero,mul_zero] at h₅; norm_num at h₅
  have hb₁ : l < 0 := (le_of_tendsto hl (Eventually.of_forall fun j => (hd j).before.le)).lt_of_ne
    (by intro h; rw [h,pos0] at hne; exact hne rfl)
  have hb₂ : 0 < l+u.1 := (ge_of_tendsto (hl.add hq.fst_nhds) (Eventually.of_forall fun j => (hd j).after.le)).lt_of_ne
    (by intro h; rw [hh,←h,pos0] at hne; exact hne rfl)
  have hk : u ∈ shape :=
    ⟨le_of_tendsto hq.snd_nhds.fst_nhds (Eventually.of_forall fun j => (ha j).2.1),
      ge_of_tendsto hq.snd_nhds.snd_nhds (Eventually.of_forall fun j => (ha j).2.2)⟩
  exact ⟨⟨l,hb₁,hb₂,branch_of_existing h₁ hk,branch_of_existing h₂ hk,hh⟩,hk⟩

theorem proper : family.proper := by
  intro K hK hp
  apply IsSeqCompact.isCompact
  intro q hq
  have hne : K.Nonempty := ⟨_,(hq 0).2⟩
  obtain ⟨a,ha,hmin⟩ := hK.exists_isMinOn hne continuous_snd.fst.continuousOn
  obtain ⟨b,hb,hmax⟩ := hK.exists_isMaxOn hne continuous_fst.continuousOn
  let e := a.2.1
  let M := b.1
  have he : 0 < e := (hp a ha).2
  have hz (j) : e ≤ z (q j) := hmin (hq j).2
  have ht (j) : (q j).1 ≤ M := by
    have hw := hmax (hq j).2
    exact hw
  let C := Bounds.level e
  let L : Data × ℝ := ((0,-C,0),-M)
  let R : Data × ℝ := ((M,1/4,2*C^2),0)
  let Q := fun j => (q j,center (q j))
  have hQ (j) : Q j ∈ Icc L R := by
    have hu := (hq j).1
    have hc := cuts hu.1
    have hp := Bounds.parameters hu he (hz j)
    have h' : -M ≤ center (q j) := by linarith only [ht j,hc.after]
    exact ⟨⟨⟨hc.time.le,hp.2.1,hu.2.2⟩,h'⟩,⟨ht j,hu.2.1,hp.2.2.2⟩,hc.before.le⟩
  obtain ⟨w,_,φ,hφ,hlim⟩ := isCompact_Icc.tendsto_subseq hQ
  have hr : Tendsto (q ∘ φ) atTop (𝓝 w.1) := hlim.fst_nhds
  have hl : Tendsto (fun j => center (q (φ j))) atTop (𝓝 w.2) := hlim.snd_nhds
  have hs := cut_limit hr hl he (fun j => (hq (φ j)).1) (fun j => hz (φ j)) (fun j => ht (φ j))
  have hc : ContinuousAt family.read w.1 := continuousAt_fst.prodMk
    ((z_s hs.1).continuousAt.prodMk (T_s hs.1).continuousAt)
  exact ⟨w.1,⟨hs,hK.isClosed.mem_of_tendsto (hc.tendsto.comp hr)
    (Eventually.of_forall fun j => (hq (φ j)).2)⟩,φ,hφ,hr⟩

def models := family.models increasing proper

theorem affine_exists (t : ℝ) (k : Plane) (hk : k.2 = 0) : ExistsAt (lift (t,k)) := by
  by_cases ht : t=0
  · rw [ht]; exact base k
  let C := 2+2*t^2+(t*(1-k.1))^2
  have hc : 1 ≤ C := by unfold C; nlinarith only [sq_nonneg t,sq_nonneg (t*(1-k.1))]
  have hK : IsCompact (box (Real.exp C)) := isCompact_Icc
  have bound (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (y : ℝ → Plane) (hy : y 0 = 0)
      (h : (field k t).ArcODE y 0 s) : y s ∈ box (Real.exp C) := by
    let E := fun r => (y r).1^2+(y r).2^2+1
    let L := fun r => 2*t*((1-k.1)*(y r).1-(y r).2-1)*(y r).2
    let f := fun r => Real.exp (-(C*r))*E r
    have he (r) (hr : r ∈ Icc 0 s) : HasDerivAt E (L r) r := by
      have hd := h r hr
      rw [field_value] at hd
      have hx : HasDerivAt (fun r => (y r).1) (t*(y r).2) r := hd.fst
      have hv : HasDerivAt (fun r => (y r).2) (t*(-(y r).2-force k (y r).1)) r := hd.snd
      convert! ((hx.pow 2).add (hv.pow 2)).add_const 1 using 1
      unfold L force
      rw [hk]
      ring
    have hd (r) (hr : r ∈ Icc 0 s) : HasDerivAt f (Real.exp (-(C*r))*(L r-C*E r)) r := by
      convert! ((((hasDerivAt_id' r).const_mul C).neg).exp).mul (he _ hr) using 1
      simp only [Pi.neg_apply]
      ring
    have hw (r : ℝ) : L r ≤ C*E r := by
      have ha := mul_le_mul_of_nonneg_right hc (sq_nonneg (y r).1)
      unfold L E C at *
      nlinarith only [sq_nonneg ((y r).1-t*(1-k.1)*(y r).2),
        sq_nonneg ((y r).2 + t*(y r).2),sq_nonneg (1+t*(y r).2),sq_nonneg (y r).2,hc,ha]
    have ha : AntitoneOn f (Icc 0 s) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
        (fun r hr => (hd r (interior_subset hr)).differentiableAt.differentiableWithinAt)
      intro r hr
      rw [(hd r (interior_subset hr)).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hw r))
    have hh := ha (left_mem_Icc.mpr hs.1) (right_mem_Icc.mpr hs.1) hs.1
    have h0 : f 0 = 1 := by simp [f,E,hy]
    rw [h0] at hh
    change Real.exp (-(C*s))*E s ≤ 1 at hh
    rw [Real.exp_neg,inv_mul_eq_div,div_le_one (Real.exp_pos _)] at hh
    have hp := hh.trans (Real.exp_le_exp.mpr (mul_le_of_le_one_right (zero_le_one.trans hc) hs.2))
    unfold E at hp
    have note (v w : ℝ) (hh : v^2+w^2+1 ≤ Real.exp C) : -Real.exp C ≤ v ∧ v ≤ Real.exp C := by
      constructor <;> nlinarith only [hh,sq_nonneg w,sq_nonneg (2*v-1),sq_nonneg (2*v+1)]
    have hv := note _ _ hp
    have hs := note (y s).2 (y s).1 (by linarith)
    exact ⟨⟨hv.1,hs.1⟩,hv.2,hs.2⟩
  obtain ⟨y,hy,hh⟩ := bounded_solution (field k t) hK bound
  simpa only [one_mul] using (unscale ht zero_le_one hy hh).1

theorem affine : family.affine := by
  intro t k ht hl he
  have hb (s : ℝ) := branch_of_existing (affine_exists s k he) ⟨hl,he.ge⟩
  exact complete ht (hb _) (hb _)

/-- Local and global realization of the regular fitted models. -/
theorem realization : models.Realization := family.realization increasing proper affine

end Parabolic

end
end FourCycles.Quarter
