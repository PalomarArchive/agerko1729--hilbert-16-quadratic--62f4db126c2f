module

public import FourCycles.MiddleForce

@[expose] public section

/-! # Compactness at a prescribed pair of section speeds -/
namespace FourCycles.Shooting.Wing
open Set Filter
open scoped Topology ContDiff
noncomputable section

variable (w : Wing) {x y s t E H : ℝ}

def meets (B E H s : ℝ) : Prop := ∃ v : Swing w.a (w.F (B,s)) E H, v.h < w.L

theorem unique {B : ℝ} (hu : w.meets B E H s) (hv : w.meets B E H t) : s=t := by
  have go {s t : ℝ} (hu : w.meets B E H s) (hv : w.meets B E H t) : t ≤ s := by
    by_contra! hn
    obtain ⟨u,hu⟩ := hu
    obtain ⟨v,hv⟩ := hv
    have hpos (x : ℝ) (hx : x ∈ Ioo 0 u.h) := w.pos x ⟨hx.1,hx.2.trans hu⟩
    have h := u.raises v hpos (fun x hx => sub_lt_sub_left (mul_lt_mul_of_pos_right hn (hpos x hx)) _)
    exact h.2.false
  exact le_antisymm (go hv hu) (go hu hv)

def base (B x : ℝ) := B*w.b x+(B-1)*w.γ*w.G x*w.a x

theorem base_eq (B x : ℝ) : w.base B x = w.F (B,0) x := by simp [base,F]

theorem base_bound {A : ℝ} (hA : A < w.L) :
    ∃ K ≥ 0, ∀ B ∈ Icc (0:ℝ) 1, ∀ x ∈ Ioo 0 A, w.base B x ≤ K := by
  let f := fun q : Plane => w.F (q.1,0) q.2
  have hc : ContinuousOn f (Icc 0 1 ×ˢ Icc 0 A) := by
    rintro ⟨B,x⟩ ⟨_,hx⟩
    have h := w.analytic (B,0) ⟨hx.1,hx.2.trans_lt hA⟩
    exact (h.continuousAt.comp (x := (B,x)) (f := fun q : Plane => ((q.1,0),q.2))
      ((continuousAt_fst.prodMk continuousAt_const).prodMk continuousAt_snd)).continuousWithinAt
  obtain ⟨K,hK⟩ := ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hc).bddAbove
  exact ⟨max 0 K,le_max_left _ _,fun B hB x hx => (w.base_eq B x).le.trans
    ((hK ⟨(B,x),⟨hB,Ioo_subset_Icc_self hx⟩,rfl⟩).trans (le_max_right _ _))⟩

theorem bounds (r d : ℝ) (hd : 0 < d) : ∃ A ∈ Ioo 0 w.L, ∃ l u : ℝ,
    ∀ {B s E H : ℝ}, B ∈ Icc 0 1 → E ≤ r → d ≤ E-H →
      ∀ v : Swing w.a (w.F (B,s)) E H, v.h < w.L → v.h ≤ A ∧ s ∈ Icc l u := by
  obtain ⟨A,hA,ha⟩ := w.extent r
  obtain ⟨K,hK,hb⟩ := w.base_bound hA.2
  refine ⟨A,hA,-(w.γ*w.G A+|w.J A|),max 0 (Shooting.bound r A K/d),?_⟩
  intro B s E H hB hr hd' v hv
  have hh := ha v hB.1 hv hr
  have hu := w.pos _ ⟨v.pos,hv⟩
  have ht := v.turn
  rw [w.fold ⟨v.pos,hv⟩] at ht
  have hw := pos_of_mul_neg_right ht (neg_nonpos.mpr hu.le)
  have h₁ := hw.trans_le ((w.rises (c := (B,s)) hB.1).monotoneOn ⟨v.pos,hv⟩ hA hh)
  have h₂ : B*w.J A ≤ |w.J A| := (mul_le_mul_of_nonneg_left (le_abs_self _) hB.1).trans
    (mul_le_of_le_one_left (abs_nonneg _) hB.2)
  refine ⟨hh,?_,?_⟩
  · change 0 < w.γ*w.G A+B*w.J A+s at h₁
    linarith only [h₁,h₂]
  rcases le_total s 0 with hs|hs
  · exact hs.trans (le_max_left _ _)
  apply le_trans _ (le_max_right _ _)
  apply (le_div_iff₀ hd).mpr
  apply (mul_le_mul_of_nonneg_left hd' hs).trans
  exact Swing.boost_limit (b := w.base B) v hs hr hh (fun x hx => w.pos x ⟨hx.1,hx.2.trans hA.2⟩)
    hK (hb B hB)

theorem limit {B : ℝ} {C X Y : ℕ → ℝ}
    (hB : Tendsto C atTop (𝓝 B)) (he : Tendsto X atTop (𝓝 E)) (hf : Tendsto Y atTop (𝓝 H))
    (hH : 0 < H) (hE : H < E) (hC : ∀ n, C n ∈ Icc 0 1)
    (h : ∀ n, ∃ s, w.meets (C n) (X n) (Y n) s) : ∃ s, w.meets B E H s := by
  have h₀ := isClosed_Icc.mem_of_tendsto hB (Eventually.of_forall hC)
  choose s v hv using h
  obtain ⟨A,hA,l,u,hw⟩ := w.bounds (E+1) ((E-H)/2) (by linarith)
  have hn : ∀ᶠ n in atTop, (v n).h ≤ A ∧ s n ∈ Icc l u := by
    filter_upwards [he.eventually (eventually_lt_nhds (lt_add_one E)),
      (he.sub hf).eventually (eventually_gt_nhds (show (E-H)/2 < E-H by linarith))]
      with n hx hy
    exact hw (hC n) hx.le hy.le (v n) (hv n)
  obtain ⟨k,hk⟩ := eventually_atTop.1 hn
  obtain ⟨t,_,φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq (fun n => (hk (n+k) (by omega)).2)
  let ψ := fun n => φ n+k
  have hψ : Tendsto ψ atTop atTop :=
    (show StrictMono ψ from fun _ _ h => Nat.add_lt_add_right (hφ h) _).tendsto_atTop
  have ht' : Tendsto (fun n => s (ψ n)) atTop (𝓝 t) := ht
  obtain ⟨z,hz⟩ := Planar.realize (fun n => v (ψ n))
    (fun n => (hk (ψ n) (Nat.le_add_left _ _)).1) ((hB.comp hψ).prodMk_nhds ht')
    (he.comp hψ) (hf.comp hψ) (hH.trans hE) hH
    (fun x hx => (w.smoothA x ⟨hx.1,hx.2.trans_lt hA.2⟩).continuousAt)
    (fun c x hx => (w.analytic c ⟨hx.1,hx.2.trans_lt hA.2⟩).continuousAt)
    (w.signs (c := (B,t)) h₀.1 hA.2)
  exact ⟨t,z,hz.trans_lt hA.2⟩

end
end FourCycles.Shooting.Wing
