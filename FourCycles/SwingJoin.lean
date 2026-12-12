module

public import FourCycles.Front
public import FourCycles.SwingProfile

@[expose] public section

/-!
# Passage through a transverse join

Keep the energy label of the unmodified trajectory. The two
kinetic families have identical label jets at the joining row.
Their energy equations then give both one-sided position
derivatives of the variations there.
-/

open Set Filter
open scoped Topology ContDiff
namespace FourCycles.Shooting
noncomputable section
open Response
variable {a b : ℝ → ℝ} {l E W : ℝ}

def arrive (a b : ℝ → ℝ) (l E : ℝ) := sInf {W | ∃ v : Front a b l W, v.u 0 = E}

theorem Front.arrive (v : Front a b l W) (hl : 0 ≤ l) (ha : ContinuousOn a (Icc 0 l)) :
    Shooting.arrive a b l (v.u 0) = W := by
  have h : {Y | ∃ w : Front a b l Y, w.u 0 = v.u 0} = {W} := by
    ext Y
    constructor
    · rintro ⟨w,hw⟩
      let B := fun y => -(2*a y)/(speed (v.u y)+speed (w.u y))
      have hp (y : ℝ) (hy : y ∈ Icc 0 l) : 0 < speed (v.u y)+speed (w.u y) :=
        add_pos (speed_pos (v.pos _ hy)) (speed_pos (w.pos _ hy))
      have hb : ContinuousOn B (uIcc 0 l) := by
        rw [uIcc_of_le hl]
        exact (continuousOn_const.mul ha).neg.div ((speed_cont.comp_continuousOn v.c).add
          (speed_cont.comp_continuousOn w.c)) (fun y hy => (hp _ hy).ne')
      have hh : v.u l-w.u l = Real.exp (-(∫ t in 0..l, B t))*(v.u 0-w.u 0) := by
        refine Flight.linear_damping (Y := v.u-w.u) countable_empty hb (by rw [uIcc_of_le hl]; exact v.c.sub w.c) ?_
        rw [min_eq_left hl,max_eq_right hl]
        intro y hy
        have h₂ := Ioo_subset_Icc_self hy.1
        have hn := hp y h₂
        refine ((v.rate _ hy.1).sub (w.rate _ hy.1)).congr_deriv ?_
        simp only [Pi.sub_apply,B]
        field_simp
        linear_combination a y*speed_sq (v.pos _ h₂).le - a y*speed_sq (w.pos _ h₂).le
      rw [v.last,w.last,hw,sub_self,mul_zero,sub_eq_zero] at hh
      exact hh.symm
    rintro rfl
    exact ⟨v,rfl⟩
  rw [Shooting.arrive,h,csInf_singleton]

def Front.ofLaw {u : Flight.Family} (h : ∀ x ∈ Icc 0 l, Law u a b (E,x)) :
    Front a b l (u (E,l)) where
  u x := u (E,x)
  last := rfl
  c x hx := (h x hx).kinetic.continuousAt.continuousWithinAt
  pos x hx := (h x hx).pos
  rate x hx := (h x (Ioo_subset_Icc_self hx)).kinetic

theorem arrive_eq {u : Flight.Family} {M : ℝ → ℝ} (hl : 0 ≤ l) (ha : ContinuousOn a (Icc 0 l))
    (h : ∀ x ∈ Icc 0 l, Law u a b (E,x)) (he : (fun t => u (t,0)) =ᶠ[𝓝 E] M) :
    arrive a b l ∘ M =ᶠ[𝓝 E] fun t => u (t,l) := by
  have hp : ∀ᶠ t in 𝓝 E, ∀ x ∈ Icc 0 l, Law u a b (t,x) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    exact fun x hx => (h x hx).near
  filter_upwards [hp,he] with t ht he
  rw [Function.comp_apply,←he]
  exact (Front.ofLaw ht).arrive hl ha

def relabel (u : Flight.Family) (M : ℝ → ℝ) : Flight.Family := fun z => u (M z.1,z.2)

theorem relabel_law {u : Flight.Family} {M : ℝ → ℝ} {x : ℝ} (h : Law u a b (M E,x))
    (hc : ContDiffAt ℝ ω M E) :
    Law (relabel u M) a b (E,x) ∧ D (relabel u M) (E,x) = D u (M E,x)*deriv M E := by
  have hs : ContDiffAt ℝ ω (fun z : Plane => (M z.1,z.2)) (E,x) :=
    (hc.comp (E,x) contDiffAt_fst).prodMk contDiffAt_snd
  have hg : ContDiffAt ℝ ω (relabel u M) (E,x) := h.smooth.comp (E,x) hs
  refine ⟨⟨hg,h.pos,?_⟩,?_⟩
  · filter_upwards [hs.continuousAt.tendsto.eventually h.near,hg.eventually (by simp)] with z hz hv
    exact (derivative_DX hv).unique hz.kinetic
  exact (derivative_D hg).unique ((derivative_D h.smooth).comp E (hc.differentiableAt (by simp)).hasDerivAt)

def paste (l : ℝ) (u v : ℝ → ℝ) (x : ℝ) := if x < l then u x else v x

namespace paste
variable {u v : ℝ → ℝ} {d x : ℝ}

theorem right (hx : l ≤ x) : paste l u v x = v x := ite_eq_right hx.not_gt

theorem left (hx : x ≤ l) (he : u l = v l) : paste l u v x = u x := by
  rcases hx.lt_or_eq with h | rfl
  · exact ite_eq_left h
  exact (right le_rfl).trans he.symm

theorem below (hx : x < l) : paste l u v =ᶠ[𝓝 x] u := by
  filter_upwards [eventually_lt_nhds hx] with y hy
  exact ite_eq_left hy

theorem above (hx : l < x) : paste l u v =ᶠ[𝓝 x] v := by
  filter_upwards [eventually_gt_nhds hx] with y hy
  exact right hy.le

theorem deriv (he : u l = v l) (h₁ : x ≤ l → HasDerivAt u d x) (h₂ : l ≤ x → HasDerivAt v d x) :
    HasDerivAt (paste l u v) d x := by
  rcases lt_trichotomy x l with h | rfl | h
  · exact (h₁ h.le).congr_of_eventuallyEq (below h)
  · have hl : HasDerivWithinAt (paste x u v) d (Iic x) x :=
      (h₁ le_rfl).hasDerivWithinAt.congr (fun _ hx => left hx he) (left le_rfl he)
    have hr : HasDerivWithinAt (paste x u v) d (Ici x) x :=
      (h₂ le_rfl).hasDerivWithinAt.congr (fun _ hx => right hx) (right le_rfl)
    exact (hl.union hr).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
  exact (h₂ h.le).congr_of_eventuallyEq (above h)

end paste

variable {c U M : ℝ → ℝ} {f : Flight.Family} {h : ℝ}

/-- A positive analytic front in the label of an unchanged kinetic tail. -/
structure Join (a b c U M : ℝ → ℝ) (f : Flight.Family) (E l h : ℝ) where
  mid : l ∈ Ioo 0 h
  force : c l = b l
  g : Flight.Family
  front : ∀ x ∈ Icc 0 l, Law g a c (E,x) ∧ 0 < D g (E,x)
  tail : ∀ x ∈ Ico 0 h, Law f a b (E,x) ∧ D f (E,x) = U x
  seam : (fun e => g (e,l)) =ᶠ[𝓝 E] fun e => f (e,l)
  launch : (fun e => g (e,0)) =ᶠ[𝓝 E] M
  positive : ∀ x ∈ Icc 0 h, 0 < U x
  ce : ContinuousOn (fun x => f (E,x)) (Icc 0 h)
  cd : ContinuousOn U (Icc 0 h)
  zero : f (E,h) = 0

namespace Join
variable (u : Join a b c U M f E l h) {x : ℝ}

def y := paste l (fun x => u.g (E,x)) (fun x => f (E,x))
def d := paste l (fun x => D u.g (E,x)) U
def k := paste l (fun x => A u.g (E,x)) (fun x => A f (E,x))

theorem agree : D u.g (E,l) = U l ∧ A u.g (E,l) = A f (E,l) := by
  have ht := u.tail _ (Ioo_subset_Ico_self u.mid)
  obtain ⟨h₁,h₂,_⟩ := jets (u.front _ (right_mem_Icc.mpr u.mid.1.le)).1.smooth u.seam
  obtain ⟨g₁,g₂,_⟩ := jets ht.1.smooth EventuallyEq.rfl
  exact ⟨(h₁.trans g₁.symm).trans ht.2,by rw [A,A,h₁,g₁,h₂,g₂]⟩

theorem left (hx : x ≤ l) : u.y x = u.g (E,x) ∧ u.d x = D u.g (E,x) ∧ u.k x = A u.g (E,x) :=
  ⟨paste.left hx u.seam.eq_of_nhds,paste.left hx u.agree.1,paste.left hx u.agree.2⟩

theorem right (hx : l ≤ x) : u.y x = f (E,x) ∧ u.d x = U x ∧ u.k x = A f (E,x) :=
  ⟨paste.right hx,paste.right hx,paste.right hx⟩

theorem first : u.y 0 = M E := (u.left u.mid.1.le).1.trans u.launch.eq_of_nhds

theorem last : u.y h = 0 := (u.right u.mid.2.le).1.trans u.zero

theorem jets : u.d 0 = deriv M E ∧ u.k 0 = iteratedDeriv 2 M E/deriv M E := by
  obtain ⟨h₁,h₂,_⟩ := Response.jets (u.front _ (left_mem_Icc.mpr u.mid.1.le)).1.smooth u.launch
  obtain ⟨_,hh,hv⟩ := u.left u.mid.1.le
  exact ⟨hh.trans h₁,by rw [hv,A,h₁,h₂]⟩

theorem pos (hx : x ∈ Ico 0 h) : 0 < u.y x := by
  rcases le_total x l with h | h
  · rw [(u.left h).1]; exact (u.front x ⟨hx.1,h⟩).1.pos
  rw [(u.right h).1]; exact (u.tail _ hx).1.pos

theorem dp (hx : x ∈ Icc 0 h) : 0 < u.d x := by
  rcases le_total x l with h | h
  · rw [(u.left h).2.1]; exact (u.front x ⟨hx.1,h⟩).2
  rw [(u.right h).2.1]; exact u.positive _ hx

theorem yd (hx : x ∈ Ico 0 h) : HasDerivAt u.y (a x*speed (u.y x)+paste l c b x) x := by
  apply paste.deriv u.seam.eq_of_nhds
  · intro hl
    rw [(u.left hl).1,paste.left hl u.force]
    exact (u.front _ ⟨hx.1,hl⟩).1.kinetic
  intro hl
  rw [(u.right hl).1,paste.right hl]
  exact (u.tail _ hx).1.kinetic

theorem dd (hx : x ∈ Ico 0 h) : HasDerivAt u.d (a x*(u.d x/speed (u.y x))) x := by
  apply paste.deriv u.agree.1
  · intro hl
    rw [(u.left hl).1,(u.left hl).2.1]
    exact (u.front _ ⟨hx.1,hl⟩).1.label
  intro hl
  rw [(u.right hl).1,(u.right hl).2.1,←(u.tail _ hx).2]
  apply (u.tail _ hx).1.label.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds (show x ∈ Ioo 0 h from ⟨u.mid.1.trans_le hl,hx.2⟩)] with t ht
  exact (u.tail _ (Ioo_subset_Ico_self ht)).2.symm

theorem kd (hx : x ∈ Ico 0 h) : HasDerivAt u.k (-a x*u.d x/speed (u.y x)^3) x := by
  apply paste.deriv u.agree.2
  · intro hl
    rw [(u.left hl).1,(u.left hl).2.1]
    have hd := u.front _ ⟨hx.1,hl⟩
    exact hd.1.logarithmic hd.2.ne'
  intro hl
  rw [(u.right hl).1,(u.right hl).2.1,←(u.tail _ hx).2]
  exact (u.tail _ hx).1.logarithmic (by rw [(u.tail _ hx).2]; exact (u.positive _ (Ico_subset_Icc_self hx)).ne')

theorem cont : ContinuousOn u.y (Icc 0 h) ∧ ContinuousOn u.d (Icc 0 h) := by
  constructor
  · intro x hx
    rcases hx.2.lt_or_eq with hh | rfl
    · exact (u.yd ⟨hx.1,hh⟩).continuousAt.continuousWithinAt
    exact (u.ce _ hx).congr_of_eventuallyEq (Filter.Eventually.filter_mono nhdsWithin_le_nhds (paste.above u.mid.2))
      (u.right u.mid.2.le).1
  intro x hx
  rcases hx.2.lt_or_eq with hh | rfl
  · exact (u.dd ⟨hx.1,hh⟩).continuousAt.continuousWithinAt
  exact (u.cd _ hx).congr_of_eventuallyEq (Filter.Eventually.filter_mono nhdsWithin_le_nhds (paste.above u.mid.2))
    (u.right u.mid.2.le).2.1

end Join

def extend (a b c : ℝ → ℝ) (l : ℝ) (M : ℝ → ℝ) := start a c l ∘ arrive a b l ∘ M

theorem unmodified {M : ℝ → ℝ} (hl : 0 ≤ l) (ha : ContinuousOn a (Icc 0 l))
    (u : Front a b l W) (he : u.u 0 = M E) : extend a b b l M E = M E := by
  rw [extend,Function.comp_apply,Function.comp_apply,←he,u.arrive hl ha,u.start hl ha]

theorem joined {G : ℝ → ℝ → ℝ} {s : ℝ} (hl : l ∈ Ioo 0 h) (ha : ContinuousOn a (Icc 0 l))
    (hb : G s l = b l) (ht : ∀ x ∈ Ico 0 h, Law f a b (E,x) ∧ D f (E,x) = U x)
    (he : (fun t => f (t,0)) =ᶠ[𝓝 E] M) (hp : ∀ x ∈ Icc 0 h, 0 < U x)
    (hc : ContinuousOn (fun x => f (E,x)) (Icc 0 h)) (hd : ContinuousOn U (Icc 0 h))
    (hz : f (E,h) = 0) {v : Front a (G s) l (f (E,l))} (d : Front.Data v) :
    Nonempty (Join a b (G s) U (extend a b (G s) l M) f E l h) := by
  let H := fun u => f (u,l)
  have ht' := ht l (Ioo_subset_Ico_self hl)
  have hs : ContDiffAt ℝ ω H E := ht'.1.smooth.comp E (contDiffAt_id.prodMk contDiffAt_const)
  have hh : 0 < deriv H E := by
    rw [(derivative_D ht'.1.smooth).deriv,ht'.2]
    exact hp _ (Ioo_subset_Icc_self hl)
  have hv := arrive_eq hl.1.le ha (fun x hx => (ht x ⟨hx.1,hx.2.trans_lt hl.2⟩).1) he
  refine ⟨⟨hl,hb,relabel d.f H,?_,ht,?_,?_,hp,hc,hd,hz⟩⟩
  · intro x hx
    obtain ⟨h₁,h₂⟩ := relabel_law (d.law x hx) hs
    exact ⟨h₁,h₂.symm ▸ mul_pos (d.positive _ hx) hh⟩
  · exact hs.continuousAt.tendsto.eventually d.last
  filter_upwards [hs.continuousAt.tendsto.eventually d.first,hv] with y hy hv
  exact hy.trans (congrArg (start a (G s) l) hv.symm)

end
end FourCycles.Shooting
