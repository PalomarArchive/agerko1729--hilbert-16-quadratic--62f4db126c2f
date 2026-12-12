module

public import FourCycles.Quarter
public import FourCycles.Traversal
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section

/-!
# The comparison surface of §13

The coordinates of a model are duration, turn slope and turn curvature.
The coordinates of its reading are duration, asymmetry and first response.
The inverse is only used in the open part of the physical model space.
-/

namespace FourCycles.Quarter

open Set Filter
open scoped Topology

noncomputable section

abbrev Data := ℝ × ℝ × ℝ

def e₀ : Data := (1,0,0)
def e₁ : Data := (0,1,0)
def e₂ : Data := (0,0,1)

def strict : Set Data := {u | u.2.1 < 1/4 ∧ 0 < u.2.2}

/-- Before inversion, all differential hypotheses refer to the
forward model. Compactness is only needed over regular readings. -/
structure Models where
  domain : Set Data
  z : Data → ℝ
  T : Data → ℝ
  G : Data → ℝ
  earlier : ∀ u ∈ domain, ∀ t ∈ Ioc 0 u.1, (t,u.2) ∈ domain
  shape : ∀ u ∈ domain, 0 < u.1 ∧ 0 < z u ∧ u.2.1 ≤ 1/4 ∧ 0 ≤ u.2.2
  interior : IsOpen (domain ∩ strict)
  z_smooth : ∀ u ∈ domain, ContDiffAt ℝ 2 z u
  T_smooth : ∀ u ∈ domain, ContDiffAt ℝ 2 T u
  G_smooth : ∀ u ∈ domain, ContDiffAt ℝ 2 G u
  unique : InjOn (fun u => (u.1,z u,T u)) domain
  det : ∀ u ∈ domain, fderiv ℝ z u e₁ * fderiv ℝ T u e₂ -
    fderiv ℝ z u e₂ * fderiv ℝ T u e₁ < 0
  curve : ∀ u ∈ domain, 0 < fderiv ℝ T u e₂
  compact : ∀ K : Set Data, IsCompact K → (∀ v ∈ K, 0 < v.1 ∧ 0 < v.2.1) →
    IsCompact {u ∈ domain | (u.1,z u,T u) ∈ K}
  first : ∀ u ∈ domain, fderiv ℝ T u e₀ = T u / (2*z u) - Response.B u.1 (z u)
  second : ∀ u ∈ domain, fderiv ℝ G u e₀ = G u / z u + Response.C u.1 (z u)

namespace Models

variable (m : Models) {u : Data}

def read (u : Data) : Data := (u.1, m.z u, m.T u)
def fit := Function.invFunOn m.read m.domain
def Λ (v : Data) := (m.fit v).2.1
def Γ (v : Data) := m.G (m.fit v)
def J (u : Data) := fderiv ℝ m.z u e₁ * fderiv ℝ m.T u e₂ -
    fderiv ℝ m.z u e₂ * fderiv ℝ m.T u e₁
def Jz (u : Data) := fderiv ℝ m.G u e₁ * fderiv ℝ m.T u e₂ -
    fderiv ℝ m.G u e₂ * fderiv ℝ m.T u e₁
def JT (u : Data) := fderiv ℝ m.z u e₁ * fderiv ℝ m.G u e₂ -
    fderiv ℝ m.z u e₂ * fderiv ℝ m.G u e₁

theorem fit_read (hu : u ∈ m.domain) : m.fit (m.read u) = u :=
  m.unique.leftInvOn_invFunOn hu

theorem smooth (hu : u ∈ m.domain) : ContDiffAt ℝ 2 m.read u :=
  contDiffAt_fst.prodMk ((m.z_smooth u hu).prodMk (m.T_smooth u hu))

private lemma eval3 (f : Data →L[ℝ] ℝ) (v : Data) :
    f v = v.1 * f e₀ + v.2.1 * f e₁ + v.2.2 * f e₂ := by
  have he : v = v.1 • e₀ + v.2.1 • e₁ + v.2.2 • e₂ := by ext <;> simp [e₀,e₁,e₂]
  conv_lhs => rw [he]
  simp only [map_add,map_smul,smul_eq_mul]

theorem diff (hu : u ∈ m.domain) (v : Data) :
    fderiv ℝ m.read u v = (v.1, fderiv ℝ m.z u v, fderiv ℝ m.T u v) := by
  have hz := ((m.z_smooth u hu).differentiableAt (by norm_num)).hasFDerivAt
  have ht := ((m.T_smooth u hu).differentiableAt (by norm_num)).hasFDerivAt
  have hh := (hasFDerivAt_fst (𝕜 := ℝ) (p := u)).prodMk (hz.prodMk ht)
  exact congrArg (fun f : Data →L[ℝ] Data => f v) hh.fderiv

theorem nonsingular (hu : u ∈ m.domain) : (fderiv ℝ m.read u).ker = ⊥ := by
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  change fderiv ℝ m.read u v = 0 at hv
  rw [m.diff hu v] at hv
  have h₀ : v.1 = 0 := congrArg Prod.fst hv
  have h₁ : fderiv ℝ m.z u v = 0 := congrArg (fun x : Data => x.2.1) hv
  have h₂ : fderiv ℝ m.T u v = 0 := congrArg (fun x : Data => x.2.2) hv
  rw [eval3,h₀,zero_mul,zero_add] at h₁ h₂
  have hneg : m.J u < 0 := m.det u hu
  have hx : m.J u * v.2.1 = 0 := by
    unfold J
    linear_combination fderiv ℝ m.T u e₂ * h₁ - fderiv ℝ m.z u e₂ * h₂
  have hy : m.J u * v.2.2 = 0 := by
    unfold J
    linear_combination fderiv ℝ m.z u e₁ * h₂ - fderiv ℝ m.T u e₁ * h₁
  exact Prod.ext h₀ (Prod.ext ((mul_eq_zero.mp hx).resolve_left hneg.ne)
    ((mul_eq_zero.mp hy).resolve_left hneg.ne))

theorem fit_regular (hu : u ∈ m.domain ∩ strict) :
    ContDiffAt ℝ 2 m.fit (m.read u) ∧
    ∀ᶠ v in 𝓝 (m.read u), m.fit v ∈ m.domain ∩ strict ∧ m.read (m.fit v) = v := by
  have hd := m.smooth hu.1
  let L := fderiv ℝ m.read u
  have hi : L.ker = ⊥ := m.nonsingular hu.1
  have hs : L.range = ⊤ :=
    LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hi))
  let e : Data ≃L[ℝ] Data := ContinuousLinearEquiv.ofBijective L hi hs
  have hh : HasFDerivAt m.read (e : Data →L[ℝ] Data) u :=
    (hd.differentiableAt (by norm_num)).hasFDerivAt
  have hn : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  let f := hd.localInverse hh hn
  have hf := hd.hasStrictFDerivAt' hh hn
  have h : ∀ᶠ v in 𝓝 (m.read u), f v ∈ m.domain ∩ strict ∧ m.read (f v) = v :=
    (hf.localInverse_tendsto.eventually (m.interior.mem_nhds hu)).and hf.eventually_right_inverse
  have he : m.fit =ᶠ[𝓝 (m.read u)] f := h.mono fun v hv =>
    (congrArg m.fit hv.2.symm).trans (m.fit_read hv.1.1)
  refine ⟨(hd.to_localInverse hh hn).congr_of_eventuallyEq he,?_⟩
  filter_upwards [he,h] with v hv hh
  rwa [hv]

theorem Λ_smooth (hu : u ∈ m.domain ∩ strict) : ContDiffAt ℝ 2 m.Λ (m.read u) :=
  (m.fit_regular hu).1.snd.fst

theorem Γ_smooth (hu : u ∈ m.domain ∩ strict) : ContDiffAt ℝ 2 m.Γ (m.read u) := by
  have hd := m.G_smooth u hu.1
  rw [←m.fit_read hu.1] at hd
  exact hd.comp _ (m.fit_regular hu).1

theorem Γ_read (hu : u ∈ m.domain) : m.Γ (m.read u) = m.G u := by rw [Γ,m.fit_read hu]
theorem Λ_read (hu : u ∈ m.domain) : m.Λ (m.read u) = u.2.1 := by rw [Λ,m.fit_read hu]

private theorem chain (hu : u ∈ m.domain ∩ strict) {U F : Data → ℝ}
    (hd : ContDiffAt ℝ 2 U (m.read u)) (he : ∀ v ∈ m.domain, U (m.read v) = F v)
    (d : Data) :
    fderiv ℝ U (m.read u) (d.1,fderiv ℝ m.z u d,fderiv ℝ m.T u d) = fderiv ℝ F u d := by
  have h := (hd.differentiableAt (by norm_num)).hasFDerivAt.comp u
    ((m.smooth hu.1).differentiableAt (by norm_num)).hasFDerivAt
  have hv : F =ᶠ[𝓝 u] U ∘ m.read :=
    (show ∀ᶠ v in 𝓝 u, v ∈ m.domain ∩ strict from m.interior.mem_nhds hu).mono fun v hv =>
      (he _ hv.1).symm
  rw [(h.congr_of_eventuallyEq hv).fderiv,ContinuousLinearMap.comp_apply,m.diff hu.1]

theorem Γ_chain (hu : u ∈ m.domain ∩ strict) (d : Data) :
    fderiv ℝ m.Γ (m.read u) (d.1,fderiv ℝ m.z u d,fderiv ℝ m.T u d) = fderiv ℝ m.G u d :=
  m.chain hu (m.Γ_smooth hu) (fun _ hv => m.Γ_read hv) d

theorem Λ_chain (hu : u ∈ m.domain ∩ strict) (d : Data) :
    fderiv ℝ m.Λ (m.read u) (d.1,fderiv ℝ m.z u d,fderiv ℝ m.T u d) = d.2.1 := by
  rw [m.chain hu (m.Λ_smooth hu) (fun _ hv => m.Λ_read hv) d]
  exact congrArg (fun f : Data →L[ℝ] ℝ => f d)
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := u)).fst.fderiv)

private theorem cramer (L : Data →L[ℝ] ℝ) {a b : ℝ} (hu : u ∈ m.domain)
    (h₁ : L (0,fderiv ℝ m.z u e₁,fderiv ℝ m.T u e₁) = a)
    (h₂ : L (0,fderiv ℝ m.z u e₂,fderiv ℝ m.T u e₂) = b) :
    L e₁ = (a * fderiv ℝ m.T u e₂ - b * fderiv ℝ m.T u e₁) / m.J u ∧
    L e₂ = (fderiv ℝ m.z u e₁ * b - fderiv ℝ m.z u e₂ * a) / m.J u := by
  rw [eval3] at h₁ h₂
  simp only [zero_mul,zero_add] at h₁ h₂
  have hn : m.J u ≠ 0 := (m.det u hu).ne
  constructor
  · rw [eq_div_iff hn,J]
    linear_combination fderiv ℝ m.T u e₂ * h₁ - fderiv ℝ m.T u e₁ * h₂
  · rw [eq_div_iff hn,J]
    linear_combination fderiv ℝ m.z u e₁ * h₂ - fderiv ℝ m.z u e₂ * h₁

theorem Γ_derivatives (hu : u ∈ m.domain ∩ strict) :
    fderiv ℝ m.Γ (m.read u) e₁ = m.Jz u / m.J u ∧
    fderiv ℝ m.Γ (m.read u) e₂ = m.JT u / m.J u :=
  m.cramer _ hu.1 (m.Γ_chain hu e₁) (m.Γ_chain hu e₂)

theorem Λ_derivative (hu : u ∈ m.domain ∩ strict) :
    fderiv ℝ m.Λ (m.read u) e₁ = fderiv ℝ m.T u e₂ / m.J u := by
  have h := (m.cramer _ hu.1 (m.Λ_chain hu e₁) (m.Λ_chain hu e₂)).1
  simpa [e₁,e₂] using h

theorem Λ_neg (hu : u ∈ m.domain ∩ strict) : fderiv ℝ m.Λ (m.read u) e₁ < 0 := by
  rw [m.Λ_derivative hu]
  exact div_neg_of_pos_of_neg (m.curve u hu.1) (m.det u hu.1)

theorem transport (hu : u ∈ m.domain ∩ strict) :
    fderiv ℝ m.Γ (m.read u) (1,fderiv ℝ m.z u e₀,m.T u / (2*m.z u)-Response.B u.1 (m.z u)) =
      m.Γ (m.read u) / m.z u + Response.C u.1 (m.z u) := by
  rw [←m.first u hu.1,m.Γ_read hu.1,←m.second u hu.1]
  exact m.Γ_chain hu e₀

theorem surface (hu : u ∈ m.domain ∩ strict) :
    ∃ Z : ℝ → ℝ, DifferentiableAt ℝ Z (m.z u) ∧ Z (m.z u) = fderiv ℝ m.z u e₀ ∧
      ∀ᶠ w in 𝓝 (m.z u),
        fderiv ℝ m.Γ (u.1,w,m.T u) (1, Z w, m.T u / (2*w)-Response.B u.1 w) =
          m.Γ (u.1,w,m.T u) / w + Response.C u.1 w := by
  let k := fun w : ℝ => (u.1, w, m.T u)
  let Z := fun w => fderiv ℝ m.z (m.fit (k w)) e₀
  have hk : ContDiff ℝ 2 k := contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)
  have he := m.fit_read hu.1
  have hr := m.fit_regular hu
  have hf : ContDiffAt ℝ 2 (m.fit ∘ k) (m.z u) := hr.1.comp (m.z u) hk.contDiffAt
  have hd : ContDiffAt ℝ 1 (fun v => fderiv ℝ m.z v e₀) u :=
    ((m.z_smooth u hu.1).fderiv_right (by norm_num)).clm_apply contDiffAt_const
  rw [←he] at hd
  have hc : ContDiffAt ℝ 1 Z (m.z u) := hd.comp (m.z u) (hf.of_le (by norm_num))
  refine ⟨Z,hc.differentiableAt (by norm_num),congrArg (fun v => fderiv ℝ m.z v e₀) he,?_⟩
  filter_upwards [(hk.continuous.tendsto (m.z u)).eventually hr.2] with w hw
  have ht := m.transport hw.1
  have h₀ : (m.fit (k w)).1 = u.1 := by
    have hv := congrArg Prod.fst hw.2
    exact hv
  have h₁ : m.z (m.fit (k w)) = w := congrArg (fun v : Data => v.2.1) hw.2
  have h₂ : m.T (m.fit (k w)) = m.T u := congrArg (fun v : Data => v.2.2) hw.2
  rw [hw.2,h₀,h₁,h₂] at ht
  exact ht

theorem earlier_strict (hu : u ∈ m.domain ∩ strict) {t : ℝ} (ht : t ∈ Ioc 0 u.1) :
    (t,u.2) ∈ m.domain ∩ strict := ⟨m.earlier u hu.1 t ht,hu.2⟩

theorem direction {F : Data → ℝ} (hF : ContDiffAt ℝ 2 F u) :
    HasDerivAt (fun t => F (t,u.2)) (fderiv ℝ F u e₀) u.1 :=
  (hF.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt u.1
    ((hasDerivAt_id' u.1).prodMk (hasDerivAt_const u.1 u.2))

theorem dz (hu : u ∈ m.domain) :
    HasDerivAt (fun t => m.z (t,u.2)) (fderiv ℝ m.z u e₀) u.1 :=
  direction (m.z_smooth u hu)

theorem dT (hu : u ∈ m.domain) :
    HasDerivAt (fun t => m.T (t,u.2)) (m.T u / (2*m.z u)-Response.B u.1 (m.z u)) u.1 := by
  rw [←m.first u hu]
  exact direction (m.T_smooth u hu)

theorem along (hu : u ∈ m.domain ∩ strict) :
    HasDerivAt (fun t => m.Λ (m.read (t,u.2))) 0 u.1 ∧
    HasDerivAt (fun t => m.Γ (m.read (t,u.2)))
      (m.Γ (m.read u) / m.z u + Response.C u.1 (m.z u)) u.1 := by
  have hf : ∀ᶠ t in 𝓝 u.1, (t,u.2) ∈ m.domain ∩ strict :=
    ((continuous_id.prodMk continuous_const).tendsto u.1).eventually (m.interior.mem_nhds hu)
  constructor
  · exact (hasDerivAt_const u.1 u.2.1).congr_of_eventuallyEq (hf.mono fun _ hv => m.Λ_read hv.1)
  · rw [m.Γ_read hu.1,←m.second u hu.1]
    exact (direction (m.G_smooth u hu.1)).congr_of_eventuallyEq (hf.mono fun _ hv => m.Γ_read hv.1)

/-- Forward-form estimates for the sign of the second response.
These involve only derivatives of the model, not of the inverse. -/
structure Estimates (m : Models) : Prop where
  short : ∀ u ∈ m.domain ∩ strict, Tendsto (fun t => m.Jz (t,u.2) / m.J (t,u.2) / t^2)
    (𝓝[>] 0) (𝓝 64)
  zero : ∀ u ∈ m.domain ∩ strict, m.Jz u = 0 →
    Nonempty (ZeroData u.1 (m.z u) (m.T u) (m.G u) (m.JT u / m.J u))

def freeze (he : m.Estimates) (hu : u ∈ m.domain ∩ strict) : Frozen m.Γ u.1 where
  z := fun t => m.z (t,u.2)
  T := fun t => m.T (t,u.2)
  dz := fun _ h => (m.dz (m.earlier_strict hu h).1).differentiableAt
  dT := fun _ h => m.dT (m.earlier_strict hu h).1
  dG := (m.along hu).2
  short := by
    apply (he.short u hu).congr'
    filter_upwards [Ioc_mem_nhdsGT (m.shape _ hu.1).1] with t ht
    rw [←(m.Γ_derivatives (m.earlier_strict hu ht)).1]
    rfl
  smooth := fun _ h => m.Γ_smooth (m.earlier_strict hu h)
  surface := by
    intro t ht _
    have hh := m.earlier_strict hu ht
    obtain ⟨Z,hZ,hd,hs⟩ := m.surface hh
    exact ⟨Z,hZ,hd.trans (m.dz hh.1).deriv.symm,hs⟩
  estimates := by
    intro t ht hz
    have hh := m.earlier_strict hu ht
    have hd := m.Γ_derivatives hh
    have hv := hd.1.symm.trans hz
    have hn : m.J (t,u.2) ≠ 0 := (m.det _ hh.1).ne
    have h₀ := he.zero _ hh ((div_eq_zero_iff.mp hv).resolve_right hn)
    rw [←m.Γ_read hh.1,←hd.2] at h₀
    exact h₀

end Models

end
end FourCycles.Quarter
