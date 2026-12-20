import Mathlib.Algebra.Module.BigOperators
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Section 4. The physical equation in the state coordinate

We work in a local lift of the torus. The inverse chart is given near one
point. Its differential and the evolution of its values are derived below.
No derivatives of the coefficient matrices or eigenvectors are required.
-/

namespace Cusp.Chart

noncomputable section

open Filter
open scoped Topology

/-- The second coordinate is x in physical variables and a on the graph. -/
abbrev Coord (ι : Type*) := ℝ × ℝ × (ι → ℝ)

def et (ι : Type*) : Coord ι := (1, 0, 0)
def ex (ι : Type*) : Coord ι := (0, 1, 0)

variable {ι V : Type*}

def ey (i : ι) : Coord ι := by
  classical
  exact (0, 0, fun j => if j = i then 1 else 0)

def graph (φ : Coord ι → ℝ) (z : Coord ι) : Coord ι :=
  (z.1, φ z, z.2.2)

variable [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Differential of the map from graph coordinates to physical coordinates. -/
def jac (P : Coord ι →L[ℝ] ℝ) : Coord ι →L[ℝ] Coord ι :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × (ι → ℝ))).prod
    (P.prod ((ContinuousLinearMap.snd ℝ ℝ (ι → ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × (ι → ℝ)))))

variable {φ : Coord ι → ℝ} {u : Coord ι → V} {p : Coord ι}
  {P : Coord ι →L[ℝ] ℝ} {A : Coord ι →L[ℝ] V}
  {ℓ : V →L[ℝ] ℝ} {star : V}

theorem graph_deriv (hφ : HasFDerivAt φ P p) :
    HasFDerivAt (graph φ) (jac P) p := by
  have hid := hasFDerivAt_id (𝕜 := ℝ) p
  exact hid.fst.prodMk (hφ.prodMk hid.snd.snd)

theorem pullback_deriv (hφ : HasFDerivAt φ P p) (hu : HasFDerivAt u A (graph φ p)) :
    HasFDerivAt (u ∘ graph φ) (A.comp (jac P)) p :=
  hu.comp p (graph_deriv hφ)

/-- Chain rule on an arbitrary differentiable curve in graph coordinates. -/
theorem along_curve (hφ : HasFDerivAt φ P p) (hu : HasFDerivAt u A (graph φ p))
    {c : ℝ → Coord ι} {s : ℝ} {v : Coord ι}
    (hc : HasDerivAt c v s) (hp : c s = p) :
    HasDerivAt (φ ∘ c) (P v) s ∧
      HasDerivAt ((u ∘ graph φ) ∘ c) (A (v.1, P v, v.2.2)) s :=
  ⟨hφ.comp_hasDerivAt_of_eq s hc hp.symm,
    (pullback_deriv hφ hu).comp_hasDerivAt_of_eq s hc hp.symm⟩

omit [Fintype ι] in
theorem chain_a (P : Coord ι →L[ℝ] ℝ) (A : Coord ι →L[ℝ] V) :
    A (jac P (ex ι)) = P (ex ι) • A (ex ι) := by
  rw [← map_smul]
  have h : jac P (ex ι) = P (ex ι) • ex ι := by
    change (0, P (ex ι), (0 : ι → ℝ)) = _
    simp [ex]
  rw [h]

omit [Fintype ι] in
theorem chain_t (P : Coord ι →L[ℝ] ℝ) (A : Coord ι →L[ℝ] V) :
    A (jac P (et ι)) = A (et ι) + P (et ι) • A (ex ι) := by
  rw [← map_smul, ← map_add]
  have h : jac P (et ι) = et ι + P (et ι) • ex ι := by
    change ((1 : ℝ), P (et ι), (0 : ι → ℝ)) = _
    simp [et, ex]
  rw [h]

omit [Fintype ι] in
theorem chain_y (P : Coord ι →L[ℝ] ℝ) (A : Coord ι →L[ℝ] V) (i : ι) :
    A (jac P (ey i)) = A (ey i) + P (ey i) • A (ex ι) := by
  rw [← map_smul, ← map_add]
  have h : jac P (ey i) = ey i + P (ey i) • ex ι := by
    change ((0 : ℝ), P (ey i), (ey i).2.2) = _
    simp [ey, ex]
  rw [h]

/-- Differentiate the local inverse identity in all directions at once. -/
theorem label_deriv (hφ : HasFDerivAt φ P p) (hu : HasFDerivAt u A (graph φ p))
    (hlabel : ∀ᶠ z in 𝓝 p, ℓ (u (graph φ z) - star) = z.2.1) (v : Coord ι) :
    ℓ (A (jac P v)) = v.2.1 := by
  have h := ℓ.hasFDerivAt.comp p ((pullback_deriv hφ hu).sub_const star)
  have he : (fun z : Coord ι => z.2.1) =ᶠ[𝓝 p]
      (ℓ ∘ fun z => (u ∘ graph φ) z - star) := hlabel.mono fun _ h' => h'.symm
  have hd := (h.congr_of_eventuallyEq he).unique (hasFDerivAt_id (𝕜 := ℝ) p).snd.fst
  exact congrArg (fun L : Coord ι →L[ℝ] ℝ => L v) hd

theorem reciprocal (hφ : HasFDerivAt φ P p) (hu : HasFDerivAt u A (graph φ p))
    (hlabel : ∀ᶠ z in 𝓝 p, ℓ (u (graph φ z) - star) = z.2.1) :
    P (ex ι) * ℓ (A (ex ι)) = 1 := by
  have h := label_deriv hφ hu hlabel (ex ι)
  rw [chain_a, map_smul, smul_eq_mul] at h
  exact h

/-- The spatial derivative of the physical state, with time held fixed. -/
def spatial (A : Coord ι →L[ℝ] V) : (ℝ × (ι → ℝ)) →L[ℝ] V :=
  A.comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × (ι → ℝ)))

theorem spatial_deriv {q : Coord ι} (hu : HasFDerivAt u A q) :
    HasFDerivAt (fun z => u (q.1, z)) (spatial A) q.2 := by
  have hin : HasFDerivAt (fun z : ℝ × (ι → ℝ) => (q.1, z))
      (ContinuousLinearMap.inr ℝ ℝ (ℝ × (ι → ℝ))) q.2 :=
    (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) q.2)
  exact hu.comp q.2 hin

/-- Compression forces growth already in the normal derivative. -/
theorem gradient_lower (hφ : HasFDerivAt φ P p) (hu : HasFDerivAt u A (graph φ p))
    (hlabel : ∀ᶠ z in 𝓝 p, ℓ (u (graph φ z) - star) = z.2.1)
    (hpos : 0 < ℓ (A (ex ι))) :
    0 < P (ex ι) ∧ 1 / (‖ℓ‖ * P (ex ι)) ≤ ‖A (ex ι)‖ ∧
      ‖A (ex ι)‖ ≤ ‖spatial A‖ := by
  have hr := reciprocal hφ hu hlabel
  have hJ : 0 < P (ex ι) := by
    rw [eq_inv_of_mul_eq_one_left hr]
    exact inv_pos.mpr hpos
  have hl : 0 < ‖ℓ‖ := norm_pos_iff.mpr fun h => by simp [h] at hpos
  refine ⟨hJ, (div_le_iff₀ (mul_pos hl hJ)).mpr ?_, ?_⟩
  · calc
      1 = P (ex ι) * ‖ℓ (A (ex ι))‖ := by rw [Real.norm_eq_abs, abs_of_pos hpos, hr]
      _ ≤ P (ex ι) * (‖ℓ‖ * ‖A (ex ι)‖) :=
        mul_le_mul_of_nonneg_left (ℓ.le_opNorm _) hJ.le
      _ = _ := by ring
  · have hn : ‖((1 : ℝ), (0 : ι → ℝ))‖ = 1 := by simp [Prod.norm_def]
    have h := (spatial A).le_opNorm ((1 : ℝ), (0 : ι → ℝ))
    rw [hn, mul_one] at h
    exact h

/-! The matrices are evaluated at the physical point. -/

def shifted (C : V →ₗ[ℝ] V) (D : ι → V →ₗ[ℝ] V) (K : ι → ℝ) (Λ : ℝ) :
    V →ₗ[ℝ] V := C - (∑ i, K i • D i) - Λ • LinearMap.id

def regular (F R : V) (J : ℝ) : V := J⁻¹ • (F - R)

theorem split_normal {F R ux : V} {J : ℝ} (hF : F = J • ux)
    (hlF : ℓ F = 1) (hlR : ℓ R = 1) :
    ℓ (regular F R J) = 0 ∧ F = R + J • regular F R J ∧
      ux = J⁻¹ • R + regular F R J := by
  have hn : J ≠ 0 := fun h => by simp [hF, h] at hlF
  refine ⟨by simp [regular, hlF, hlR], ?_, ?_⟩
  · rw [regular, smul_smul, mul_inv_cancel₀ hn, one_smul]
    abel
  · rw [regular, ← smul_add, show R + (F - R) = F by abel, hF, smul_smul, inv_mul_cancel₀ hn, one_smul]

/-- G uses the regular part of the normal derivative and graph derivatives
in the transverse directions. -/
def source (M : V →ₗ[ℝ] V) (D : ι → V →ₗ[ℝ] V) (Vr : V) (W : ι → V) : V :=
  M Vr + ∑ i, D i (W i)

theorem balance {C : V →ₗ[ℝ] V} {D : ι → V →ₗ[ℝ] V} {K : ι → ℝ}
    {Λ r : ℝ} {R Vr ux ut : V} {uy : ι → V}
    (heig : shifted C D K Λ R = 0) (hsplit : ux = r • R + Vr)
    (hpde : ut + C ux + ∑ i, D i (uy i) = 0) (b : ℝ) :
    (ut + b • ux) +
      source (shifted C D K Λ) D Vr (fun i => uy i + K i • ux) +
      (Λ - b) • ux = 0 := by
  have hreg : shifted C D K Λ Vr = shifted C D K Λ ux := by
    conv => rhs; rw [hsplit, map_add, map_smul, heig, smul_zero, zero_add]
  rw [source, hreg, sub_smul]
  simp only [shifted, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.id_apply, map_add, map_smul, Finset.sum_add_distrib]
  rw [← hpde]
  abel

/-- Applying the fixed label to the balance determines the position speed.
Substituting that speed gives the equation for the state on the level. -/
theorem solve_balance {Ut F ux G : V} {Λ b J : ℝ}
    (hUt : ℓ Ut = 0) (hF : F = J • ux) (hlF : ℓ F = 1)
    (hb : Ut + G + (Λ - b) • ux = 0) :
    let σ := -ℓ G
    b = Λ - J * σ ∧ Ut = (-σ) • F - G := by
  let σ := -ℓ G
  have hr : J * ℓ ux = 1 := by rw [hF, map_smul, smul_eq_mul] at hlF; exact hlF
  have h := congrArg ℓ hb
  rw [map_add, map_add, hUt, zero_add, map_smul, smul_eq_mul, map_zero] at h
  have hs : (Λ - b) * ℓ ux = σ := eq_neg_of_add_eq_zero_right h
  have hdiff : Λ - b = J * σ := calc
    Λ - b = (Λ - b) * (J * ℓ ux) := by rw [hr, mul_one]
    _ = J * ((Λ - b) * ℓ ux) := by ring
    _ = J * σ := by rw [hs]
  refine ⟨by rw [← hdiff, sub_sub_cancel], ?_⟩
  rw [hdiff, mul_comm J, mul_smul, ← hF] at hb
  change Ut = (-σ) • F - G
  rw [neg_smul, ← eq_neg_of_add_eq_zero_left hb]
  abel

/-- The transverse slopes and the matrix M are evaluated from the actual
position differential. -/
def normal (C : V →ₗ[ℝ] V) (D : ι → V →ₗ[ℝ] V) (P : Coord ι →L[ℝ] ℝ)
    (Λ : ℝ) : V →ₗ[ℝ] V := shifted C D (fun i => P (ey i)) Λ

def forcing (C : V →ₗ[ℝ] V) (D : ι → V →ₗ[ℝ] V)
    (P : Coord ι →L[ℝ] ℝ) (A : Coord ι →L[ℝ] V) (Λ : ℝ) (R : V) : V :=
  source (normal C D P Λ) D (regular (A (jac P (ex ι))) R (P (ex ι)))
    (fun i => A (jac P (ey i)))

variable {C : V →ₗ[ℝ] V} {D : ι → V →ₗ[ℝ] V} {R : V} {Λ : ℝ}

/-- Equation (val) follows from the physical PDE, the local inverse identity
and a normalized eigenvector. No graph evolution equation is assumed. -/
theorem evolution (hφ : HasFDerivAt φ P p) (hu : HasFDerivAt u A (graph φ p))
    (hlabel : ∀ᶠ z in 𝓝 p, ℓ (u (graph φ z) - star) = z.2.1)
    (hpde : A (et ι) + C (A (ex ι)) + ∑ i, D i (A (ey i)) = 0)
    (heig : normal C D P Λ R = 0) (hlR : ℓ R = 1) :
    let F := A (jac P (ex ι))
    let G := forcing C D P A Λ R
    let σ := -ℓ G
    P (et ι) = Λ - P (ex ι) * σ ∧ A (jac P (et ι)) = (-σ) • F - G := by
  have hlF : ℓ (A (jac P (ex ι))) = 1 := label_deriv hφ hu hlabel (ex ι)
  have hUt : ℓ (A (jac P (et ι))) = 0 := label_deriv hφ hu hlabel (et ι)
  have hx := (split_normal (chain_a P A) hlF hlR).2.2
  apply solve_balance hUt (chain_a P A) hlF
  unfold forcing normal
  rw [chain_t]
  simp only [chain_y]
  exact balance (K := fun i => P (ey i)) (uy := fun i => A (ey i)) heig hx hpde (P (et ι))

/-- A fixed label gives (val), and a label moving at speed σ gives
the transport equations. Both conclusions concern actual curve derivatives. -/
theorem evolution_along_curve (hφ : HasFDerivAt φ P p) (hu : HasFDerivAt u A (graph φ p))
    (hlabel : ∀ᶠ z in 𝓝 p, ℓ (u (graph φ z) - star) = z.2.1)
    (hpde : A (et ι) + C (A (ex ι)) + ∑ i, D i (A (ey i)) = 0)
    (heig : normal C D P Λ R = 0) (hlR : ℓ R = 1)
    {c : ℝ → Coord ι} {s r : ℝ} (hc : HasDerivAt c (et ι + r • ex ι) s) (hp : c s = p) :
    let F := A (jac P (ex ι))
    let G := forcing C D P A Λ R
    let σ := -ℓ G
    HasDerivAt (φ ∘ c) (Λ + (r - σ) * P (ex ι)) s ∧
      HasDerivAt ((u ∘ graph φ) ∘ c) ((r - σ) • F - G) s := by
  obtain ⟨hb, ht⟩ := evolution hφ hu hlabel hpde heig hlR
  have h₁ := hφ.comp_hasDerivAt_of_eq s hc hp.symm
  have h₂ := (pullback_deriv hφ hu).comp_hasDerivAt_of_eq s hc hp.symm
  rw [map_add, map_smul, smul_eq_mul, hb] at h₁
  rw [ContinuousLinearMap.comp_apply, map_add, map_smul, map_add, map_smul, ht] at h₂
  constructor
  · convert h₁ using 1
    ring
  · convert h₂ using 1
    simp only [sub_smul, neg_smul]
    abel

/-- Actual time derivatives at fixed a and y, without assuming the
existence or the derivative of a parametrizing curve. -/
theorem fixed_label (hφ : HasFDerivAt φ P p) (hu : HasFDerivAt u A (graph φ p))
    (hlabel : ∀ᶠ z in 𝓝 p, ℓ (u (graph φ z) - star) = z.2.1)
    (hpde : A (et ι) + C (A (ex ι)) + ∑ i, D i (A (ey i)) = 0)
    (heig : normal C D P Λ R = 0) (hlR : ℓ R = 1) :
    let F := A (jac P (ex ι))
    let G := forcing C D P A Λ R
    let σ := -ℓ G
    HasDerivAt (fun t => φ (t, p.2)) (Λ - P (ex ι) * σ) p.1 ∧
      HasDerivAt (fun t => u (graph φ (t, p.2))) ((-σ) • F - G) p.1 := by
  obtain ⟨hb, ht⟩ := evolution hφ hu hlabel hpde heig hlR
  have hc : HasDerivAt (fun t : ℝ => (t, p.2)) (et ι) p.1 :=
    (hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)
  have h₁ := hφ.comp_hasDerivAt_of_eq p.1 hc rfl
  have h₂ := (pullback_deriv hφ hu).comp_hasDerivAt_of_eq p.1 hc rfl
  rw [hb] at h₁
  rw [ContinuousLinearMap.comp_apply, ht] at h₂
  exact ⟨h₁, h₂⟩

end

end Cusp.Chart
