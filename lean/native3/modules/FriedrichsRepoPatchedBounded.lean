import FriedrichsPatchedSixEnergy
import FriedrichsRepoExactTruncationsUniform
import FriedrichsActualFinitePatch
import FriedrichsExactCompactRange
import FriedrichsTruncationLp
import FriedrichsRepoAllJetLimits
import FriedrichsRepoLimitDerivatives
import FriedrichsCylinderLimitC1
import FriedrichsLimitClass
import FriedrichsSmoothBootstrap

namespace Cusp.LocalConstruction
open MeasureTheory Set Strip Cusp.Chain Cusp.Cartesian
open scoped ContDiff NNReal ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 1900
variable {p q r : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [ProperSpace E] [FiniteDimensional ℝ E]
  [SecondCountableTopology (E →L[ℝ] E)]
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))

open Filter
open scoped Topology
set_option maxHeartbeats 1650000

theorem repo_patched_cylinder_six_energy_uniform
    (hr : 0 < r) (hp : r ≤ p/2) (hq : r ≤ q/2)
    {R₀ : ℝ} (hR₀ : 0 < R₀) (period : Fin 2 → ℝ) (hper : ∀ j, 0 < period j)
    (hp' : p = period 0) (hq' : q = period 1)
    (A₁ : E → E →L[ℝ] E) (D : Fin 2 → E → E →L[ℝ] E)
    (Q : E → Cusp.LocalEnergy.Form E)
    (sys : Cusp.Branch.Symmetric A₁ D Q univ)
    {A : Fin 3 → E → E →L[ℝ] E} (hAD : A = Fin.cases A₁ D)
    (f : Cylinder3 p q → E) (hf : AEStronglyMeasurable f volume) (hfs : ContDiff ℝ ∞ (f ∘ cover3))
    (K L : Fin 3 → ℝ≥0)
    (hA : ∀ j, LipschitzWith (L j) (A j)) (hK : ∀ j z, ‖A j z‖ ≤ K j)
    (hAs : ∀ j, ContDiff ℝ ∞ (A j))
    (b : Fin 3 → L2Cylinder p q E)
    (hb : ∀ j, (⇑(b j) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax [j] f)
    (B : E → E →L[ℝ] E) (hB : ContDiff ℝ 1 B) (K₀ L₀ : ℝ≥0)
    (hK₀ : ∀ y, ‖B y‖ ≤ K₀) (hL₀ : LipschitzWith L₀ B)
    (B₀ : E →L[ℝ] E) (hsupp : HasCompactSupport (fun y => B y - B₀))
    {c : ℝ} (hc : 0 < c) (hCo : ∀ y v, c * ‖v‖^2 ≤ ⟪B y v,v⟫_ℝ)
    (hBS : ∀ y v w, ⟪B y v,w⟫_ℝ = ⟪v,B y w⟫_ℝ)
    (hBA : ∀ j y v w, ⟪(B y).comp (A j y) v,w⟫_ℝ = ⟪v,(B y).comp (A j y) w⟫_ℝ)
    (hF : ∀ β, β ≠ [] → MemLp (cylinderJet ax β f) 2 volume)
    (hFb : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ β, β.length ≤ n → ∀ x, ‖cylinderJet ax β f x‖ ≤ C)
    (M : ℝ) (F : ℝ) (hF₀ : ∀ x, ‖f x‖ ≤ F) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ T : ℝ, 0 ≤ T ∧
      ∀ (u₀ : Cylinder3 p q → E), ContDiff ℝ ∞ (u₀ ∘ cover3) →
      (∀ α, α.length ≤ 6 → MemLp (cylinderJet ax α u₀) 2 volume) →
      (∑ α ∈ StripNorm.words (Fin 3) 6, (eLpNorm (cylinderJet ax α u₀) 2 volume).toReal) ≤ M →
      ∃ U : ℝ × Cylinder3 p q → E,
        let s := Ioo (-(τ/4)) (τ/4)
        let g := fun (z : ℝ × Point 2) => U (z.1,cover3 z.2)
        ContDiffOn ℝ ∞ g (s ×ˢ univ) ∧ (∀ x, U (0,x) = f x + u₀ x) ∧
        (∀ t ∈ s, ∀ y : Point 2, fderiv ℝ g (t,y) (1,0) +
          ∑ j : Fin 3, A j (g (t,y)) (fderiv ℝ g (t,y) (0,ax j)) = 0) ∧
        (∀ t ∈ s, Integrable (trueSixDensity (fun x => U (t,x) - f x)) ∧
          ∫ x, trueSixDensity (fun y => U (t,y) - f y) x ≤ T) := by
  obtain ⟨τ,hτ,T,hT,hFun⟩ := repo_patched_cylinder_solution_uniform hr hp hq hR₀ period hper hp' hq'
    A₁ D Q sys hAD f hf hfs K L hA hK hAs b hb B hB K₀ L₀ hK₀ hL₀ B₀ hsupp hc hCo hBS hBA hF hFb M F hF₀
  refine ⟨τ,hτ,T,hT,fun u₀ hu₀ hJ₀ hM₀ => ?_⟩
  obtain ⟨U,V,J,hUs,hU0,hUe,hJ,hRep,hEqual⟩ := hFun u₀ hu₀ hJ₀ hM₀
  refine ⟨U,hUs,hU0,hUe,fun t ht => ?_⟩
  exact actual_patch_six_bound U V f J t T hT (fun n β _ => hRep n t ht β)
    (fun n => hJ n t ht) (hEqual t ht)

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.repo_patched_cylinder_six_energy_uniform
