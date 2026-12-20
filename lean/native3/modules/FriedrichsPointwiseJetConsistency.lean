import FriedrichsRepoHighLow
import FriedrichsSmoothRepresentative
import FriedrichsPointwiseConsistency

namespace Cusp.LocalConstruction
open MeasureTheory Set Strip
open scoped ContDiff NNReal
noncomputable section
variable {p q r : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))

omit [CompleteSpace E] in
theorem repo_smooth_jet_commutes_pointwise
    (hr : 0 < r) (i : ℕ) (hp : r ≤ p/2) (hq : r ≤ q/2)
    (u : Cylinder3 p q → E) (hu : ContDiff ℝ ∞ (u ∘ cover3))
    (U : L2Cylinder p q E) (hU : (⇑U : Cylinder3 p q → E) =ᵐ[volume] u)
    (m : ℕ) (W : List (Fin 3) → L2Cylinder p q E)
    (hW : ∀ β, β.length ≤ m → (⇑(W β) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax β u)
    (α : List (Fin 3)) (hα : α.length ≤ m) :
    cylinderJet ax α (coveredKernel (Cusp.Cartesian.kernel hr i) U) =
      coveredKernel (Cusp.Cartesian.kernel hr i) (cylinderJet ax α u) := by
  let b := Cusp.Cartesian.smoothingBump 2 hr i
  let k := Cusp.Cartesian.kernel (n := 2) hr i
  have hkc : HasCompactSupport k := b.hasCompactSupport_normed
  have hks := repoKernel_tsupport_cell hr i hp hq
  have hk : ContDiff ℝ ∞ k := b.contDiff_normed
  have hzero : ∀ x ∉ kernelCell p q, k x = 0 :=
    fun x hx => image_eq_zero_of_nmem_tsupport (fun hz => hx (hks hz))
  have e := repo_smoothed_spatial_jet_class hr i hp hq u hu U hU m W hW α hα
  have e' := compactKernel_ae k hk.continuous hkc hks (W α)
  have he : coveredKernel k (W α) = coveredKernel k (cylinderJet ax α u) :=
    funext fun x => coveredKernel_congr k hzero _ _ (hW α hα) x
  rw [← he]
  exact eq_of_smooth_cylinder_ae _ _
    (cylinderJet_comp_cover_smooth ax α _ (coveredKernel_contDiff hkc hk (Lp.memLp U)))
    (coveredKernel_contDiff hkc hk (Lp.memLp (W α))) (e.symm.trans e')

/-- Pointwise consistency at any spatial jet for which the next order
is bounded. The radius factor does not depend on the L² norms. -/
theorem repo_smoothed_jet_uniform_error
    (hr : 0 < r) (i : ℕ) (hp : r ≤ p/2) (hq : r ≤ q/2)
    (u : Cylinder3 p q → E) (hu : ContDiff ℝ ∞ (u ∘ cover3))
    (U : L2Cylinder p q E) (hU : (⇑U : Cylinder3 p q → E) =ᵐ[volume] u)
    (m : ℕ) (W : List (Fin 3) → L2Cylinder p q E)
    (hW : ∀ β, β.length ≤ m → (⇑(W β) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax β u)
    (α : List (Fin 3)) (hα : α.length ≤ m) (M : ℝ≥0)
    (hM : ∀ j x, ‖cylinderJet ax (α++[j]) u x‖ ≤ M) (x : Cylinder3 p q) :
    ‖cylinderJet ax α (coveredKernel (Cusp.Cartesian.kernel hr i) U) x - cylinderJet ax α u x‖ ≤
      3*(M:ℝ)*(Cusp.Cartesian.smoothingBump 2 hr i).rOut := by
  rw [repo_smooth_jet_commutes_pointwise hr i hp hq u hu U hU m W hW α hα]
  have hL := cylinder_lift_lipschitz_of_axis (cylinderJet ax α u)
    (cylinderJet_comp_cover_smooth ax α u hu) M (fun j x => by
      rw [cylinderJet_append]; exact hM j x)
  simpa only [cover3_cylinderSection,NNReal.coe_mul,NNReal.coe_ofNat] using
    repoKernel_pointwise_consistency hr i (cylinderJet ax α u) (3*M) hL (cylinderSection x)
end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.repo_smoothed_jet_uniform_error
