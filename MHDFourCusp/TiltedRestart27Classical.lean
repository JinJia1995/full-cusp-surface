import MHDFourCusp.TiltedRestart27Sequence
import MHDFourCusp.TiltedRestart27Development

/-!
# Greatest classical development from finite Sobolev perturbations

The strict ball is measured on weak derivatives on the physical
periodic cylinder. The perturbed problem is defined by the unique
continuous representative. One development contains the common
regular region for all four families. The smoothing sequence is
retained so subsequent limits use the very same physical solution.
-/
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7300
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.Sobolev
open Cusp PressureEnergy Set Filter Topology MeasureTheory Regional RegularCost
open FullBoundary FiniteLimit
open scoped ContDiff

theorem uniform_weak {N q : ℕ} {r : ℝ} (hN : 6 ≤ N)
    (hq : 2 ≤ q) (hr : 0 < r) :
    ∃ (F : ℝ) (p P : ℕ), 0 < F ∧ 0 < P ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
    ∀ {D C T U τ a x}, Ready ε 1 D r C T U τ a x →
    ∀ J : Jets, Weak N J → Solenoidal J → sizeSq N J < ε^(2*P) →
      ∃ (v : Development (perturbedProblem ε (representative (J []))))
        (d : ∀ i : ℕ, Development (perturbedProblem ε (regularize i (J [])))),
      Greatest v ∧ v.dom = unionDom (perturbedProblem ε (representative (J []))) ∧
      lowerDomain T ε ⊆ v.dom ∧
      (∀ i, Arrival N q F p T U (d i) ∧ datumEnergy N (regularize i (J [])) ≤ sizeSq N J) ∧
      ∀ z ∈ lowerDomain T ε, MaterialPath.physicalDiv v z = 0 ∧ v.sol z ∈ MHD.oblique ∧
        Tendsto (fun i => (d i).sol z) along (𝓝 (v.sol z)) ∧
        (0 < clock z → Tendsto (fun i => fderiv ℝ (d i).sol z) along
          (𝓝 (fderiv ℝ v.sol z))) := by
  obtain ⟨B,m,L,n,_,_,hL,hg⟩ := regular_reference N hr
  obtain ⟨c,ball⟩ := exists_ball
  obtain ⟨F,p,P,hF,hP,h⟩ := smooth_unbounded_arrivals hN hq hr
  refine ⟨F,p,P,hF,hP,?_⟩
  filter_upwards [h,hg,nearby_uniform ball.pos (L+8)] with ε seq ref range D C T U τ a x hε J
    weak div small
  obtain ⟨⟨_,_,zero,_⟩,_,_,d,arr⟩ := seq hε J weak div small
  have hq' := pow_le_pow_of_le_one range.1.le range.2.1 hq
  have hc : ε^q/2+L*ε ≤ c := by linarith only [range.1,range.2.2,hq',sq_nonneg ε]
  obtain ⟨v,greatest,union,inside,limit⟩ := classical_limit hε range.2.1 ball hc hL.le
    (ref hε) (by omega) (fun i => (arr i).1)
    (fun z => (weak.uniform (α := []) (by simp; omega)).tendsto_at z) zero
  refine ⟨v,d,greatest,union,inside,arr,?_⟩
  intro z hz
  obtain ⟨magnetic,safe,hlim⟩ := limit z hz
  exact ⟨magnetic,ball.oblique safe,hlim⟩

end MHDFourCusp.MHD.CartesianEnergy.Sobolev
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.Sobolev.uniform_weak
