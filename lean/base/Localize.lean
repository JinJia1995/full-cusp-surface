import Step
import Extension

/-!
# Local coefficients on the compact set of states

All extensions agree with the given coefficients on neighborhoods of
points of K. This permits differentiation before restriction to a slice.
-/
namespace Cusp.Localize
open Filter
open scoped ContDiff Topology

variable {Q Y : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {K U : Set Q} {f : Q → Y}

theorem extend (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hf : ContDiffOn ℝ ∞ f U) :
    ∃ g : Q → Y, ContDiff ℝ ∞ g ∧ ∀ x ∈ K, g =ᶠ[𝓝 x] f :=
  Extension.extension_given_cutoff step_exists hK hU hKU hf

theorem extend_family {ι : Type*} {A : ι → Q → Y} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) (ha : ∀ i, ContDiffOn ℝ ∞ (A i) U) :
    ∃ B : ι → Q → Y, (∀ i, ContDiff ℝ ∞ (B i)) ∧ ∀ i x, x ∈ K → B i =ᶠ[𝓝 x] A i := by
  choose B hb he using fun i => extend hK hU hKU (ha i)
  exact ⟨B,hb,he⟩

omit [FiniteDimensional ℝ Q] [NormedSpace ℝ Q] [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
theorem along {D : Type*} [TopologicalSpace D] {x : D} {u : D → Q} {g : Q → Y}
    (hu : ContinuousAt u x) (hx : u x ∈ K)
    (hfg : ∀ z ∈ K, f =ᶠ[𝓝 z] g) : f ∘ u =ᶠ[𝓝 x] g ∘ u :=
  (hfg _ hx).comp_tendsto hu

omit [FiniteDimensional ℝ Q] in
theorem same_derivative {g : Q → Y} {x : Q} (hfg : f =ᶠ[𝓝 x] g) (k : ℕ) :
    iteratedFDeriv ℝ k f x = iteratedFDeriv ℝ k g x := by
  have hw : f =ᶠ[𝓝[Set.univ] x] g := by rwa [nhdsWithin_univ]
  rw [← iteratedFDerivWithin_univ, ← iteratedFDerivWithin_univ]
  exact hw.iteratedFDerivWithin_eq hfg.eq_of_nhds k

end Cusp.Localize
