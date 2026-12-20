import FullCuspStrong
import FullCuspMixed

/-!
# Mixed jets for the three-dimensional graph approximation

The approximation and its limiting physical solution are the ones
returned by the strong Sobolev theorem. In three space dimensions
the envelope controls every word of length at most thirteen. The
compactness argument uses one derivative, leaving twelve.
-/

namespace Cusp.Branch.GraphApproximation
open Set Cartesian SimpleWave Strip StripNorm FullMixed Chain
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}
  {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ} {ℓ : E →L[ℝ] ℝ}
  {g : GraphSetup A D Ω f w x₀ ℓ} {period : Fin 2 → ℝ} {hp : ∀ i, 0 < period i}
  {N : ℕ} {τ ξ ρ d Dext T : ℝ} {outer : Set E} {V : Space 2 → E}
  (G : GraphApproximation g hp N τ ξ ρ d Dext outer T V)

abbrev Graph :=
  MixedGraph (axes g.ref.width period hp) g.b g.K (f x₀)
    (background g.ref (time 2) (Cartesian.longitudinal 2)) G.Wᵢ G.Tᵢ
    (Plane.T w x₀-τ) T g.ref.c (ξ*(g.ref.c/100)) 12

theorem mixed [FiniteDimensional ℝ E] : Nonempty G.Graph :=
  smooth_approximation_mixed_jets g.wave G.main G.hs G.ht G.lim G.hts
    (by decide) (by decide)

theorem attach (J : G.Graph) :
    ∃ C > 0, ∀ u ∈ Ioo (Plane.T w x₀-τ) T, ∀ z, let q := (J.jet [] u z).1
      let X := (axes g.ref.width period hp).labelLine u z (J.jet [] u z).2
      q ∈ g.K ∧ q.1 = V X ∧ q.2.1.1 * g.b.ℓ (directional e (some 0) V X) = 1 ∧
      q.2.1.1 * ‖directional e (some 0) V X‖ ≤ C ∧
      ∀ j : Fin 2, q.2.1.1 * ‖directional e (some j.succ) V X‖ ≤ C :=
  classical_mixed_jets J G.hs.le g.test g.compact G.sol G.jets

end
end Cusp.Branch.GraphApproximation

#print axioms Cusp.Branch.GraphApproximation.mixed
#print axioms Cusp.Branch.GraphApproximation.attach
