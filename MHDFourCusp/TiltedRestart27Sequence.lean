import MHDFourCusp.TiltedRestart27Representative
import MHDFourCusp.TiltedRestart27UniformArrival

/-!
# One sequence of greatest developments from the integer Sobolev ball

The comparison constants and threshold are the same at every
smoothing scale. Convergence of the initial traces includes strong
L² convergence at the last order. No differentiability of the
original perturbation beyond its weak spatial words is assumed.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7600
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.Sobolev
open Cusp PressureEnergy Set Filter Topology MeasureTheory Regional
open FullBoundary
open scoped ContDiff

theorem smooth_unbounded_arrivals {N q : ℕ} {r : ℝ} (hN : 6 ≤ N)
    (hq : 2 ≤ q) (hr : 0 < r) :
    ∃ (F : ℝ) (p P : ℕ), 0 < F ∧ 0 < P ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
    ∀ {D C T U τ a x}, Ready ε 1 D r C T U τ a x →
    ∀ J : Jets, Weak N J → Solenoidal J → sizeSq N J < ε^(2*P) →
      (ContDiff ℝ (↑(N-2) : WithTop ℕ∞) (representative (J [])) ∧
        GraphStep.Periods (representative (J [])) ∧
        (∀ z, Divergence.datumDiv (representative (J [])) z = 0) ∧
        representative (J []) =ᵐ[volume] lift (J [])) ∧
      (∀ α : List (Fin 3), α.length ≤ N →
        Tendsto (fun i => ∫ z in cylinder, ‖cylinderJet α (regularize i (J [])) z-lift (J α) z‖^2)
          atTop (𝓝 0)) ∧
      (∀ α : List (Fin 3), α.length+2 ≤ N →
        TendstoUniformly (fun i => cylinderJet α (regularize i (J [])))
          (cylinderJet α (representative (J []))) atTop) ∧
      ∃ d : ∀ i : ℕ, Development (perturbedProblem ε (regularize i (J []))),
        ∀ i, Arrival N q F p T U (d i) ∧ datumEnergy N (regularize i (J [])) ≤ sizeSq N J := by
  obtain ⟨F,p,P,hF,hP,h⟩ := CartesianEnergy.Solenoidal.uniform_unbounded hN hq hr
  refine ⟨F,p,P,hF,hP,?_⟩
  filter_upwards [h] with ε ready D C T U τ a x hε J weak div small
  obtain ⟨hf,hg,hd,he,-,derivatives⟩ := weak.canonical (r := N-2) (by omega) (by omega) div
  refine ⟨⟨hf,hg,hd,he⟩,?_,fun α hα => (derivatives α (by omega)).2,?_⟩
  · intro α hα
    simp only [weak.mixed _ hα]
    exact strong _
  · choose d good using fun i => ready hε (regularize i (J []))
      ⟨regular_smooth i _,regular_periods i _⟩
      ⟨(weak.data i).1,(weak.data i).2.trans small.le⟩ (weak.divergence (by omega) div i)
    exact ⟨d,fun i => ⟨good i,(weak.data i).2⟩⟩

end MHDFourCusp.MHD.CartesianEnergy.Sobolev
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.Sobolev.smooth_unbounded_arrivals
