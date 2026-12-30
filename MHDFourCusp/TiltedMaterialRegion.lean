import MHDFourCusp.TiltedMaterialJoint
import MHDFourCusp.LowerMatrixSeparation

/-!
# Selection on the same compact set as the native rows

The native coefficient estimate has already fixed the metric and speed
constants. Retain these and take only the derivative bound from the
compactness argument. The separation constant is furnished by the
simple eigenvalue on the normalized region. The common height, width,
and family of cutoff profiles can then be chosen.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.RowBounds
open Cusp
open LowerMaterial

/-- The first cut only fixes the order. In particular the chosen
constants are unchanged if its profile, chart or lapse is replaced. -/
theorem material_selection (b : RowBounds) (k : Cut) (G₀ Λ M L A P : ℝ)
    {W : Set Q} {L₀ H₀ c δ : ℝ}
    (hL : 1 ≤ L₀) (hH : 1 ≤ H₀) (hc : 0 < c) (hδ : 0 < δ)
    (reg : NormalRows.Region (symbols b.e) b.region W)
    (hΩ : ∀ z ∈ b.region, z.1 ∈ Ω) :
    ∃ R H ν₀ Δ, LowerMatrix.Separation b.e b.region R ∧
      0 ≤ H ∧ (∀ z ∈ b.region, fieldDerivativeNorm metric z.1 ≤ H) ∧
      0 < ν₀ ∧ 0 < Δ ∧ 2*ν₀*Δ ≤ δ ∧
      (∀ ε : ℝ, 0 < ε → ∃ f, LowerMatrix.Profile f (Δ*ε^2)) ∧
      ∀ k' : Cut, k'.N = k.N →
        LowerMatrix.Plan G₀ L₀ H₀ c (LowerMatrix.jointThreshold
          (max Λ (b.materialHeight A P H L R)) A (k'.inputCost P M L)
          (k'.coefficientBudget b M L P) (metricCost M L)) ν₀ Δ := by
  obtain ⟨R,hr⟩ := LowerMatrix.separation reg
  obtain ⟨_,_,H,hD,hmetric⟩ := metric_state_compact reg.compact hΩ
  obtain ⟨ν₀,Δ,hsmall,hplan⟩ := b.material_plan k.N G₀ Λ M L A P H R hL hH hc hδ
  have h := hplan k rfl
  refine ⟨R,H,ν₀,Δ,hr,hD,fun z hz => (hmetric z hz).2,h.strength,h.width,hsmall,?_,hplan⟩
  intro ε he
  exact LowerMatrix.profile (mul_pos h.width (pow_pos he 2))

end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.RowBounds
end
