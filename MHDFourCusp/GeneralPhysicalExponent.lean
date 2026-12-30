import MHDFourCusp.GeneralPhysicalSharp
import MHDFourCusp.GeneralPhysicalLimits

/-!
# The sharp pointwise exponent of the limiting physical trace
-/
set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.Comparison
open Cusp Set Filter Topology MeasureTheory
open FullBoundary (Problem Development)
open FullCover (Angles)
open FullAtlas (event)
open PressureEnergy (Point Space)
open MHDFourCusp.Cauchy (SurfaceData Height TorusPeriodic)
open PressureWord.Top.Joint.Fiber (PencilBounds coreWidth coreWidth_pos)
open CartesianEnergy.Sobolev (H embed representative lift surface)
open scoped ContDiff
variable {S : Set State} {g : Cauchy.Datum} {v : Development (Cauchy.problem S g)}
    {d : PlaneBounds} {d₀ : Family → Localization.Profile} {β ε ρ l : ℝ}
    {τ x : Family → ℝ} {T Y : SurfaceData} {R : Height} {i j : Family}
    {φ : ℝ → State} {C : Set (PencilBounds × IncomingBounds)} {m N P : ℕ}
    {prior : Family → Family → Prop}
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1100
open PressureWord.Top.Joint.Fiber (physicalTrace pressureArgs angularGradient)
open PressureWord.Top.Joint.Fiber.Wave (length)
open PressureWord.Top.Joint.Fiber.Wave.Signed (numerator derivative residue)
open PressureRows (Eigen D db)
open CubeTrace (signedRealCubeRoot)
variable {A t₀ X₀ τ₀ B : ℝ} {b : PencilBounds} {c₀ : IncomingBounds}
    {e : Eigen} {Z : PressureWord.Q} {R₀ : State}
    {f g₀ : Angles → ℝ} {z : Angles} {xc : ℝ → ℝ}

/-- Both signs of the displacement occur in the punctured limit. The last
two conditions use the value of the left trace at impact. -/
def SharpTrace (F : ℝ → State) (x : ℝ) (V : State) : Prop :=
  V ≠ 0 ∧ Tendsto (cubeQuotient F x) (𝓝[≠] (0 : ℝ)) (𝓝 V) ∧
  (∀ᶠ h in 𝓝[≠] (0 : ℝ), ‖V‖/2 * |h|^((1:ℝ)/3) < ‖F (x+h)-F x‖ ∧
    ‖F (x+h)-F x‖ < 2*‖V‖ * |h|^((1:ℝ)/3)) ∧
  (∀ q : ℝ, 1/3 < q → ∀ K : ℝ,
    ¬ ∀ᶠ h in 𝓝[≠] (0 : ℝ), ‖F (x+h)-F x‖ ≤ K * |h|^q) ∧
  ¬ DifferentiableAt ℝ F x

theorem TraceEstimate.sharp {U : State} (h : TraceEstimate v A ε t₀ τ₀ X₀ z B U R₀)
    (ha : 1 ≤ A) (he : 0 < ε) :
    SharpTrace (physicalTrace v τ₀ z) X₀ ((B^((1:ℝ)/3))⁻¹ • R₀) := by
  obtain ⟨lo,_,low,_,rfl,tr⟩ := h
  have pos : 0 < A := zero_lt_one.trans_le ha
  have pb : 0 < B := (div_pos zero_lt_one pos).trans_le lo
  have nz : (B^((1:ℝ)/3))⁻¹ • R₀ ≠ 0 :=
    smul_ne_zero (inv_ne_zero (Real.rpow_pos_of_pos pb _).ne')
      (norm_pos_iff.mp ((div_pos he pos).trans_le low))
  have lim : Tendsto (cubeQuotient (physicalTrace v τ₀ z) X₀)
      (𝓝[≠] (0 : ℝ)) (𝓝 ((B^((1:ℝ)/3))⁻¹ • R₀)) := by
    apply cube_limit (C := A*ε)
    have rad : ∀ᶠ t : ℝ in 𝓝[≠] 0, |t| ≤ ε^6/A := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        (Metric.ball_mem_nhds (0:ℝ) (div_pos (pow_pos he 6) pos))] with t ht
      simpa only [Real.dist_eq,sub_zero] using (Metric.mem_ball.mp ht).le
    filter_upwards [rad] with t ht
    have e₁ : X₀+t-X₀ = t := add_sub_cancel_left _ _
    have w := (tr (X₀+t) (by rwa [e₁])).2.2
    rw [e₁,mul_comm (B^((1:ℝ)/3))⁻¹,mul_smul] at w
    exact w
  exact ⟨nz,lim,cube_size nz lim,fun _ => cube_not_holder nz lim,
    cube_not_differentiable nz lim⟩

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.TraceEstimate.sharp
