import MHDFourCusp.TiltedMaterialRegion
import MHDFourCusp.TiltedJointCombined

/-! The same constants on every event in the box. -/
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 150000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp Set MeasureTheory Filter Topology
open LowerMaterial
open PressureEnergy (Box event)
open Closing (combinedRate)
open scoped ContDiff

structure MaterialBox (k : Cut) (b : Box) (w : RowBounds) (m : ℝ → ℝ)
    (ε M L c P A H D R : ℝ) : Prop where
  core : b.On (fun x => k.Core x (m (x none)) ε M L c P A (w.cutDerivativeCost P H)
    (Real.sqrt (L^2*M)) (k.coefficientBudget w M L P))
  regular : b.On (fun x => (k.row w x (m (x none)) ε M L P A).Regular)
  germs : b.On k.Germs
  background : b.On (fun x => k.BackgroundData x ε c M L A P (w.metricDerivativeCost H) R
    (w.correctionDerivativeCost A P H L))
  top_nonneg : 0 ≤ H * D
  top : b.On (fun x => MetricDerivative k.G (k.F x) (H*D*ε))

variable {k : Cut} {b : Box} {w : RowBounds} {m : ℝ → ℝ}
    {ε M L c P A H D R G₀ L₁ H₁ Λ₀ ν₀ Δ : ℝ}

theorem material_packed_near (hclock : ContDiff ℝ ∞ k.g) {x : Point}
    (h : ∀ᶠ y in 𝓝 x, Smooth k.q (k.F y)) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (state k.q ∘ k.F) y := by
  have hF : ContDiff ℝ ∞ k.F := by
    unfold F affineClock PressureRows.clockChange
    exact (contDiff_id.add ((k.t.contDiff.mul
      (hclock.sub contDiff_const)).smul contDiff_const)).add contDiff_const
  exact h.mono fun y hy => hy.packed.comp y hF.contDiffAt

theorem material_box
    (hd : b.On (fun x => (k.row w x (m (x none)) ε M L P A).Regular))
    (hclock : ContDiff ℝ ∞ k.g)
    (hchart : b.On (fun x => ∀ᶠ y in 𝓝 x, Smooth k.q (k.F y)))
    (hl : b.On (fun x => 1/2 ≤ k.g x))
    (hLow : b.On (fun x => SmallCoefficient.Low k.q (k.F x) ε D))
    (hH : 0 ≤ H) (hD : 0 ≤ D)
    (hK : ∀ z ∈ w.region, fieldDerivativeNorm metric z.1 ≤ H)
    (ha : b.On (fun x => PressureEnergy.axis (k.q.U (k.F x)) 0 ≤ 2))
    (ht : b.On (fun x => ∀ i, |k.G.fields.K (k.F x) i| ≤ 1))
    (hr : b.On (fun x => c*k.g x*ε ≤ k.compression x))
    (hs : LowerMatrix.Separation w.e w.region R)
    (hplan : LowerMatrix.Plan G₀ L₁ H₁ c (LowerMatrix.jointThreshold
      (max Λ₀ (w.materialHeight A P H L R)) A (k.inputCost P M L)
      (k.coefficientBudget w M L P) (metricCost M L)) ν₀ Δ)
    (hν : k.ν = ν₀/ε) (hcut : LowerMatrix.Profile k.cut (Δ*ε^2))
    (hx : b.On (fun x => |k.F x (some 0)| ≤ Δ*ε^2)) :
    k.MaterialBox b w m ε M L c P A H D R := by
  have hg : b.On k.Germs := fun s h₁ z h₂ =>
    material_germs (hd s h₁ z h₂) hclock.contDiffAt
  have hboth : b.On (fun x =>
      k.Core x (m (x none)) ε M L c P A (w.cutDerivativeCost P H)
        (Real.sqrt (L^2*M)) (k.coefficientBudget w M L P) ∧
      k.BackgroundData x ε c M L A P (w.metricDerivativeCost H) R
        (w.correctionDerivativeCost A P H L)) := by
    intro s h₁ z h₂
    have h := hd s h₁ z h₂
    let p := k.F (event s z)
    let y := LowerMatrix.normalized ε (state k.q p)
    have hy : y ∈ w.region := h.center
    have hy₁ : y.1 = k.q.U p := rfl
    have hmetric := hK y hy
    rw [hy₁] at hmetric
    exact material_data h (hg s h₁ z h₂) (hl s h₁ z h₂)
      (material_packed_near hclock (hchart s h₁ z h₂)) hmetric
      (ha s h₁ z h₂) (ht s h₁ z h₂) (hr s h₁ z h₂) hs
      (le_max_right Λ₀ _) hplan hν hcut (hx s h₁ z h₂)
  exact ⟨fun s h₁ z h₂ => (hboth s h₁ z h₂).1,hd,hg,
    fun s h₁ z h₂ => (hboth s h₁ z h₂).2,mul_nonneg hH hD,
    fun s h₁ z h₂ => material_top_metric (hd s h₁ z h₂) hK (hLow s h₁ z h₂)⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
end
