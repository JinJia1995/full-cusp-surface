import MHDFourCusp.TiltedJointNative
import MHDFourCusp.TiltedMaterialEntry

/-!
# Constructing both lower energy data from one choice of constants

The physical metric derivative is estimated on the normalized state
range. After the row constants and the separation constant are fixed,
the material part of the multiplier threshold can be chosen. Neither
the height nor the width of the profile enters this threshold.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000
set_option synthInstance.maxHeartbeats 150000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp Filter Topology
open LowerMaterial
open Recovery.Product
open scoped ContDiff

namespace RowBounds

def metricDerivativeCost (b : RowBounds) (H : ℝ) := H*(3*b.derivative)
def cutDerivativeCost (b : RowBounds) (P H : ℝ) :=
  cutCost P (geometryCost P b.lapse b.derivative b.spacing) (b.metricDerivativeCost H)
def correctionDerivativeCost (b : RowBounds) (A P H L : ℝ) :=
  correctionCost A P (b.metricDerivativeCost H) L
def materialHeight (b : RowBounds) (A P H L R : ℝ) :=
  normalThreshold L A P (b.metricDerivativeCost H) R (b.correctionDerivativeCost A P H L)

/-- The same height and width work for every cut of order N. In
particular neither the cut function nor the physical amplitude must
be prescribed when choosing these numbers. The extra lower bound
Λ can accommodate further constraints on the height. -/
theorem material_plan (b : RowBounds) (N : ℕ) (G₀ Λ M L A P H R : ℝ)
    {L₀ H₀ c δ : ℝ} (hL : 1 ≤ L₀) (hH : 1 ≤ H₀) (hc : 0 < c) (hδ : 0 < δ) :
    ∃ ν₀ Δ, 2*ν₀*Δ ≤ δ ∧ ∀ k : Cut, k.N = N →
      LowerMatrix.Plan G₀ L₀ H₀ c (LowerMatrix.jointThreshold
        (max Λ (b.materialHeight A P H L R)) A (k.inputCost P M L)
        (k.coefficientBudget b M L P) (metricCost M L)) ν₀ Δ := by
  let B := PressureEnergy.Fields.endpointCost (Hierarchy.lower N) (coefficientCost P M L) 0
  let E := rowSourceCost (N-1) b.low b.force b.op b.mask b.branch b.tiltedD b.derivative
  let C := PressureEnergy.Fields.nativeRowCost (Hierarchy.lower N)
    ((1+2*P) * E * lowerWordCost M L)
  obtain ⟨v,w,hplan,hsmall⟩ := LowerMatrix.joint_plan G₀ (max Λ (b.materialHeight A P H L R))
    A B C (metricCost M L) hL hH hc hδ
  refine ⟨v,w,hsmall,?_⟩
  intro k hk
  unfold inputCost coefficientBudget sourceCost
  rw [hk]
  exact hplan

/-- Compactness of the normalized state range fixes the metric
bounds before the common height and width are selected. -/
theorem material_constants (b : RowBounds) (N : ℕ) (G₀ Λ M L P R : ℝ)
    {L₀ H₀ c δ : ℝ} (hL : 1 ≤ L₀) (hH : 1 ≤ H₀) (hc : 0 < c) (hδ : 0 < δ)
    (hK : IsCompact b.region) (hΩ : ∀ z ∈ b.region, z.1 ∈ Ω) :
    ∃ A ≥ (0:ℝ), ∃ H ≥ (0:ℝ), ∃ ν₀ Δ, 2*ν₀*Δ ≤ δ ∧
      (∀ z ∈ b.region, ‖metric z.1‖ ≤ A ∧ fieldDerivativeNorm metric z.1 ≤ H) ∧
      ∀ k : Cut, k.N = N →
        LowerMatrix.Plan G₀ L₀ H₀ c (LowerMatrix.jointThreshold
          (max Λ (b.materialHeight A P H L R)) A (k.inputCost P M L)
          (k.coefficientBudget b M L P) (metricCost M L)) ν₀ Δ := by
  obtain ⟨A,hA,H,hD,hmetric⟩ := metric_state_compact hK hΩ
  obtain ⟨ν₀,Δ,hsmall,hplan⟩ := b.material_plan N G₀ Λ M L A P H R hL hH hc hδ
  exact ⟨A,hA,H,hD,ν₀,Δ,hsmall,hmetric,hplan⟩

end RowBounds

variable {k : Cut} {b : RowBounds} {x : Point}
    {m ε M L c P A C H R G₀ L₀ H₀ Λ ν₀ Δ : ℝ}

theorem Germs.smooth_packed (h : k.Germs x) :
    ContDiffAt ℝ ∞ (state k.q ∘ k.F) x := by
  have hF : ContDiffAt ℝ ∞ k.F x := by
    unfold F affineClock PressureRows.clockChange
    exact (contDiffAt_id.add ((k.t.contDiff.contDiffAt.mul
      (h.lapse.sub contDiffAt_const)).smul contDiffAt_const)).add contDiffAt_const
  exact h.smooth.packed.comp x hF

theorem smooth_packed_near (h : ∀ᶠ y in 𝓝 x, k.Germs y) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (state k.q ∘ k.F) y :=
  h.mono fun _ hy => hy.smooth_packed

theorem material_germs (h : (k.row b x m ε M L P A).Regular)
    (hi : ContDiffAt ℝ ∞ k.g (PressureRows.clockChange k.t Divergence.dt k.g x)) :
    k.Germs x :=
  ⟨h.smooth,h.clock_smooth,hi,h.clock.mono fun _ hy => hy.2.1,
    h.clock.mono fun _ hy => hy.2.2.1⟩

theorem material_top_metric {D : ℝ} (h : (k.row b x m ε M L P A).Regular)
    (hK : ∀ z ∈ b.region, fieldDerivativeNorm metric z.1 ≤ H)
    (hD : SmallCoefficient.Low k.q (k.F x) ε D) :
    MetricDerivative k.G (k.F x) ((H*D)*ε) := by
  let z := LowerMatrix.normalized ε (state k.q (k.F x))
  have hz : z ∈ b.region := h.center
  have hz₁ : z.1 = k.q.U (k.F x) := rfl
  have hH := hK z hz
  rw [hz₁] at hH
  exact metric_derivative_low_scaled (q := k.q) (p := k.F x) (H := H) (D := D) (ε := ε)
    k.cut k.ν h.smooth hH hD

theorem material_axes_of_speed {u : State} (ha : PressureEnergy.axis u 0 ≤ 2)
    (hs : ∀ i : PressureRows.Axis, PressureEnergy.axis u i.succ ≤ 7/4) :
    ∀ j, PressureEnergy.axis u j ≤ 2 := by
  intro j
  cases j using Fin.cases with
  | zero => exact ha
  | succ i => exact (hs i).trans (by norm_num)

theorem material_axes (h : (k.row b x m ε M L P A).Regular)
    (ha : PressureEnergy.axis (k.q.U (k.F x)) 0 ≤ 2) :
    ∀ j, PressureEnergy.axis (k.q.U (k.F x)) j ≤ 2 :=
  material_axes_of_speed ha h.speed

theorem material_kernel (h : Smooth k.q (k.F x)) :
    ∃ z, z ≠ 0 ∧ k.G.fields.M (k.F x) z = 0 := by
  let z := (k.q.frame (k.F x)).R
  refine ⟨z,?_,h.valid.base.eigen⟩
  intro hz
  have hn : (k.q.frame (k.F x)).ℓ z = 1 := h.valid.base.normalized
  rw [hz,map_zero] at hn
  norm_num at hn

/-- To invoke the native regularity constructor, the smallness of
the multiplier must already be known. Only the physical state and
the common profile are used to prove it. -/
theorem material_multiplier (h : Smooth k.q (k.F x)) (he : 0 < ε) (he₁ : ε ≤ 1)
    (ha : PressureEnergy.axis (k.q.U (k.F x)) 0 ≤ 2)
    (hs : ∀ i : PressureRows.Axis, PressureEnergy.axis (k.q.U (k.F x)) i.succ ≤ 7/4)
    (ht : ∀ i, |k.G.fields.K (k.F x) i| ≤ 1)
    (hplan : LowerMatrix.Plan G₀ L₀ H₀ c Λ ν₀ Δ)
    (hν : k.ν = ν₀/ε) (hcut : LowerMatrix.Profile k.cut (Δ*ε^2)) :
    let f := k.G.fields
    let p := k.F x
    |f.m p| * PressureEnergy.bound (f.U p) (f.K p) (f.Λ p) ≤ 1/2 := by
  intro f p
  have haxis := material_axes_of_speed ha hs
  obtain ⟨z,hz,hMz⟩ := material_kernel (k := k) (x := x) h
  have hνf : f.ν = ν₀/ε := hν
  rw [PressureEnergy.Fields.m,hνf]
  exact PressureEnergy.small_cutoff h.valid.ambient haxis ht hz hMz
    (div_pos hplan.strength he).le (hcut.bound _) (hplan.scale_small he he₁)

/-- Both records in the joint estimate use the same profile, word
weights, normalized test, and separation constant. -/
theorem material_data (h : (k.row b x m ε M L P A).Regular)
    (hg : k.Germs x) (hl : 1/2 ≤ k.g x)
    (hz : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (state k.q ∘ k.F) y)
    (hH : fieldDerivativeNorm metric (k.q.U (k.F x)) ≤ H)
    (ha : PressureEnergy.axis (k.q.U (k.F x)) 0 ≤ 2)
    (ht : ∀ i, |k.G.fields.K (k.F x) i| ≤ 1)
    (hr : c*k.g x*ε ≤ k.compression x)
    (hs : LowerMatrix.Separation b.e b.region R)
    (hΛ : b.materialHeight A P H L R ≤ Λ)
    (hplan : LowerMatrix.Plan G₀ L₀ H₀ c
      (LowerMatrix.jointThreshold Λ A (k.inputCost P M L) C (metricCost M L)) ν₀ Δ)
    (hν : k.ν = ν₀/ε) (hcut : LowerMatrix.Profile k.cut (Δ*ε^2))
    (hx : |k.F x (some 0)| ≤ Δ*ε^2) :
    k.Core x m ε M L c P A (b.cutDerivativeCost P H) (Real.sqrt (L^2*M)) C ∧
      k.BackgroundData x ε c M L A P (b.metricDerivativeCost H) R
        (b.correctionDerivativeCost A P H L) := by
  let d := k.row b x m ε M L P A
  obtain ⟨hm,hd,hc⟩ := d.material_from_profile h hl (hg.image.differentiableAt (by simp))
    hz hcut hH
  have ht₀ : Λ ≤ c*ν₀ :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hplan.central))
  have he : 0 < ε := h.amp
  have hheight : b.materialHeight A P H L R ≤ c * (k.ν * ε) := by
    rw [hν,div_mul_cancel₀ _ he.ne']
    exact hΛ.trans ht₀
  exact ⟨⟨hd,⟨b.e,b.region,h.units,h.test,h.center⟩,h.lapse,hr,h.speed,material_axes h ha,
    ht,material_kernel (k := k) (x := x) hg.smooth,⟨G₀,L₀,H₀,Λ,ν₀,Δ,hplan,hν,hcut,hx⟩⟩,
    ⟨⟨b.e,b.region,h.units,h.test,h.center,hs⟩,hm,hc,hheight⟩⟩

/-- The pointwise metric, speed, and slope bounds can all be read
from the fixed set of normalized states. The first two components of
a state are unaffected by the wave normalization. -/
theorem material_data_of_range (h : (k.row b x m ε M L P A).Regular)
    (hg : k.Germs x) (hl : 1/2 ≤ k.g x)
    (hz : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (state k.q ∘ k.F) y)
    (hK : ∀ z ∈ b.region, fieldDerivativeNorm metric z.1 ≤ H ∧
      PressureEnergy.axis z.1 0 ≤ 2 ∧ ∀ i, |z.2.1.2 i| ≤ 1)
    (hr : c*k.g x*ε ≤ k.compression x)
    (hs : LowerMatrix.Separation b.e b.region R)
    (hplan : LowerMatrix.Plan G₀ L₀ H₀ c (LowerMatrix.jointThreshold
      (max Λ (b.materialHeight A P H L R)) A (k.inputCost P M L)
      (k.coefficientBudget b M L P) (metricCost M L)) ν₀ Δ)
    (hν : k.ν = ν₀/ε) (hcut : LowerMatrix.Profile k.cut (Δ*ε^2))
    (hx : |k.F x (some 0)| ≤ Δ*ε^2) :
    k.Core x m ε M L c P A (b.cutDerivativeCost P H) (Real.sqrt (L^2*M))
        (k.coefficientBudget b M L P) ∧
      k.BackgroundData x ε c M L A P (b.metricDerivativeCost H) R
        (b.correctionDerivativeCost A P H L) := by
  obtain ⟨hH,ha,ht⟩ := hK _ h.center
  exact material_data h hg hl hz hH ha ht hr hs (le_max_right Λ _) hplan hν hcut hx

end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
end
