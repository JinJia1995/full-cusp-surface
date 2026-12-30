import MHDFourCusp.TiltedMovingSoftBulk

/-!
# One multiplier height for all derivative levels
-/
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp Set Filter Topology
open PressureRows (D dy db Axis)
open PressureEnergy (Box event totalDiv)
open LowerMaterial
open Divergence (dt)
open Recovery.Product
open Higher (plainSize plainDensity plainRaw)
open scoped ContDiff
open Higher (base level rate level_mem)

theorem Core.reprice {k : Cut} {x : Point} {m ε M L c P A B K C Y : ℝ}
    (h : k.Core x m ε M L c P A B K C) (he : 0 < ε)
    (hy : 384*A*Y*metricCost M L ≤ c*(k.ν*ε)) :
    k.Core x m ε M L c P A B K Y := by
  refine ⟨h.transport,h.test,h.positive,h.falls,h.speed,h.axes,h.tilt,h.kernel,?_⟩
  obtain ⟨G₀,L₀,H₀,Λ,v,Δ,plan,hν,hcut,hx⟩ := h.parameters
  rw [hν,div_mul_cancel₀ _ he.ne'] at hy
  refine ⟨G₀,L₀,H₀,Λ,v,Δ,
    ⟨plan.compression,plan.strength,plan.width,?_,plan.small,plan.tiny⟩,hν,hcut,hx⟩
  exact max_le (max_le ((max_le_iff.mp (max_le_iff.mp plan.central).1).1) hy)
    (max_le_iff.mp plan.central).2

theorem plain_prices (w : RowBounds) (N : ℕ) (c P A B K H ν₀ Γ : ℝ) :
    ∃ E ≥ (0:ℝ), ∀ ε, 0 < ε → ∀ k : Cut, k.N = N → k.ν = ν₀/ε →
      k.plainRowCost w ε c P A B K H Γ = E := by
  let S := rowSourceCost (N-1) w.low w.force w.op w.mask w.branch w.tiltedD w.derivative
  let Z := (1+P) * (S + (N:ℝ)*(w.tiltedD*w.derivative))
  let E := (Hierarchy.lower N).card * (w.lapse * (2*Z + P^2 * (16 * (2:ℝ)^N * Γ)))
  let a := (Hierarchy.lower N).card * (entranceCrossCost A P B +
    materialCost A P B K H ν₀) + materialLoadCost A P * E
  let W := timeSlotCost P w.tiltedD w.unit w.unitD w.derivative w.spacing
  let d := (Hierarchy.lower N).card * (8*A * curlColumnCost P * (w.lapse*P*(N*W)))
  let y := (Hierarchy.lower N).card * (B * normalCurlCost N P A Γ)
  refine ⟨|a| + |d| + |y| + |c*B|,by positivity,?_⟩
  intro ε he k hn hν
  unfold plainRowCost backgroundCost transverseCost sourceCost spacingCost plainCurlCost
  rw [hn,hν,div_mul_cancel₀ _ he.ne']

def Covers (w : RowBounds) (N : ℕ) (M L P C : ℝ) : Prop :=
  ∀ n ≤ N, ∃ F O, RowComposition w.e (n-1) w.region w.low F O ∧
    ∀ k : Cut, k.N = n → k.coefficientBudget (changeCosts w F O) M L P ≤ C

theorem covers_orders (w : RowBounds) (N : ℕ) (M L P : ℝ)
    (hu : 1 ≤ w.low) (hK : IsCompact w.region)
    (hTest : StripNorm.UniformTest (symbols w.e) Top.form w.region M L) :
    ∃ C ≥ (0:ℝ), Covers w N M L P C := by
  obtain ⟨C,hC,all⟩ := NativeData.common_charge N w.e w.region w.low M L P w.mask w.branch
    w.tiltedD w.derivative hK hTest.regular (zero_le_one.trans hu)
  refine ⟨C,hC,?_⟩
  intro n hn
  obtain ⟨F,O,hrow,hfee⟩ := all n hn
  refine ⟨F,O,hrow,?_⟩
  intro k hk
  unfold coefficientBudget sourceCost
  rw [hk]
  exact hfee

end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.Core.reprice
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.plain_prices
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.covers_orders
