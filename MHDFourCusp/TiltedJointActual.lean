import MHDFourCusp.TiltedJointNative
import MHDFourCusp.TiltedJointPrefix

/-!
# The prefix inequality after estimating the physical rows

All constants are uniform on the box. The unestimated expression consists
of the top current with its entire curl removed and the auxiliary current.
There is no assumption on the sign or size of any lower source.
-/
set_option autoImplicit false
set_option maxRecDepth 7400
set_option maxHeartbeats 3500000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp Set MeasureTheory
open LowerMaterial
open PressureEnergy (Box event)
open Closing (combinedRate)

variable {k : Cut} {b : Box} {w : RowBounds} {m : ℝ → ℝ} {s ε M L c P A B K C : ℝ}
  {L₀ c₀ H R D Γ H₉ H₄ H₁ Λ : ℝ}

theorem Regular.actual_prefix (h : k.Regular b) (hc : Time.Clock m b.start b.stop c₀)
    (hp : b.On (fun x => k.Core x (m (x none)) ε M L c P A B K C))
    (hd : b.On (fun x => (k.row w x (m (x none)) ε M L P A).Regular))
    (hg : b.On k.Germs) (ha : b.On (fun x => k.BackgroundData x ε c M L A P H R D))
    (hΓ : b.On (fun x => normalClockSize k.t k.g k.N x ≤ Γ))
    (hC : k.coefficientBudget w M L P ≤ C)
    (hL : 0 ≤ L₀) (hN : Large k.N L₀ c₀)
    (h₉ : 0 ≤ k.backgroundCost A P B K H ε (k.transverseCost w P Γ)+H₉)
    (h₄ : 0 ≤ k.spacingCost w P A+k.curlCost P A B Γ ε+(H₄+k.sideCost P A B Γ))
    (h₁ : 0 ≤ c*B+H₁) (hΛ : 0 ≤ Λ)
    (hface : ∀ u ∈ Ico b.start b.stop, k.faces b (m u) u ≤ Λ)
    (htop : ∀ u ∈ Ico b.start b.stop, ∀ v, HasDerivWithinAt m v (Ici u) u →
      v ≤ -c₀ → ∀ z ∈ Icc b.lo b.hi,
        let x := event u z
        k.ordinaryTop (m u) v L₀ x + work (Hierarchy.positive k.N) k.auxFlux (m u) x ≤
          k.retained (m u) c₀ x + combinedRate H₉ H₄ H₁ (m u) * (k.packed ε (m u) x)^2)
    (hs : s ∈ Icc b.start b.stop) :
    k.energy b m s + (∫ u in b.start..s, b.mass (k.dissipation m c₀) u) ≤
      k.bound b m c₀ M L (k.backgroundCost A P B K H ε (k.transverseCost w P Γ)+H₉)
        (k.spacingCost w P A+k.curlCost P A B Γ ε+(H₄+k.sideCost P A B Γ))
        (c*B+H₁) Λ s := by
  have hpos : 0 < k.N := lt_of_lt_of_le (by decide : 0 < 2) hN.1
  refine h.prefix_bound hc hp
    (fun u hu z hz α _ => (hp u hu z hz).column (hg u hu z hz) α)
    hL hN h₉ h₄ h₁ hΛ hface ?_ hs
  intro u hu v hv hv' z hz
  have hi := Ico_subset_Icc_self hu
  have h₀ := hp u hi z hz
  have d := hd u hi z hz
  have g := hg u hi z hz
  have γ := hΓ u hi z hz
  dsimp only at h₀ d
  rw [event_none] at h₀ d
  exact ⟨h₀.equation g, h₀.background (ha u hi z hz) (fun α _ => h₀.column g α)
    (h₀.transverse d g γ), h₀.native d hC, k.topNormal (m u) (event u z),
    h₀.normal_curl g hpos γ, h₀.remaining_top g γ (htop u hu v hv hv' z hz)⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.Regular.actual_prefix
