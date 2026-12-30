import MHDFourCusp.TiltedJointActual
import MHDFourCusp.TiltedJointCompanion
import MHDFourCusp.TiltedJointTopBudget

/-!
# One estimate for all the currents

The top cost is split before summing over words. The coefficient
charged at the critical rate consists of the signed principal bound
and an order-independent error. The value and geometric terms can
use the same unspent dissipation as the signed term.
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
  {L₀ c₀ H R D Γ H₉ H₄ H₁ Λ T H₀ R₀ : ℝ}

theorem Periodic.combined (h : k.Periodic b) (hc : Time.Clock m b.start b.stop c₀)
    (hp : b.On (fun x => k.Core x (m (x none)) ε M L c P A B K C))
    (hd : b.On (fun x => (k.row w x (m (x none)) ε M L P A).Regular))
    (hg : b.On k.Germs) (ha : b.On (fun x => k.BackgroundData x ε c M L A P H R D))
    (hΓ : b.On (fun x => normalClockSize k.t k.g k.N x ≤ Γ))
    (hC : k.coefficientBudget w M L P ≤ C)
    (hH : 0 ≤ H₀) (hf : b.On (fun x => MetricDerivative k.G (k.F x) (H₀*ε)))
    (ht : localTest M L P A B T) (hR : 0 ≤ R₀)
    (hr : b.On (fun x => k.weakRows (m (x none)) ε R₀ x))
    (hL : 0 ≤ L₀+(T+defectCost L P A B H₀)*ε)
    (hN : Large k.N (L₀+(T+defectCost L P A B H₀)*ε) c₀)
    (h₉ : 0 ≤ k.backgroundCost A P B K H ε (k.transverseCost w P Γ)+H₉)
    (h₄ : 0 ≤ k.spacingCost w P A+k.curlCost P A B Γ ε+(H₄+k.sideCost P A B Γ))
    (h₁ : 0 ≤ c*B+(H₁+k.roughRate M L A P B R₀)) (hΛ : 0 ≤ Λ)
    (hface : ∀ u ∈ Ico b.start b.stop, k.faces b (m u) u ≤ Λ)
    (htop : ∀ u ∈ Ico b.start b.stop, ∀ v, HasDerivWithinAt m v (Ici u) u →
      v ≤ -c₀ → ∀ z ∈ Icc b.lo b.hi,
        let x := event u z
        k.fineExcess (m u) v L₀ x + (k.valueWork (m u) x + k.geometryWork (m u) x) ≤
          k.retained (m u) c₀ x + combinedRate H₉ H₄ H₁ (m u) * (k.packed ε (m u) x)^2)
    (hs : s ∈ Icc b.start b.stop) :
    k.energy b m s + (∫ u in b.start..s, b.mass (k.dissipation m c₀) u) ≤
      k.bound b m c₀ M L (k.backgroundCost A P B K H ε (k.transverseCost w P Γ)+H₉)
        (k.spacingCost w P A+k.curlCost P A B Γ ε+(H₄+k.sideCost P A B Γ))
        (c*B+(H₁+k.roughRate M L A P B R₀)) Λ s := by
  have hpos : 0 < k.N := lt_of_lt_of_le (by decide : 0 < 2) hN.1
  refine (h.regular hp hg).actual_prefix hc hp hd hg ha hΓ hC hL hN h₉ h₄ h₁ hΛ hface ?_ hs
  intro u hu v hv hv' z hz
  have hi := Ico_subset_Icc_self hu
  have h₀ := hp u hi z hz
  have hr₀ := hr u hi z hz
  have hx := hg u hi z hz
  dsimp only at h₀ hr₀
  rw [event_none] at h₀ hr₀
  exact h₀.fine_only hx hpos hH (hf u hi z hz) ht hr₀ hR
    ((add_le_add le_rfl (h₀.aux_work hx)).trans (htop u hu v hv hv' z hz))

end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.Periodic.combined
