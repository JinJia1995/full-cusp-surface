import MHDFourCusp.TiltedLowerRawBalance
import MHDFourCusp.TiltedJointCurl
import MHDFourCusp.TiltedJointBackground

/-!
# Applying the signed law to the same entrance column

Pass from the physical pressure equation to the summed law before
estimating any part of the row. In particular the replacement of
the transverse variables in the time density is an exact identity.
-/
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 2000000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.Core
open Cusp
open LowerMaterial
open PressureEnergy (Graph)
open StripNorm (topWords)
open Closing (combinedRate)

variable {k : Cut} {x : Point} {m ε M L c P A B K C H R D E Γ C₄ : ℝ}
  (h : k.Core x m ε M L c P A B K C)
include h

theorem equation (hg : k.Germs x) : k.Law x := by
  let d := h.transport
  intro α _
  exact entrance_raw_balance k.q k.t k.d₀ k.g k.cut k.ν x α d.tm d.nm d.tr
    d.diff hg.time d.normal h.positive.ne' hg.smooth d.frame (h.column hg α)
    h.speed d.slope

theorem pressure (hg : k.Germs x) (hN : 0 < k.N)
    (hΓ : normalClockSize k.t k.g k.N x ≤ Γ)
    (a : k.BackgroundData x ε c M L A P H R D)
    (he : k.loads m x ≤ E * spatialLoss m * k.packed ε m x)
    (hn : k.nativePaid m ε c C₄ x) :
    work (Hierarchy.lower k.N) k.lowFlux m x + k.gains m x / 4 - k.topNormal m x ≤
      combinedRate (k.backgroundCost A P B K H ε E) (C₄+k.curlCost P A B Γ ε) (c*B) m *
        (k.packed ε m x)^2 :=
  h.lower_and_curl (h.equation hg) (h.background a (fun α _ => h.column hg α) he)
    hn (h.normal_curl hg hN hΓ)

end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.Core
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.Core.equation
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.Core.pressure
