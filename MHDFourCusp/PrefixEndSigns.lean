import MHDFourCusp.HighDriftBarrier
import MHDFourCusp.PressureTraceGeometry

/-! The signs at the longitudinal pressure faces and the curvature
upper bound are inherited from the entrance by the low-word drift. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set MHD MHD.PressureWord
open PressureEnergy (Box event)
open Hierarchy (EndSigns slope curvature)

variable {b : Box} {f : PressureRows.Chart} {v : ℝ → ℝ} {ε : ℝ}

theorem Near.spacing_jet (h : Near b f ε) (s : Strip b f v)
    {t : ℝ} (ht : t ∈ Icc b.start b.stop) {z : PressureEnergy.Space}
    (hz : z ∈ Icc b.lo b.hi) (α : Word) (ha : α.length ≤ 13) :
    |jet α f.J (event t z) - jet α f.J (event b.start z)| ≤ 2*ε^5 := by
  let π := TerminalTrace.spacingMap
  have h₁ := jet_linear (s.smooth t ht z hz).packed π α
  have h₂ := jet_linear (s.smooth b.start (left_mem_Icc.mpr b.time) z hz).packed π α
  change (jet α f.J (event t z)) = _ at h₁
  change (jet α f.J (event b.start z)) = _ at h₂
  rw [h₁,h₂]
  let d := jet α (state f) (event t z) - jet α (state f) (event b.start z)
  change ‖d.2.1.1‖ ≤ _
  exact ((norm_fst_le d.2.1).trans ((norm_fst_le d.2).trans (norm_snd_le d))).trans
    (h t ht ⟨z,hz⟩ α ha)

theorem Near.ends (h : Near b f ε) (s : Strip b f v)
    {G m : ℝ} (hG : 0 < G) (he : 2*ε^5 ≤ m) (heG : 2*ε^5 ≤ G)
    (hc : ∀ z ∈ Icc b.lo b.hi, curvature f (event b.start z) ≤ G)
    (hl : ∀ z ∈ Icc b.lo b.hi, z 0 = b.lo 0 → slope f (event b.start z) ≤ -m)
    (hr : ∀ z ∈ Icc b.lo b.hi, z 0 = b.hi 0 → m ≤ slope f (event b.start z)) :
    EndSigns b f (2*G) := by
  refine ⟨by positivity,?_,?_,?_⟩
  · intro t ht z hz
    have hu := abs_le.mp (h.spacing_jet s ht hz [normalIndex,normalIndex] (by decide))
    change -(2*ε^5) ≤ curvature f (event t z) - curvature f (event b.start z) ∧
      curvature f (event t z) - curvature f (event b.start z) ≤ 2*ε^5 at hu
    linarith only [hu.2, hc z hz, heG]
  · intro t ht z hz hf
    have hu := abs_le.mp (h.spacing_jet s ht hz [normalIndex] (by decide))
    change -(2*ε^5) ≤ slope f (event t z) - slope f (event b.start z) ∧
      slope f (event t z) - slope f (event b.start z) ≤ 2*ε^5 at hu
    linarith only [hu.2, hl z hz hf, he]
  · intro t ht z hz hf
    have hu := abs_le.mp (h.spacing_jet s ht hz [normalIndex] (by decide))
    change -(2*ε^5) ≤ slope f (event t z) - slope f (event b.start z) ∧
      slope f (event t z) - slope f (event b.start z) ≤ 2*ε^5 at hu
    linarith only [hu.1, hr z hz hf, he]

end MHDFourCusp.Terminal.EntranceCell
end

#print axioms MHDFourCusp.Terminal.EntranceCell.Near.ends
