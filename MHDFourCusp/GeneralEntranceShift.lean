import MHDFourCusp.GeneralEntrancePrefix
import MHDFourCusp.GeneralFlowMargin
import MHDFourCusp.GeneralFlowCurvature
import MHDFourCusp.HighRate

/-!
# Entrance rate and curvature under an amplitude change
-/
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy
open Cusp Set Filter Topology
open FullCover (Angles Slope)
open PressureRows (Chart Eigen Axis)
open PressureEnergy (Box event Space)
open Divergence (dt)
open Fiber (uniformClockCost torusProfile torusProfile_smooth entranceClock_smooth entranceClock_zero
  torus_clock_jet_uniform torus_clock_jet_uniform_of_pos)
open General.Entry.Sample (Static FaceJets)
open MHDFourCusp.Terminal.EntranceCell (MatchesFace)
open LowerMatrix (normalized normalized_smooth)
open Cut (canonicalCut entryBox)
open scoped ContDiff

variable {B b : Box} {q f : Chart} {e : Eigen} {K : Set Q}
    {η D r A M H E Y ρ T L V B₀ G L₁ H₁ c Λ ν₀ Δ d : ℝ} {N j : ℕ}
    {cut : ℝ → ℝ} {v : Slope}

open MHDFourCusp.Terminal.EntranceCell.Compression (ReadyFace)
open Cut (FieldTrace RateMargin rate_room)
variable {i : Family} {ε a b₀ K₀ κ δ : ℝ}

def rateCost (i : Family) (K₀ ε η : ℝ) := K₀ + (η-ε)*i.k/η^2

theorem shifted_rate (he : 0 < ε) (hη : ε ≤ η) (hK : 0 ≤ K₀)
    (h : |a+ε*i.k| ≤ K₀*ε^2) : |a+η*i.k| ≤ rateCost i K₀ ε η*η^2 := by
  have pos := he.trans_le hη
  rw [rateCost,add_mul,div_mul_cancel₀ _ (pow_pos pos _).ne',
    show a+η*i.k = a+ε*i.k+(η-ε)*i.k by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le hη 2) hK)
  · exact (abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hη) i.k_pos.le)).le

theorem shift_ready (he : 0 < ε) (hη : ε ≤ η) (hK : 0 ≤ K₀)
    (h : ReadyFace i B q δ ε K₀) : ReadyFace i B q δ η (rateCost i K₀ ε η) := by
  refine ⟨⟨h.upper,fun y hy => shifted_rate he hη hK (h.derivative y hy)⟩,h.left,h.right,?_⟩
  exact h.low.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le hη _)
    (mul_nonneg (by norm_num) i.k_pos.le))

theorem shift_trace (he : 0 < ε) (hη : ε ≤ η)
    (h : FieldTrace κ i B q ε A A) (hh : FaceJets B q η 2 V) :
    FieldTrace κ i B q η V V := by
  refine ⟨⟨fun y hy => hh.scaled y hy [] (by decide),
    fun y hy j => hh.scaled y hy [j] (by simp)⟩,h.floor,?_⟩
  obtain ⟨y,hy,h₀⟩ := h.low
  exact ⟨y,hy,h₀.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le hη _)
    (mul_nonneg (by norm_num) i.k_pos.le))⟩

theorem match_curvature (h : MatchesFace B f B q) (y : Space) (hy : y ∈ Icc B.lo B.hi) :
    Hierarchy.curvature q (event B.start y) = Hierarchy.curvature f (event B.start y) := by
  have eq : q.J =ᶠ[𝓝 (event B.start y)] f.J :=
    (h.state_germ y hy).mono fun _ hx => congrArg (fun v : Q => v.2.1.1) hx
  exact (jet_congr eq [normalIndex,normalIndex]).eq_of_nhds

end MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.shifted_rate
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.shift_ready
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.shift_trace
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.match_curvature
