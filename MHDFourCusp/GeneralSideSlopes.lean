import MHDFourCusp.GeneralPencilTilt
import MHDFourCusp.GeneralEntranceTerminal
import MHDFourCusp.GeneralEntranceUniformWords

/-!
# Small actual transverse words through order eleven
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

open FullBoundary (Development Greatest)
open PressureRows (db dy)
open MHDFourCusp.Terminal.EntranceCell.Compression.Tilted (Lapse atlas position)
open General.Entry.Sample (Site spectralSet ScaleRoom)
open Cut (HighField)
open Fiber (HighPencil Trial fieldBudget)
variable {R ε δ : ℝ} {i : Family} {S : Set State} {g : Cauchy.Datum}
    {u : Development (Cauchy.problem S g)} {c₀ : General.PlaneBounds} {B₁ J₁ : ℝ}
    {s : Site c₀ i B₁ J₁ R} {m : ℕ}

open General.Entry (Sample physical_scale eventually_small)
open General.Entry.Sample (scaled_slopes)
open Fiber.Lifted (tilt)
variable {F J : ℝ} {k n : ℕ}

theorem tilt_words (c : General.PlaneBounds) (i : Family) (F : ℝ)
    (hJ : 1 < J) (hk : 12 ≤ k) (hN : 11 ≤ N) (hn : 112 ≤ n) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ x : Sample c i F J N k n, x.ε = ε →
      ∀ {δ : ℝ} (hd : 0 < δ), δ < x.ρ/2 → ∀ (e : Eigen)
        {S : Set State} {g : Cauchy.Datum} (u : Development (Cauchy.problem S g)),
        let B := x.face hd
        ∀ z ∈ Icc B.lo B.hi, ∀ α : Word, α.length ≤ 11 →
          ‖jet α (tilt (x.full u e)) (event B.start z)‖ ≤ ε^110 := by
  have raw := scaled_slopes (c := c) (i := i) (B := F) (a := 111) (j := 11) hk hN hn hJ (by omega)
  obtain ⟨C,_,cost⟩ := physical_scale
    (f := fun (x : Sample c i F J N k n) y => (fun j => x.cross j y : PressureRows.Slopes))
    (fun x => pow_pos x.pos 111) raw
  filter_upwards [eventually_small C zero_lt_one] with ε small
  rintro x rfl δ hd hr e S g u B z hz α hα
  rw [x.face_target hd hr z hz]
  let y := x.onFace hd hr z hz
  have eq : tilt (x.full u e) =ᶠ[𝓝 y.target] fun z j => y.cross j z := by
    filter_upwards [y.cut_germ.fderiv (𝕜 := ℝ)] with z h
    funext j
    exact DFunLike.congr_fun h _
  rw [(jet_congr eq α).self_of_nhds]
  refine (cost y α hα).trans ?_
  change C*x.ε^111 ≤ x.ε^110
  rw [pow_succ',← mul_assoc]
  exact mul_le_of_le_one_left (pow_pos x.pos 110).le small

end MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.tilt_words
