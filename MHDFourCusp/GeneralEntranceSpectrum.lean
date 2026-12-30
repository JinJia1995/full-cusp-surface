import MHDFourCusp.GeneralEntranceLow
import MHDFourCusp.EntranceCellSpectrum

/-!
# The compact spectral region for a fixed signed branch near an arbitrary background
-/
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.Entry
open Cusp Set Filter Topology Regional
open PressureWord (Point Index Word step jet jet_smooth jet_zero jet_cons jet_congr jet_linear normalIndex sideIndex)
open PressureWord.Ordinary (SmoothJetBound PositiveJetBound Bound)
open scoped ContDiff
open PlaneRays (X Profile Background)
open PlaneEquations (CharacteristicAt SolutionAt pulled amplitude weak)
open Interaction (spacing graph)
open Cusp.FullAtlas (event)
open PressureRows (db)
open Divergence (Field)
variable {c : PlaneBounds} {i : Family} {B J : ℝ} {N k n : ℕ}

namespace Sample
local notation (name := entrySpectrum) "Σ₁" => Sample c i B J N k n

open PressureRows (Args Slopes Eigen)
open PressureWord (symbols symbol_regular)
open MHDFourCusp.Terminal.EntranceCell (Spectral)
variable {e : Eigen} {u : State} {r d : ℝ}

structure Lens (i : Family) (e : Eigen) (u : State) (r : ℝ) : Prop extends Window i e u r where
  kernel : ∀ v ∈ radiusSet u r,
    LinearMap.ker (e.M v).toLinearMap = Submodule.span ℝ ({e.vector v} : Set State)

theorem lens_at (i : Family) (hu : u ∈ oblique) :
    ∃ (e : Eigen) (r : ℝ), Lens i e u r := by
  obtain ⟨e,he⟩ := PressureRows.Eigen.magnetosonic i hu one_ne_zero
  obtain ⟨r,hr,w⟩ := unit_window he hu
  obtain ⟨δ,hδ,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp he.smooth
  have sub : radiusSet u (min r δ) ⊆ radiusSet u r :=
    Metric.closedBall_subset_closedBall (min_le_left _ _)
  refine ⟨e,min r δ,⟨⟨⟨isCompact_closedBall _ _,convex_closedBall _ _,
    fun _ hv => w.smooth _ (sub hv),fun _ hv => w.flat _ (sub hv)⟩,
    lt_min hr hδ,w.row,fun _ hv => w.live _ (sub hv),
    fun _ hv => w.plane _ (Metric.closedBall_subset_closedBall (min_le_left _ _) hv)⟩,?_⟩⟩
  intro v hv
  exact (h (Metric.closedBall_subset_closedBall (min_le_right _ _) hv)).2.2.2

def spectralSet (u : State) (r R : ℝ) : Set PressureWord.Q :=
  Metric.closedBall 0 R ∩ Normal.Symbols.uk ⁻¹' radiusSet u (r/2)

def spectralOpen (u : State) (r : ℝ) : Set PressureWord.Q :=
  Normal.Symbols.uk ⁻¹' Metric.ball (u,0) r

theorem Lens.signed_spectrum (w : Lens i e u r) (hd : d ≠ 0)
    {v : Args} (hv : v ∈ radiusSet u r) : Spectral (e.scaled d) v := by
  obtain ⟨speed,reg,dom⟩ := w.live _ hv
  refine ⟨dom.1,speed,contDiffAt_const.smul (w.smooth _ hv),reg.scale hd,?_⟩
  change LinearMap.ker (e.M v).toLinearMap = Submodule.span ℝ ({d • e.vector v} : Set State)
  rw [Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hd)]
  exact w.kernel _ hv

theorem Lens.region (w : Lens i e u r) (hd : d ≠ 0) (R : ℝ) :
    NormalRows.Region (symbols (e.scaled d)) (spectralSet u r R) (spectralOpen u r) ∧
    ∀ z ∈ spectralSet u r R, z.1 ∈ Ω := by
  let f : PressureWord.Q → Args := Normal.Symbols.uk
  have hf : Continuous f := continuous_fst.prodMk (continuous_snd.fst.snd)
  have hk : IsCompact (spectralSet u r R) :=
    (isCompact_closedBall _ _).inter_right (Metric.isClosed_closedBall.preimage hf)
  have inc : spectralSet u r R ⊆ spectralOpen u r := by
    intro z hz
    exact (show dist (f z) (u,0) ≤ r/2 from hz.2).trans_lt (half_lt_self w.pos)
  have sp (z) (hz : z ∈ spectralOpen u r) : Spectral (e.scaled d) (f z) :=
    w.signed_spectrum hd (Metric.ball_subset_closedBall hz)
  refine ⟨⟨hk,Metric.isOpen_ball.preimage hf,inc,?_,?_⟩,
    fun _ hz => (sp _ (inc hz)).domain⟩
  · intro z hz
    have hc := sp z hz
    exact symbol_regular (z := z) (b := e.scaled d) hc.domain hc.speed hc.vector
  · intro z hz
    have hv := sp z (inc hz)
    exact ⟨Cusp.Branch.bilinear (metric z.1),hv.regular.unit.self_of_nhds,
      metric_comm _,metric_pos hv.domain,symmetric.shifted_adjoint (f z) hv.domain _,hv.kernel⟩

end Sample

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.Sample.lens_at
#print axioms MHDFourCusp.MHD.General.Entry.Sample.Lens.signed_spectrum
#print axioms MHDFourCusp.MHD.General.Entry.Sample.Lens.region
