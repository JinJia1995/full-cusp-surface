import MHDFourCusp.GeneralSideAligned

/-!
# Choosing both entrance costs before the common spatial width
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
open General.Entry (Sample)
open General.Entry.Sample (world resolved_centered target)
open PressureWord.Ordinary (SmoothJetBound)
open Fiber (atLabel)
open Fiber.CollarInverse (chart_foot_data incoming_lift fundamental_shift label_translate shift_graph)
open General (background fields)
open General.Entry.Sample (reserve)
open MHDFourCusp.Terminal.EntranceCell.Compression (physical_prefix_representation)
variable {β : ℝ}
variable {F J w₁ : ℝ} {k n j₀ : ℕ}
open General.Entry.Sample (across_units)

theorem prepare (s : Site c₀ i B₁ J₁ R) (F : ℝ) (hJ : 1 < J)
    (hk : j+1 ≤ k) (hN : j ≤ N) (h₂ : 14 ≤ k) (h₃ : 1 ≤ j)
    (hn : 51*(j+1)+3 ≤ n) :
    ∃ A ≥ (0:ℝ), ∃ D ≥ (0:ℝ), ∀ᶠ δ in 𝓝[>] (0:ℝ), ∃ hd : 0 < δ,
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ x : Sample c₀ i F J N k n, x.ε = ε →
      (⟨x.b,x.ready.inlet.hb⟩ : fields) ∈ s.patch →
      δ < x.ρ/2 → ∀ {w₁ : ℝ}, x.Order B₁ J₁ w₁ 13 14 717 →
      ∀ {S : Set State} {g : Cauchy.Datum} {u : Development (Cauchy.problem S g)},
        x.Attached u → Aligned s u (x.face hd) (x.full u s.e) x.b δ ε (s.unit x) A D j := by
  obtain ⟨A,hA,faces⟩ := s.both_faces F hJ hk hN h₂ hn
  have hk₀ : 2 ≤ k := by omega
  obtain ⟨D,hD,get⟩ := face_close s F hJ N hk₀ (show 1 ≤ n by omega)
  refine ⟨A,hA,D,hD,?_⟩
  filter_upwards [faces] with δ ready
  obtain ⟨hd,run⟩ := ready
  refine ⟨hd,?_⟩
  filter_upwards [run,across_units angular_small s.τ,angle_small c₀ i F hJ N hk₀
    (show 55 ≤ n by omega)] with ε form fee angle
  rintro x rfl patch width w₁ order S g u av
  obtain ⟨near,scale⟩ := x.nearby_scale patch
  have input := get x hd width av (form x rfl patch width order av)
  exact input.align near (fee _ (x.pos.trans_le scale.1) scale.2).1
    (angle x rfl hd width _ scale.1 s.e u)

end MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.prepare
