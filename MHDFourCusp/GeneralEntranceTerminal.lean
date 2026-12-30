import MHDFourCusp.GeneralEntranceContacts

/-!
# Uniform single-family reduction to the positive-spacing and side-strip problems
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
open General.Entry.Sample (Atlas Levels)

theorem terminal {t : Atlas c₀ B₁ J₁ R} (h : Levels t m N)
    (site : s ∈ t.sites i) (hd : δ ∈ Ioc (0:ℝ) 1) :
    ∃ (Δ : ℝ) (hΔ : 0 < Δ), ∀ A : ℝ, ∀ Y ≥ (0:ℝ), ∃ E : ℝ,
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ η ∈ Icc ε (s.τ*ε), ∃ H ≥ (0:ℝ),
      ∀ {S : Set State} {g : Cauchy.Datum} {u : Development (Cauchy.problem S g)}
        {B : Box} {q : Chart}, Greatest u → s.Front u B q δ ε η A N →
        (∀ w : Run u B q η Δ R N, w.Regular Y) →
        (∀ w : Run u B q η Δ R N, w.Regular Y → w.Extends) →
        Contacts u B q i ε R (s.p.paid i s.hκ δ hΔ E R) N m H := by
  obtain ⟨Δ,hΔ,solve⟩ :=
    launch s ((t.below s site).trans h.bound) hd h.inner h.nested h.room
  refine ⟨Δ,hΔ,?_⟩
  intro A Y hY
  obtain ⟨E,run⟩ := solve A Y hY
  refine ⟨E,?_⟩
  filter_upwards [run,contacts s δ hΔ E] with ε stages build
  intro η hη
  obtain ⟨H,hH,all⟩ := stages η hη
  exact ⟨H,hH,fun hu f side restart => build hu f (all hu f side restart)⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.terminal
