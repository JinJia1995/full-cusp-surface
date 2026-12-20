import ProjectedFine
import RawIdentity
import OnGraphMoment

/-!
# The fine estimate for a family of physical graphs

The index may include the initial data as well as the observation
time. No compactness or topology is required on this index set.
-/
namespace Cusp.StripNorm.Setup
open MeasureTheory Slice Frame Frozen Weights Chain
open scoped ContDiff Topology
noncomputable section

variable {ι E κ D Ω T : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq κ] [Fintype κ] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace Ω] [MeasurableSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {m : Measure Ω} [IsFiniteMeasure m] {P : Family T Ω} {d N : ℕ}
  {e : κ → D} {t a : κ} {y : ι → κ} {X : T → Ω → D}
  {q r : T → D → Q ι E} {φ ψ : T → D → ℝ}
  {K W : Set (Q ι E)} {B : Finset (List κ)} {L C D₀ R : ℝ}
  {b : Normal.Symbols ι E} {l : D →L[ℝ] ℝ} {U : T → D → E} {A : E → E →L[ℝ] E} {U₀ : E}
  {S : T → Q ι E → LocalEnergy.Form E}

omit [DecidableEq ι] [FiniteDimensional ℝ E] [CompactSpace Ω] [BorelSpace Ω] [IsFiniteMeasure m] in
theorem regular_near (h : Setup m P d N e t X q r (fun s => φ s - ψ s) K B L C D₀)
    (p : NormalRows.Region b K W) (s : T) (z : Ω) :
    ∀ᶠ x in 𝓝 (X s z), b.RegularAt (q s x) := by
  have he : ∀ᶠ x in 𝓝 (X s z), q s x ∈ W :=
    (h.field s).continuous.continuousAt (p.domain.mem_nhds (p.inside (h.here s z)))
  exact he.mono fun _ hx => p.smooth _ hx

theorem fine_moments [Nonempty Ω] (h : Setup m P d N e t X q r (fun s => φ s - ψ s) K B L C D₀)
    (p : NormalRows.Region b K W)
    (hc : ∀ s z, AtPoint e t a y b (q s) (r s) (φ s) l (U s) A U₀ (S s) (X s z))
    (hta : a ≠ t) (hy : ∀ i, y i ≠ t) (hL : L ≤ p.radius)
    (hj : ∀ i, i ≠ t → ∀ s z, |SpatialHits.Jhit e i (q s) (X s z)| ≤ R * Real.sqrt (P.J s z))
    (hr : ReferenceBounds e t a y b X r N) (χ : T → Ω → ℝ) :
    ∃ Bf, 0 ≤ Bf ∧ ∀ s, FineMoment m d N t (P.μ s) (P.F s) Bf
      (fun α z => (hc s z).jet (ψ s) α (χ s z)
        (rows e t a y b (q s) (r s) (X s z) α)) := by
  let j := fun s => fun α z => (hc s z).jet (ψ s) α (χ s z)
        (rows e t a y b (q s) (r s) (X s z) α)
  have hφ (s : T) := (hc s (Classical.arbitrary Ω)).position
  obtain ⟨Bf,hB,hf⟩ := h.projected_fine p hφ (fun s z => (hc s z).chart) hta hy hL hj hr j
    (fun Λ α _ s z => corrected_eq (hc s z) (h.regular_near p s z) hta hy Λ (ψ s) α (χ s z))
  exact ⟨Bf,hB,fun s α hn => hf α hn s⟩

end
end Cusp.StripNorm.Setup
