import UniformRestart
import SliceNorm

/-!
# One spatial bound for every regular slice

The inverse derivative estimate is uniform over the graphs and their
times. Coverage of the central cylinder allows us to evaluate it at
every physical point there. On the complement we use equality of germs
with the exterior solution and its given integral bound.
-/
namespace Cusp.StripNorm
open Set Frame Weights Entry FromGraph SimpleWave Strip Reg MeasureTheory
open scoped ContDiff Topology

variable {κ ι E : Type} {D : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {θ l : D →L[ℝ] ℝ}
  {n : ℕ} {lo up : Point n} {R j : ℝ}
  {K : Set (Q ι E)} {r : D → Q ι E} {ψ : D → ℝ}
  {b : Normal.Symbols ι E} {S : Q ι E → LocalEnergy.Form E}
  {A : E → E →L[ℝ] E} {U₀ : E}

theorem uniform_slice (ax : Axes e t a y θ l lo up R)
    (m : Measure (ℝ × Icc lo up)) [IsLocallyFiniteMeasure m]
    (t₀ Tmax p d ε : ℝ) (base : D → E) (sb : ContDiff ℝ ∞ base)
    (hr : ContDiff ℝ ∞ r) (hψ : ContDiff ℝ ∞ ψ) (hk : IsCompact K) (hj : 0 < j)
    (D₀ : ℝ) :
    ∃ B : ℝ, ∀ v ∈ Icc t₀ Tmax,
      ∀ g : GraphInterval e t a y b S ax.point r l A U₀ ax.period t₀ Tmax,
      v ∈ Icc t₀ g.stop → ContDiff ℝ ∞ g.U →
      (∀ z, g.q (ax.point v z) ∈ K) → g.low (n+1) ψ v ≤ ε →
      (∀ z, j ≤ graphJ g.q ax.point v z) →
      (∀ z ∈ centerSet lo up p d, ∃ q, graphMap e a l g.φ (ax.point v q) = ax.cylinder v z) →
      ∀ V : D → E, ContDiff ℝ ∞ V →
      (∀ z, z ∉ centerSet lo up p d → g.U =ᶠ[𝓝 (ax.cylinder v z)] V) →
      Integrable (fun z => spatialDensity e t (2*sob (n+1)+1) V base (ax.cylinder v z)) m →
      (∫ z, spatialDensity e t (2*sob (n+1)+1) V base (ax.cylinder v z) ∂m) ≤ D₀ →
      (∫ z, spatialDensity e t (2*sob (n+1)+1) g.U base (ax.cylinder v z) ∂m) ≤ B := by
  letI := ax.nonempty
  obtain ⟨M,_,bound⟩ := uniform_restart (b := b) (S := S) (A := A) (U₀ := U₀)
    (period := ax.period) (t₀ := t₀) (Tmax := Tmax) (d := n+1) (ε := ε)
    ax.frame.2.1 ax.frame.2.2.2 ax.continuous hr hψ hk ax.spatial.1 ax.dirs hj
  obtain ⟨B,estimate⟩ := slice_norm ax m t₀ Tmax p d base sb M D₀
  refine ⟨B,?_⟩
  intro v hv g time smooth inside low gap cover V sv outside regular total
  apply estimate v hv g.U V smooth sv outside regular total
  intro z hz
  obtain ⟨q,eq⟩ := cover z hz
  rw [← eq]
  exact (bound v g (fun _ => smooth.contDiffAt) time inside low gap q).2

end Cusp.StripNorm
