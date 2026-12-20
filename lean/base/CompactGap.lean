import Coefficients
import Inverse

/-!
# A uniform gap for the normal solve

The unshifted projected matrix only sees the state and slope. A compact
family of graph variables therefore supplies one lower bound even when
the spacing and the state derivatives are subsequently varied. The
symmetrizing form is used pointwise and need not depend continuously on
the graph variables.
-/

namespace Cusp.Normal.Symbols

open Cusp.Frame

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (s : Symbols ι E) {K : Set (Q ι E)}

/-- The same positive constant works at every graph variable whose
state and slope occur in the compact family. Normalization is part of
`Inverse.Normal`. -/
theorem compact_gap_full (hK : IsCompact K) (hreg : ∀ z ∈ K, s.RegularAt z)
    (hn : ∀ z ∈ K, ∃ B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ,
      Inverse.Normal s.ℓ.toLinearMap (s.R (uk z)) (s.M (uk z)).toLinearMap B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : Q ι E, uk z ∈ uk '' K →
      |(s.coeff z).J * (s.coeff z).σ| ≤ δ / 2 → ∃ g : Gap (s.coeff z), g.δ = δ := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hR : ContinuousOn (fun z => s.R (uk z)) K :=
    fun z hz => (hreg z hz).smooth.R.continuousAt.continuousWithinAt
  have hM : ContinuousOn (fun z => s.M (uk z)) K :=
    fun z hz => (hreg z hz).smooth.M.continuousAt.continuousWithinAt
  have hMv : Continuous (fun p : K × E => s.M (uk p.1) p.2) :=
    (hM.restrict.comp continuous_fst).clm_apply continuous_snd
  let B (z : K) := (hn z z.property).choose
  have hB (z : K) :
      Inverse.Normal s.ℓ.toLinearMap (s.R (uk z)) (s.M (uk z)).toLinearMap (B z) :=
    (hn z z.property).choose_spec
  obtain ⟨δ, hδ, hlo⟩ := Inverse.uniform_lower s.ℓ.toLinearMap
    (fun z : K => s.R (uk z)) (fun z : K => (s.M (uk z)).toLinearMap)
    B hB hR.restrict hMv
  refine ⟨δ, hδ, ?_⟩
  rintro z ⟨w, hw, he⟩ hs
  have hu : (s.coeff z).ℓ (s.coeff z).R = 1 := by
    change s.ℓ (s.R (uk z)) = 1
    rw [← he]
    exact (hB ⟨w, hw⟩).normalized
  have hl : ∀ v : LinearMap.ker (s.coeff z).ℓ.toLinearMap,
      δ * ‖v‖ ≤ ‖(s.coeff z).P ((s.coeff z).M v)‖ := by
    intro v
    change δ * ‖v‖ ≤ ‖s.M (uk z) v - s.ℓ (s.M (uk z) v) • s.R (uk z)‖
    rw [← he]
    exact hlo ⟨w, hw⟩ v
  exact ⟨⟨hu, δ, hδ, hl, hs⟩, rfl⟩

/-- Pointwise smallness of the shift suffices for the gap hypotheses
at any point of the compact family. -/
theorem compact_gap (hK : IsCompact K) (hreg : ∀ z ∈ K, s.RegularAt z)
    (hn : ∀ z ∈ K, ∃ B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ,
      Inverse.Normal s.ℓ.toLinearMap (s.R (uk z)) (s.M (uk z)).toLinearMap B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K,
      |(s.coeff z).J * (s.coeff z).σ| ≤ δ / 2 → Nonempty (Gap (s.coeff z)) := by
  obtain ⟨δ, hδ, h⟩ := s.compact_gap_full hK hreg hn
  refine ⟨δ, hδ, ?_⟩
  intro z hz hs
  obtain ⟨g, _⟩ := h z ⟨z, hz, rfl⟩ hs
  exact ⟨g⟩

end Cusp.Normal.Symbols
