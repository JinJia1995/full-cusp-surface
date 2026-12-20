import JointEnergy
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Compression on a neighborhood of the reference graph

The rate L(R) depends continuously on the state and the slopes.
A reserve of c₀ on the reference graph therefore suffices on the
entire time window. The radius depends only on the coefficient
region and c₀. It does not use a lower bound for the spacing.
-/
namespace Cusp.StripNorm
open MeasureTheory Slice Weights Chain Frame Set

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {b : Normal.Symbols ι E}
  {K W : Set (Q ι E)} {c₀ : ℝ}

theorem compression_radius (p : NormalRows.Region b K W) (hc : 0 < c₀) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ u ∈ K, ∀ v ∈ K, ‖u-v‖ ≤ r₀ →
      (b.model v).L (b.coeff v).R ≤ -(2*c₀) → (b.model u).L (b.coeff u).R ≤ -c₀ := by
  have hs : ContinuousOn (fun z => (b.model z).L (b.coeff z).R) K := by
    intro z hz
    have h := (p.smooth z (p.inside hz)).smooth
    exact (h.L.clm_apply h.R).continuousAt.continuousWithinAt
  obtain ⟨r₀,hr₀,hw⟩ := Metric.uniformContinuousOn_iff_le.mp
    (p.compact.uniformContinuousOn_of_continuous hs) c₀ hc
  refine ⟨r₀,hr₀,?_⟩
  intro u hu v hv hdist hcomp
  have hd := hw u hu v hv (by rw [dist_eq_norm]; exact hdist)
  rw [Real.dist_eq] at hd
  linarith only [(abs_le.mp hd).2,hcomp]

namespace Window
variable {κ D : Type*} [Fintype κ] [DecidableEq κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D] {e : κ → D} {t a : κ} {y : ι → κ}
  {q r : D → Q ι E} {φ ψ η : D → ℝ} {S : Q ι E → LocalEnergy.Form E}
  {l : D →L[ℝ] ℝ} {U : D → E} {A : E → E →L[ℝ] E} {U₀ : E} {d N : ℕ}
  {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [CompactSpace Ω] [Nonempty Ω]
  {m : Measure Ω} {X : ℝ → Ω → D} {χ : Ω → ℝ} {J : ℝ → Ω → ℝ} {μ : ℝ → ℝ}
  {B : Finset (List κ)} {C t₀ t₁ M H : ℝ}
  (w : Window m μ J d N e t a y X q r φ ψ b S η χ l U A U₀ B C t₀ t₁ K M H)
include w

theorem compression_window (p : NormalRows.Region b K W) (hc : 0 < c₀)
    (there : ∀ s ∈ Icc t₀ t₁, ∀ z, r (X s z) ∈ K)
    (hplane : ∀ s ∈ Icc t₀ t₁, ∀ z, (b.model (r (X s z))).L (b.coeff (r (X s z))).R ≤ -(2*c₀)) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ {radius : ℝ}, radius ≤ r₀ → ∀ τ ∈ Icc t₀ t₁,
      envelope d e (join (q-r) (φ-ψ)) X τ ≤ radius →
      ∀ z, (b.model (q (X τ z))).L (b.coeff (q (X τ z))).R ≤ -c₀ := by
  obtain ⟨r₀,hr₀,hu⟩ := compression_radius p hc
  refine ⟨r₀,hr₀,?_⟩
  intro radius hr τ ht hz z
  have hn : ([] : List κ).length < 7 * sob d := by simp only [List.length_nil,sob]; omega
  have hb := w.slab.low_iff.mp hz [] hn z
  exact hu _ (w.here τ ht z) _ (there τ ht z) ((norm_fst_le _).trans (hb.trans hr))
    (hplane τ ht z)

end Window
end Cusp.StripNorm
