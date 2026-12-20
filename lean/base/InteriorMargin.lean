import JointEnergy

/-!
# An interior margin for the reference graph

Compactness on the closed interval gives a single radius for the
perturbation. A bound on the zeroth derivative suffices to keep the
actual graph in the interior wherever the temporary estimates hold.
-/

namespace Cusp.StripNorm.Window
open MeasureTheory Set Frame Chain Weights
open scoped Topology

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {b : Normal.Symbols ι E} {S : Q ι E → LocalEnergy.Form E}
  {K : Set (Q ι E)} {κ D : Type*} [Fintype κ] [DecidableEq κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D] {e : κ → D} {t a : κ} {y : ι → κ}
  {q r : D → Q ι E} {φ ψ η : D → ℝ} {l : D →L[ℝ] ℝ} {U : D → E}
  {A : E → E →L[ℝ] E} {U₀ : E} {d N : ℕ}
  {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [CompactSpace Ω] [Nonempty Ω]
  {m : Measure Ω} {X : ℝ → Ω → D} {χ : Ω → ℝ} {J : ℝ → Ω → ℝ} {μ : ℝ → ℝ}
  {B : Finset (List κ)} {C t₀ t₁ M H : ℝ}
  (w : Window m μ J d N e t a y X q r φ ψ b S η χ l U A U₀ B C t₀ t₁ K M H)
include w

theorem interior_margin (there : ∀ τ ∈ Icc t₀ t₁, ∀ z, r (X τ z) ∈ interior K) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ τ ∈ Icc t₀ t₁, envelope d e (join (q-r) (φ-ψ)) X τ ≤ ρ →
      ∀ z, q (X τ z) ∈ interior K := by
  have hc : Continuous (fun u : Q ι E × (ℝ × Ω) => u.1 + r (X u.2.1 u.2.2)) :=
    continuous_fst.add (w.ref.continuous.comp (w.slab.chart.comp continuous_snd))
  have he : ∀ᶠ v in 𝓝 (0 : Q ι E), ∀ y ∈ Icc t₀ t₁ ×ˢ (univ : Set Ω),
      v + r (X y.1 y.2) ∈ interior K := by
    apply (isCompact_Icc.prod isCompact_univ).eventually_forall_of_forall_eventually
    intro y hy
    refine (hc.tendsto (0,y)).eventually (isOpen_interior.mem_nhds ?_)
    simpa only [zero_add] using there y.1 hy.1 y.2
  obtain ⟨ρ,hρ,hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp he
  refine ⟨ρ,hρ,?_⟩
  intro τ ht hz z
  have hn : ([] : List κ).length < 7 * sob d := by simp only [List.length_nil,sob]; omega
  have hb := w.slab.low_iff.mp hz [] hn z
  have hd : q (X τ z) - r (X τ z) ∈ Metric.closedBall (0 : Q ι E) ρ := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_fst_le _).trans hb
  simpa only [sub_add_cancel] using hball hd (τ,z) ⟨ht,mem_univ _⟩

end Cusp.StripNorm.Window
