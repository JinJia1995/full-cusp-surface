import LevelCell
import LevelOpen

/-!
# Root selection on a compact set of labels

The two physical endpoints are fixed. Positivity throughout the
closed physical interval persists on an open set of base points.
Uniqueness identifies the root selected on that set with the local
smooth inverses. For a compact set we can then extend this single
function while preserving its germ at every point of the set.
-/
namespace Cusp.FromGraph
open Set Filter Normal
open scoped ContDiff Topology

variable {D E ι κ : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {e : κ → D} {a : κ} {l : D →L[ℝ] ℝ} {b : Symbols ι E}
  {U₀ : E} {U : D → E} {C : Set D} {m M : ℝ}

theorem root_germs [CompleteSpace D] (smooth : ContDiff ℝ ∞ U)
    (bounds : ∀ x ∈ C, m ≤ M ∧ branchLabel e a l b U₀ U x m < l x ∧
      l x < branchLabel e a l b U₀ U x M)
    (slope : ∀ x ∈ C, ∀ p ∈ Icc m M, 0 < branchSlope e a l b U x p) :
    ∃ B : Set D, IsOpen B ∧ C ⊆ B ∧ ∃ g : D → ℝ, ContDiffOn ℝ ∞ g B ∧
      ∀ x ∈ B, InnerRoot (branchLabel e a l b U₀ U x) m M (l x) (g x) := by
  classical
  let B := {x | m ≤ M ∧ branchLabel e a l b U₀ U x m < l x ∧
    l x < branchLabel e a l b U₀ U x M ∧
    ∀ p ∈ Icc m M, 0 < branchSlope e a l b U x p}
  have level (p : ℝ) : Continuous (fun x => branchLabel e a l b U₀ U x p) := by
    have line : Continuous (fun x => x + (p-l x) • e a) :=
      continuous_id.add ((continuous_const.sub l.continuous).smul continuous_const)
    exact b.ℓ.continuous.comp ((smooth.continuous.comp line).sub continuous_const)
  have op : IsOpen B := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨ord,left,right,pos⟩ := hx
    have near : ∀ᶠ z in 𝓝 x, ∀ p ∈ Icc m M, 0 < branchSlope e a l b U z p := by
      apply isCompact_Icc.eventually_forall_of_forall_eventually
      intro p hp
      exact (branch_continuous smooth).continuousAt.eventually (lt_mem_nhds (pos p hp))
    filter_upwards [near,(level m).continuousAt.eventually_lt l.continuous.continuousAt left,
      l.continuous.continuousAt.eventually_lt (level M).continuousAt right] with z hz hl hr
    exact ⟨ord,hl,hr,hz⟩
  have sub : C ⊆ B := by
    intro x hx
    obtain ⟨ord,left,right⟩ := bounds x hx
    exact ⟨ord,left,right,slope x hx⟩
  have ex (x : D) : ∃ p, x ∈ B → InnerRoot (branchLabel e a l b U₀ U x) m M (l x) p := by
    by_cases hx : x ∈ B
    · obtain ⟨ord,left,right,pos⟩ := hx
      obtain ⟨p,hp⟩ := branch_root ord (fun s _ => branch_deriv smooth x s) pos left right
      exact ⟨p,fun _ => hp⟩
    · exact ⟨0,fun h => (hx h).elim⟩
  choose g root using ex
  refine ⟨B,op,sub,g,?_,root⟩
  intro x hx
  have h := root x hx
  obtain ⟨φ,hs,he,eq⟩ := level_inverse smooth h.2.1
    (hx.2.2.2 (g x) (Ioo_subset_Icc_self h.1))
  have inner : φ x ∈ Ioo m M := he.symm ▸ h.1
  apply ContDiffAt.contDiffWithinAt
  apply hs.congr_of_eventuallyEq
  filter_upwards [op.mem_nhds hx,eq,hs.continuousAt.eventually (isOpen_Ioo.mem_nhds inner)]
    with z hz same inside
  exact ((root z hz).2.2 _ (Ioo_subset_Icc_self inside) same).symm

theorem compact_roots [FiniteDimensional ℝ D]
    (compact : IsCompact C) (smooth : ContDiff ℝ ∞ U)
    (bounds : ∀ x ∈ C, m ≤ M ∧ branchLabel e a l b U₀ U x m < l x ∧
      l x < branchLabel e a l b U₀ U x M)
    (slope : ∀ x ∈ C, ∀ p ∈ Icc m M, 0 < branchSlope e a l b U x p) :
    ∃ Φ : D → ℝ, ContDiff ℝ ∞ Φ ∧ ∀ x ∈ C, ∀ᶠ z in 𝓝 x,
      InnerRoot (branchLabel e a l b U₀ U z) m M (l z) (Φ z) := by
  letI := FiniteDimensional.complete ℝ D
  obtain ⟨B,op,sub,g,hg,roots⟩ := root_germs smooth bounds slope
  obtain ⟨Φ,hΦ,same⟩ := Localize.extend compact op sub hg
  refine ⟨Φ,hΦ,?_⟩
  intro x hx
  filter_upwards [same x hx,op.mem_nhds (sub hx)] with z hz inside
  rw [hz]
  exact roots z inside

end Cusp.FromGraph
