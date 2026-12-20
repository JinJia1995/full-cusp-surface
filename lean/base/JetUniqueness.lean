import JetData
import JetSeparation
import CellInterior
import JetTest
import WeakJetPair

/-!
# The value determines all admissible spatial derivatives

Suppose two limits agree for the word α. Integration by parts then
gives identical scalar tests for the word obtained by appending i.
Multiply each smooth approximation of that derivative by a weight
vanishing on the two faces normal to i. Passing to the limit in both
tests gives a zero weighted square for every scalar projection of
the difference. Positivity almost everywhere removes the weight.
-/
namespace Cusp.StripNorm
open Filter MeasureTheory Slice Weights Chain Frame Equivalence Set Strip SimpleWave FromGraph
open scoped ContDiff Topology
noncomputable section

variable {ι E κ : Type} {D : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [Fintype κ] [DecidableEq κ]
  {e : κ → D} {t a : κ} {y : ι → κ} {b : Normal.Symbols ι E}
  {S : Q ι E → LocalEnergy.Form E} {θ l : D →L[ℝ] ℝ}
  {A : E → E →L[ℝ] E} {K W : Set (Q ι E)}
  {n : ℕ} {lo up : Point n} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}


variable {R P D₀ : ℝ} {q₁ q₂ : Point n} {N : ℕ} {base : D → E}
  {ax : Axes e t a y θ l lo up R}

set_option maxHeartbeats 2800000 in
theorem SupportedJets.determined {J K : List κ → Lp E 2 (Cell.cellVolume q₁ q₂)}
    (first : SupportedJets ax N q₁ q₂ P D₀ base J)
    (second : SupportedJets ax N q₁ q₂ P D₀ base K)
    (order : q₁ ≤ q₂) (eq : J [] = K []) :
    ∀ β ∈ Cell.spatialWords t (N+1), J β = K β := by
  obtain ⟨u,hu,_,_,conv⟩ := first
  obtain ⟨v,hv,_,_,lim⟩ := second
  let o := Axes.origin e t
  have row := Reg.weak_rows_of_jets e t N q₁ q₂ o ax.L 0 u hu J conv order
  have row' := Reg.weak_rows_of_jets e t N q₁ q₂ o ax.L 0 v hv K lim order
  intro β
  induction β using List.reverseRecOn with
  | nil => exact fun _ => eq
  | append_singleton α i ih =>
    intro high
    have parts := Cell.mem_spatialWords.mp high
    rw [List.length_append,List.length_singleton,List.mem_append,List.mem_singleton] at parts
    have low := Cell.mem_spatialWords.mpr (show α.length ≤ N ∧ t ∉ α from
      ⟨Nat.le_of_succ_le_succ parts.1,(not_or.mp parts.2).1⟩)
    have hi : i ≠ t := Ne.symm (not_or.mp parts.2).2
    have previous := ih (Cell.mem_spatialWords.mpr
      ⟨(Nat.le_of_succ_le_succ parts.1).trans (Nat.le_succ N),(not_or.mp parts.2).1⟩)
    have axis : ∃ j, ax.L (Pi.single j 1) = e i := by
      rcases ax.dirs i hi with rfl | ⟨a,rfl⟩
      · exact ⟨ax.k,ax.normal⟩
      · exact ⟨ax.j a,ax.transverse a⟩
    obtain ⟨j,normal⟩ := axis
    obtain ⟨χ,hχ,faces,pos,bdd⟩ := Reg.cell_cutoff q₁ q₂ j
    have meas : Measurable (fun z : Icc q₁ q₂ => χ z.val) :=
      (hχ.continuous.comp continuous_subtype_val).measurable
    refine Reg.lp_separation (χ := fun z => χ z.val) pos bdd meas ?_
    intro φ
    have tests (ψ : Point n → ℝ) (hψ : ContDiff ℝ 1 ψ)
        (vanish : ∀ z ∈ Icc q₁ q₂, z j = q₁ j ∨ z j = q₂ j → ψ z = 0) :
        (∫ z, ψ z.val * φ (J (α ++ [i]) z) ∂Cell.cellVolume q₁ q₂) =
         ∫ z, ψ z.val * φ (K (α ++ [i]) z) ∂Cell.cellVolume q₁ q₂ := by
      have lhs := row j i normal hi α low φ ψ hψ vanish
      have rhs := row' j i normal hi α low φ ψ hψ vanish
      rw [previous] at lhs
      exact add_right_cancel (lhs.trans rhs.symm)
    have mem (ψ : Point n → ℝ) (hψ : ContDiff ℝ 1 ψ) :
        MemLp (fun z : Icc q₁ q₂ => ψ z.val) 2 (Cell.cellVolume q₁ q₂) := by
      have g : Continuous (fun z : Icc q₁ q₂ => ψ z.val) := hψ.continuous.comp continuous_subtype_val
      obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn g.continuousOn
      exact MemLp.of_bound g.aestronglyMeasurable C (Eventually.of_forall fun z => hC z (mem_univ _))
    refine Reg.zero_pair_square _ _ φ bdd meas ?_ ?_
    · refine Reg.jet_test e q₁ q₂ o ax.L 0 u hu _ (conv _ high) φ j ?_ χ hχ faces
      exact fun ψ hψ vanish => Reg.zero_pair_difference _ _ φ (mem ψ hψ) (tests ψ hψ vanish)
    · refine Reg.jet_test e q₁ q₂ o ax.L 0 v hv _ (lim _ high) φ j ?_ χ hχ faces
      exact fun ψ hψ vanish => Reg.zero_pair_difference _ _ φ (mem ψ hψ) (tests ψ hψ vanish).symm

end
end Cusp.StripNorm
