import MHDFourCusp.TiltedCollarTime
import MHDFourCusp.TiltedChartCubic

/-!
# Physical side-strip words on the true time interval

The derivative chain follows the original pressure ray, not a time
derivative taken at fixed Cartesian position. Only positive position
words are bounded. All hypotheses are local on that ray.
-/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
open Cusp Set
open Fiber (atLabel)
open PressureRows (Chart)
open Divergence (dt)
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : Point → E} {A C t₀ t ε : ℝ} {N : ℕ} {y : Strip.Point 2}

private theorem append_time (α : Word) (f : Point → E) :
    jet (α ++ [none]) f = step none (jet α f) := by
  induction α generalizing f with
  | nil => rfl
  | cons j α ih => rw [List.cons_append,jet_cons,jet_cons,ih]

private theorem time_deriv (α : Word) (k : ℕ)
    (hf : ContDiffAt ℝ ∞ f (atLabel t y)) :
    HasDerivAt (fun s => jet (α ++ List.replicate k none) f (atLabel s y))
      (jet (α ++ List.replicate (k+1) none) f (atLabel t y)) t := by
  have hd : HasDerivAt (fun s => atLabel s y) dt t := by
    simpa only [one_smul] using
      ((hasDerivAt_id' t).smul_const dt).add_const (Cartesian.spatial 2 y)
  rw [List.replicate_add, List.replicate_one, ← List.append_assoc, append_time]
  exact ((jet_smooth hf _).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hd

/-- It is enough to bound the words at the entrance and the large
order derivatives with the *lossy* physical inverse estimate. In
particular nothing here asks for an O(1) bound at a positive time. -/
theorem word_drift (hN : 4 ≤ N) (he : ε ∈ Ioc (0:ℝ) 1) (small : 6*ε^50 ≤ 1/2)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (α : Word) (hα : α.length ≤ N)
    (smooth : ∀ s ∈ Icc t₀ (t₀+6*ε^50), ContDiffAt ℝ ∞ f (atLabel s y))
    (initial : ∀ β : Word, α.length ≤ β.length → β.length ≤ 2*N →
      ‖jet β f (atLabel t₀ y)‖ ≤ A)
    (rough : ∀ s ∈ Icc t₀ (t₀+6*ε^50), ∀ β : Word, N ≤ β.length → β.length ≤ 2*N →
      ‖jet β f (atLabel s y)‖ ≤ C/ε^(17*β.length+8))
    (ht : t ∈ Icc t₀ (t₀+6*ε^50)) :
    ‖jet α f (atLabel t y) - jet α f (atLabel t₀ y)‖ ≤ (12*A + C*6^N)*ε^50 := by
  let g := fun (k : ℕ) (s : ℝ) => jet (α ++ List.replicate k none) f (atLabel s y)
  have eq (s : ℝ) : g 0 s = jet α f (atLabel s y) := by simp [g]
  rw [← eq,← eq]
  apply short_drift hN he small hA hC g (fun k _ s hs => time_deriv α k (smooth s hs)) _ _ ht
  · intro k hk
    apply initial
    · simp
    · simp only [List.length_append,List.length_replicate]; omega
  intro s hs
  let β : Word := α ++ List.replicate N none
  have len : β.length = α.length + N := by simp [β]
  have hp := he.1
  exact (rough s hs β (by omega) (by omega)).trans
    (div_le_div_of_nonneg_left hC (by positivity)
      (pow_le_pow_of_le_one hp.le he.2 (by omega)))

def wordPrice (N : ℕ) (A C : ℝ) := A + (12*A + C*6^N)

/-- The input at the original entrance names a different chart. Only
equality of germs is used, not an equality of their global extensions. -/
theorem positive_words {f₀ : Point → E}
    (hN : 4 ≤ N) (he : ε ∈ Ioc (0:ℝ) 1) (small : 6*ε^50 ≤ 1/2)
    (hA : 0 ≤ A) (hC : 0 ≤ C)
    (smooth : ∀ s ∈ Icc t₀ (t₀+6*ε^50), ContDiffAt ℝ ∞ f (atLabel s y))
    (meet : Filter.EventuallyEq (nhds (atLabel t₀ y)) f f₀)
    (initial : ∀ β : Word, 0 < β.length → β.length ≤ 2*N →
      ‖jet β f₀ (atLabel t₀ y)‖ ≤ A)
    (rough : ∀ s ∈ Icc t₀ (t₀+6*ε^50), ∀ β : Word, N ≤ β.length → β.length ≤ 2*N →
      ‖jet β f (atLabel s y)‖ ≤ C/ε^(17*β.length+8))
    (ht : t ∈ Icc t₀ (t₀+6*ε^50)) (α : Word) (hlen : α.length ≤ N)
    (pos : 0 < α.length) :
    ‖jet α f (atLabel t y)‖ ≤ wordPrice N A C := by
  have entry (β : Word) (lo : α.length ≤ β.length) (hi : β.length ≤ 2*N) :
      ‖jet β f (atLabel t₀ y)‖ ≤ A := by
    rw [(jet_congr meet β).eq_of_nhds]
    exact initial β (pos.trans_le lo) hi
  have move := word_drift hN he small hA hC α hlen smooth entry rough ht
  have hp := he.1
  have loss := mul_le_of_le_one_right (by positivity : 0 ≤ 12*A + C*6^N)
    (pow_le_one₀ hp.le he.2 (n := 50))
  exact (sub_le_iff_le_add'.mp ((norm_sub_norm_le _ _).trans move)).trans
    (add_le_add (entry α le_rfl (by omega)) loss)

end MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Collar.positive_words
