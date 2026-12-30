import MHDFourCusp.TiltedClockWord
import MHDFourCusp.RecoveryProductPower

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord
open Cusp Filter Topology
open scoped ContDiff
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

def dividedClockStep (l : Point → ℝ) (i : Index) (f : Point → F) (z : Point) : F :=
  step i f z - l z • step none f z

/-- Sign convention: physical side derivative of the pulled jet
minus the pulled jet of the physical side derivative. -/
theorem divided_clock_commutator (l : Point → ℝ) (i : Index) (f : Point → F)
    (α : Word) {x : Point} (hl : ContDiffAt ℝ ∞ l x) (hf : ContDiffAt ℝ ∞ f x) :
    dividedClockStep l i (jet α f) x - jet α (dividedClockStep l i f) x =
      lowerClock l α (step none f) x := by
  have hh : dividedClockStep l i f =
      (fun z => step i f z + (-l z) • step none f z) := by
    funext z
    simp only [dividedClockStep,neg_smul,sub_eq_add_neg]
  have hneg : jet α (fun z => (-l z) • step none f z) x =
      -jet α (fun z => l z • step none f z) x := by
    have he : (fun z => (-l z) • step none f z) =
        (fun z => (-ContinuousLinearMap.id ℝ F) (l z • step none f z)) := by
      funext z
      simp [neg_smul]
    rw [he,jet_linear (hl.smul (step_smooth hf none))]
    simp
  rw [hh, jet_add (step_smooth hf i) (hl.neg.smul (step_smooth hf none)), hneg,
    clockScalar_word _ _ _ hl (step_smooth hf none)]
  unfold dividedClockStep
  rw [← commute hf α i, ← commute hf α none]
  abel

namespace Recovery.Product

/-- Losing one side hit to a clock coefficient and restoring a time
derivative costs at most exactly the gap between letter weights. -/
theorem clock_curl_power {k : ℕ} {α β γ : Word}
    (h : (β,γ) ∈ Commutator.splits k α) (hn : β ≠ []) :
    power (none :: γ) ≤ power α + 3/10 := by
  have hb : 0 < β.length := List.length_pos_iff.mpr hn
  have hb' : (1 : ℝ) ≤ β.length := by exact_mod_cast (Nat.succ_le_of_lt hb)
  have hdeg := split_degree h
  have hlow := degree_lo β
  have hnon := power_nonneg α
  have ha : degree α - 96/5 ≤ power α := by
    rw [power_eq]
    exact le_max_right _ _
  rw [power_eq,cons_degree]
  simp only [if_true]
  exact max_le (by linarith) (by linarith)

end Recovery.Product
end MHDFourCusp.MHD.PressureWord
