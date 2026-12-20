import ConeBox

/-!
# A symmetric label strip and its two collars

The multiplier is one on the inner half of the strip. Each factor
cuts off a single endpoint, so the derivative vanishes off the two
closed collars. All formulas use the same distinguished coordinate.
-/
namespace Cusp.SimpleWave
open Reg Strip Set Filter
open scoped ContDiff Topology
noncomputable section

variable {n : ℕ} {lo up : Point n}

def leftBand (k : Fin (n+1)) (r : ℝ) : Set (Icc lo up) :=
  {z | z.val k ≤ -(r/2)}

def rightBand (k : Fin (n+1)) (r : ℝ) : Set (Icc lo up) :=
  {z | r/2 ≤ z.val k}

theorem leftBand_measurable (k : Fin (n+1)) (r : ℝ) :
    MeasurableSet (leftBand (lo := lo) (up := up) k r) := by
  have hc : Continuous (fun z : Icc lo up => z.val k) :=
    (continuous_apply k).comp continuous_subtype_val
  exact (isClosed_le hc (continuous_const (y := -(r/2)))).measurableSet

theorem rightBand_measurable (k : Fin (n+1)) (r : ℝ) :
    MeasurableSet (rightBand (lo := lo) (up := up) k r) := by
  have hc : Continuous (fun z : Icc lo up => z.val k) :=
    (continuous_apply k).comp continuous_subtype_val
  exact (isClosed_le (continuous_const (y := r/2)) hc).measurableSet

theorem mem_bands_iff (k : Fin (n+1)) (r : ℝ) (z : Icc lo up) :
    z ∈ leftBand k r ∪ rightBand k r ↔ r/2 ≤ |z.val k| := by
  change z.val k ≤ -(r/2) ∨ r/2 ≤ z.val k ↔ _
  rw [abs_eq_max_neg,le_max_iff,or_comm]
  exact or_congr Iff.rfl (by constructor <;> intro h <;> linarith)

def taper (r x : ℝ) : ℝ := coneStep ((r+x)/(r/2)) * coneStep ((r-x)/(r/2))

theorem taper_spec {r : ℝ} (hr : 0 < r) :
    ContDiff ℝ ∞ (taper r) ∧ taper r (-r) = 0 ∧ taper r r = 0 ∧
    (∀ x, 0 ≤ taper r x ∧ taper r x ≤ 1) ∧
    (∀ x, |x| ≤ r/2 → taper r x = 1) ∧
    (∀ x, |x| < r/2 → deriv (taper r) x = 0) := by
  have inner (x : ℝ) (hx : |x| ≤ r/2) : taper r x = 1 := by
    obtain ⟨hl,hu⟩ := abs_le.mp hx
    have h₁ : 1 ≤ (r+x)/(r/2) := (one_le_div (half_pos hr)).mpr (by linarith)
    have h₂ : 1 ≤ (r-x)/(r/2) := (one_le_div (half_pos hr)).mpr (by linarith)
    rw [taper,coneStep_one h₁,coneStep_one h₂,one_mul]
  refine ⟨?_,?_,?_,?_,inner,?_⟩
  · exact (coneStep_smooth.comp ((contDiff_const.add contDiff_id).div_const _)).mul
      (coneStep_smooth.comp ((contDiff_const.sub contDiff_id).div_const _))
  · rw [taper,add_neg_cancel,zero_div,coneStep_zero le_rfl,zero_mul]
  · rw [taper,sub_self,zero_div,coneStep_zero le_rfl,mul_zero]
  · intro x
    exact ⟨mul_nonneg (coneStep_nonneg _) (coneStep_nonneg _),
      (mul_le_mul (coneStep_le_one _) (coneStep_le_one _) (coneStep_nonneg _)
        zero_le_one).trans_eq (one_mul _)⟩
  · intro x hx
    have he : taper r =ᶠ[𝓝 x] fun _ => (1:ℝ) := by
      filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hx)] with z hz
      exact inner z (le_of_lt hz)
    exact ((hasDerivAt_const x (1:ℝ)).congr_of_eventuallyEq he).deriv

theorem taper_rate_off_bands {r : ℝ} (hr : 0 < r) (k : Fin (n+1)) (z : Icc lo up)
    (hz : z ∉ leftBand k r ∪ rightBand k r) : deriv (taper r) (z.val k) = 0 := by
  rw [mem_bands_iff] at hz
  exact (taper_spec hr).2.2.2.2.2 _ (lt_of_not_ge hz)

end
end Cusp.SimpleWave
