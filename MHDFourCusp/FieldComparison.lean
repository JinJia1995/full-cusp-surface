import MHDFourCusp.FieldError
import MHDFourCusp.FieldCorrection
import MHDFourCusp.FourSurfaces

/-!
# Comparing all angles of the fast and slow surfaces
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

open MHDFourCusp.Cauchy (SurfaceData)

variable {V : ℝ → ℝ} {b q ε C S : ℝ} {i j : Family} {T X : SurfaceData}

def difference (b m : ℝ) := polynomial (b^2)/(m*denominator b)

/-- One pair of surface times. The first inequality retains the two
order-one corrections. The last two place any possible change of order
in a field interval of width O(ε). -/
structure GapEstimate (b m ε K α β u v : ℝ) : Prop where
  second : |ε*(u-v) - (difference b m + ε*(α-β))| ≤ K*ε^2
  leading : |ε*(u-v) - difference b m| ≤ K*ε
  fast : 32*m*K*ε < b₀-b → (b₀-b)/(32*m*ε) < v-u
  slow : 32*m*K*ε < b-b₀ → (b-b₀)/(32*m*ε) < u-v

theorem estimate {m u v α β : ℝ} (hb : b ∈ fields) (hm : 0 < m)
    (he : ε ∈ Ioo (0:ℝ) 1) (hc : 0 < C) (hs : 0 < S)
    (ha : |α| ≤ S) (hb' : |β| ≤ S)
    (hu : |u - (1/(m*Hf b)/ε + α)| ≤ C*ε)
    (hv : |v - (1/(m*Hs b)/ε + β)| ≤ C*ε) :
    GapEstimate b m ε (2*(C+S)) α β u v := by
  have e := leading_error he hc ha hb' hu hv
  have hh := he.1
  have small : 0 < 32*m*(2*(C+S))*ε := by positivity
  refine ⟨?_,?_,?_,?_⟩
  · rw [difference,← time_difference hb hm]
    exact (pair_error hh hu hv).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hs]) (sq_nonneg _))
  · rw [difference,← time_difference hb hm]
    exact e
  · intro lt
    exact resolve hh hm (leading_error he hc hb' ha hv hu)
      (fast_before hb (sub_pos.mp (small.trans lt)).le hm) lt
  · intro lt
    exact resolve hh hm e (slow_before hb (sub_pos.mp (small.trans lt)).le hm) lt

/-- Quantitative comparison for all four pairs at independent angles. -/
def BranchGaps (b q ε K : ℝ) (V : ℝ → ℝ) (T : SurfaceData) : Prop :=
  ∀ i j : Family, i.branch = 1 → j.branch = -1 → ∀ y z,
    GapEstimate b (strength V q) ε K (shift b V q i) (shift b V q j) (T i y) (T j z)

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.estimate
