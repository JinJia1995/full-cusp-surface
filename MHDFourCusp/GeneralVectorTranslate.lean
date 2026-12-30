import MHDFourCusp.GeneralVectorRoom
import MHDFourCusp.TiltedDatumCutoff

/-!
# Translating a localized trace without changing its difference energy
-/
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.GraphVector.Centered
open Cusp FullShear Set Filter Topology
open Divergence (Point Field SolvesAt dt dx)
open scoped ContDiff
variable {u₀ : State}

variable {U : State} {R : Space → ℝ} {g : Datum} {ρ E : ℝ}

def move (U : State) (g : Datum) : Datum := fun y => g y + (U-rest)

theorem move_smooth (U : State) (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (move U g) :=
  hg.add contDiff_const

theorem move_periods (U : State) (hp : Periods g) : Periods (move U g) :=
  fun i y => congrArg (· + (U-rest)) (hp i y)

theorem move_difference (U : State) (R : Space → ℝ) (g : Datum) :
    input R (move U g) - base U = input R g - GraphVector.base := by
  funext z
  change profile R (move U g) (Cartesian.spaceProj 2 z) - (Aug.pair U 0 : Aux) =
    profile R g (Cartesian.spaceProj 2 z) - (Aug.pair rest 0 : Aux)
  apply Aug.state_ext
  · simp only [profile,map_sub,Aug.physical_pair,move]
    abel
  · simp [profile]

theorem move_density (U : State) (hR : ContDiff ℝ ∞ R) (hg : ContDiff ℝ ∞ g) (n : ℕ) :
    Cusp.Entry.spatialDensity Cartesian.e none n (input R (move U g)) (base U) =
      Cusp.Entry.spatialDensity Cartesian.e none n (input R g) GraphVector.base := by
  funext z
  unfold Cusp.Entry.spatialDensity
  apply Finset.sum_congr rfl
  intro α _
  have h := congrArg (Chain.mixed Cartesian.e α) (move_difference U R g)
  have h₀ : ContDiff ℝ ∞ (base U) := contDiff_const
  have h₁ : ContDiff ℝ ∞ GraphVector.base := contDiff_const
  rw [Chain.mixed_sub _ _ (input_smooth hR (move_smooth U hg)) h₀,
    Chain.mixed_sub _ _ (input_smooth hR hg) h₁] at h
  exact congrArg (fun v => ‖v‖^2) (congrFun h z)

theorem move_bound (U : State) (hR : ContDiff ℝ ∞ R) (hg : ContDiff ℝ ∞ g)
    (h : GraphVector.Bound (Metric.closedBall rest ρ) E R g) :
    Bound U (Metric.closedBall U ρ) E R (move U g) := by
  unfold Bound StripNorm.SliceBound
  rw [move_density U hR hg]
  refine ⟨?_,h.2⟩
  intro z
  let y := Cartesian.spaceProj 2 (datumAx.cylinder 0 z)
  have val : profile R g y ∈ box (Metric.closedBall rest ρ) := h.1 z
  change profile R (move U g) y ∈ box (Metric.closedBall U ρ)
  simp only [box,mem_setOf,profile,Aug.physical_pair,Aug.passive_pair,
    Metric.mem_closedBall,dist_eq_norm] at val ⊢
  rw [move,show g y + (U-rest) - U = g y-rest by abel]
  exact val

end MHDFourCusp.MHD.GraphVector.Centered
end
#print axioms MHDFourCusp.MHD.GraphVector.Centered.move_smooth
#print axioms MHDFourCusp.MHD.GraphVector.Centered.move_periods
#print axioms MHDFourCusp.MHD.GraphVector.Centered.move_difference
#print axioms MHDFourCusp.MHD.GraphVector.Centered.move_density
#print axioms MHDFourCusp.MHD.GraphVector.Centered.move_bound
