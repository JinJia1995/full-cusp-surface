import MHDFourCusp.FieldIntegralSum

/-!
# Collecting local and nonlocal contributions to B and Q
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

variable {V : ℝ → ℝ} {q b : ℝ}

theorem projection_eq (V : ℝ → ℝ) (q : ℝ) (hb : b ∈ fields) (i : Family) :
    projection b (pulse V) i q = proj b i * V q := by
  rw [pressure_projection hb,proj]
  ring

theorem B_eq (V : ℝ → ℝ) (q : ℝ) (hb : b ∈ fields) (i : Family) :
    B b (pulse V) i q = V q * (Y₂ b i + 2*mix b i) := by
  rw [B,Y₂,mix,← Finset.sum_neg_distrib,← Finset.sum_neg_distrib,Finset.mul_sum,
    ← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [projection_eq V q hb,← show dSpeed b i j =
    PlaneEquations.speedDerivative i (background b) j from rfl,speed_A hb,N,Δ]
  ring

theorem diagonal_Y (hb : b ∈ fields) (i : Family) :
    genuine i (background b)*Y₁ b i =
      -proj b i * (dG b i + genuine i (background b)*E b i i i) := by
  rw [self_interaction hb,Y₁,← genuine_A hb,mul_div_cancel₀ _ (genuine_ne i (background_oblique hb))]

theorem Shape.Q_eq (h : Shape V q) (hb : b ∈ fields) (i : Family) :
    Q b (pulse V) i q =
      strength V q * (genuine i (background b)*proj b i) * V q *
        (Y₁ b i - 2*mix b i + Y₃ b i) +
      genuine i (background b)*proj b i*interaction V q b i := by
  rw [Q,h.V₂_eq hb,projection_eq V q hb,slope_row hb,
    show deriv V q = -strength V q by simp [strength]]
  have e := congrArg (fun x => strength V q * V q * proj b i * x) (diagonal_Y hb i)
  unfold dG col at e
  dsimp only at e
  linear_combination -e

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.projection_eq
#print axioms MHDFourCusp.MHD.General.SingleBump.B_eq
#print axioms MHDFourCusp.MHD.General.SingleBump.diagonal_Y
#print axioms MHDFourCusp.MHD.General.SingleBump.Shape.Q_eq
