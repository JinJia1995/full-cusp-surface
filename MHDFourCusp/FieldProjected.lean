import MHDFourCusp.FieldShape
import MHDFourCusp.FieldWeights

/-!
# Pressure data and the minimizing labels of all four physical projections
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

variable {b q : ℝ} {V : ℝ → ℝ}

theorem pressure_projection (hb : b ∈ fields) (i : Family) (x : ℝ) :
    projection b (pulse V) i x = V x / (2*(1+w b i^2)) := by
  rw [projection,pressure_dual i hb]
  simp [pulse,Prescribed.pair,Prescribed.acoustic]

theorem speed_projection (hb : b ∈ fields) (i : Family) (x : ℝ) :
    genuine i (background b) * projection b (pulse V) i x =
    i.sign * weight b i * V x := by
  rw [pressure_projection hb,← genuine_weight hb]
  ring

theorem projected_slope (hb : b ∈ fields) (i : Family) :
    compression (background b) (pulse V) i =
      fun x => i.sign * weight b i * deriv V x := by
  funext x
  change genuine i (background b) * deriv (projection b (pulse V) i) x = _
  rw [← deriv_const_mul_field,funext (speed_projection (V := V) hb i),deriv_const_mul_field]

theorem Shape.minimizer (h : Shape V q) (hb : b ∈ fields) (i : Family)
    (x : ℝ) (hx : x ≠ label q i) :
    compression (background b) (pulse V) i (label q i) <
      compression (background b) (pulse V) i x := by
  rw [projected_slope hb]
  rcases i.sign_cases with e|e
  · rw [label,e,one_mul] at hx
    simpa only [label,e,one_mul] using mul_lt_mul_of_pos_left (h.strict x hx) (weight_pos hb i)
  · rw [label,e,neg_one_mul] at hx
    have he := mul_lt_mul_of_pos_left (h.strict (-x) (fun e => hx (neg_eq_iff_eq_neg.mp e))) (weight_pos hb i)
    rw [h.odd] at he
    simp only [label,e,neg_one_mul,h.odd]
    linarith only [he]

theorem Shape.curvature (h : Shape V q) (hb : b ∈ fields) (i : Family) :
    0 < deriv (deriv (compression (background b) (pulse V) i)) (label q i) := by
  have m (x : ℝ) : deriv (compression (background b) (pulse V) i) x =
      i.sign * weight b i * deriv (deriv V) x := by
    rw [projected_slope hb,deriv_const_mul_field]
  rw [funext m,deriv_const_mul_field,label]
  rcases i.sign_cases with e|e
  · simpa only [e,one_mul] using mul_pos (weight_pos hb i) h.third
  · rw [e,neg_one_mul,neg_one_mul]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos (weight_pos hb i)) h.third_left

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.pressure_projection
#print axioms MHDFourCusp.MHD.General.SingleBump.speed_projection
#print axioms MHDFourCusp.MHD.General.SingleBump.projected_slope
#print axioms MHDFourCusp.MHD.General.SingleBump.Shape.minimizer
#print axioms MHDFourCusp.MHD.General.SingleBump.Shape.curvature
