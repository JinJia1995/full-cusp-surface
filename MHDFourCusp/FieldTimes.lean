import MHDFourCusp.FieldProjected

/-!
# The four time coefficients and the pressure-induced spatial shift
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

variable {b q : ℝ} {V : ℝ → ℝ} {i : Family}

theorem Shape.rate_eq (h : Shape V q) (hb : b ∈ fields) (i : Family) :
    rate b (pulse V) i = strength V q * weight b i := by
  rw [rate_at (a := label q) i (h.minimizer hb i),projected_slope hb,label,strength]
  rcases i.sign_cases with e|e <;> simp only [e,one_mul,neg_one_mul,h.odd] <;> ring

theorem Shape.positive (h : Shape V q) (hb : b ∈ fields) (i : Family) :
    0 < rate b (pulse V) i := by
  rw [h.rate_eq hb]
  exact mul_pos h.amplitude (weight_pos hb i)

theorem Shape.fast_time (h : Shape V q) (hb : b ∈ fields) (hi : i.branch = 1) :
    arrival b (pulse V) i = 1/(strength V q * Hf b) := by
  rw [arrival,h.rate_eq hb,weight_fast b hi]

theorem Shape.slow_time (h : Shape V q) (hb : b ∈ fields) (hi : i.branch = -1) :
    arrival b (pulse V) i = 1/(strength V q * Hs b) := by
  rw [arrival,h.rate_eq hb,weight_slow b hi]

/-- The pressure contribution shifts the four spatial intercepts by the same
amount in absolute value, independently of b. -/
theorem Shape.offset (h : Shape V q) (hb : b ∈ fields) (i : Family) :
    label q i + arrival b (pulse V) i *
      (genuine i (background b) * projection b (pulse V) i (label q i)) =
    i.sign * (q + V q / strength V q) := by
  have ha : V (label q i) = V q := by
    rcases i.sign_cases with e|e <;> simp only [label,e,one_mul,neg_one_mul,h.even]
  rw [speed_projection hb,ha,arrival,h.rate_eq hb,label]
  have hm := h.amplitude
  have hw := weight_pos hb i
  field_simp
  ring

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.Shape.rate_eq
#print axioms MHDFourCusp.MHD.General.SingleBump.Shape.positive
#print axioms MHDFourCusp.MHD.General.SingleBump.Shape.fast_time
#print axioms MHDFourCusp.MHD.General.SingleBump.Shape.slow_time
#print axioms MHDFourCusp.MHD.General.SingleBump.Shape.offset
