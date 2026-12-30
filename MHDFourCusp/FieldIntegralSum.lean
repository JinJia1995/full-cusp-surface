import MHDFourCusp.FieldLocal
import MHDFourCusp.FieldSplit

/-!
# Three remaining integrals and the formula for the quadratic amplitude
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

variable {V : ℝ → ℝ} {q b : ℝ}
variable {i j k : Family}

/-- For each i only the three pairs avoiding i remain. -/
def interaction (V : ℝ → ℝ) (q b : ℝ) (i : Family) :=
  three i fun j k => Z b i j k * crossing V q b i j k

theorem other_wave (hb : b ∈ fields) (V : ℝ → ℝ) (q : ℝ) (hj : i ≠ j) (hk : i ≠ k) :
    waveTerm V q b i j k = proj b i * (Z b i j k * crossing V q b i j k) := by
  rw [wave_formula hb,row_other hb i j k hk,row_other hb i k j hj,Z]
  have hd := proj_pos b i
  have hu := distinct_gap hb hj
  have hv := distinct_gap hb hk
  field_simp
  ring

theorem remaining (hb : b ∈ fields) (V : ℝ → ℝ) (q : ℝ) (i : Family) :
    three i (waveTerm V q b i) = proj b i * interaction V q b i := by
  have h (n : Fin 3) : i ≠ others i n := by cases i <;> fin_cases n <;> decide
  unfold three interaction
  rw [other_wave hb V q (h 0) (h 1),other_wave hb V q (h 0) (h 2),
    other_wave hb V q (h 1) (h 2),three]
  ring

theorem Shape.V₂_eq (h : Shape V q) (hb : b ∈ fields) (i : Family) :
    V₂ b (pulse V) i q =
      -(strength V q)*V q*E b i i i*proj b i*proj b i +
      -(strength V q)*V q*2*proj b i*mix b i +
      strength V q*V q*proj b i*Y₃ b i + proj b i*interaction V q b i := by
  change initialShift b (pulse V) i q + (∑ j, ∑ k with j < k, waveTerm V q b i j k) = _
  rw [h.initial_term hb,split_matrix (localTerm V q b i) i,
    split_pairs _ i (wave_zero V q b i) (wave_swap V q b i),other_local hb,
    remaining hb,← h.cancel_all hb]
  change localTerm V q b i i i + _ + _ + _ = localTerm V q b i i i + _ + _ + _
  ring

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.other_wave
#print axioms MHDFourCusp.MHD.General.SingleBump.remaining
#print axioms MHDFourCusp.MHD.General.SingleBump.Shape.V₂_eq
