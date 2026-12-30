import MHDFourCusp.FieldFirst
import MHDFourCusp.GeneralCapExpansion

/-!
# From physical pressure charts to two orders of the scaled time difference
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

open Comparison (Expansion)
open MHDFourCusp.Cauchy (SurfaceData)

variable {V : ℝ → ℝ} {b q ε C S : ℝ} {T X : SurfaceData}

/-- Formula (8.9), with independent y for each family. -/
def Location (b q ε C : ℝ) (V : ℝ → ℝ) (T X : SurfaceData) : Prop :=
  ∀ i y, |T i y - (1/(strength V q * weight b i)/ε + shift b V q i)| ≤ C*ε ∧
    |X i y - (c b i * T i y + i.sign*(q+V q/strength V q))| ≤ C*ε

theorem locate (h : Shape V q) (hb : b ∈ fields)
    (expansion : ∀ i, Expansion (prediction h hb i) ε C (T i) (X i)) :
    Location b q ε (2*C+3) V T X := by
  intro i y
  obtain ⟨ht,hs,hc,hx⟩ := leading h hb i
  have err := (expansion i).1 y 0 (by decide)
  rw [norm_iteratedFDeriv_zero,norm_iteratedFDeriv_zero,Real.norm_eq_abs,Real.norm_eq_abs] at err
  simpa only [ht,hs,hc,hx] using err

theorem Location.compare (loc : Location b q ε C V T X) (h : Shape V q)
    (hb : b ∈ fields) (he : ε ∈ Ioo (0:ℝ) 1)
    (hc : 0 < C) (hs : 0 < S) (bound : ∀ i, |shift b V q i| ≤ S) :
    BranchGaps b q ε (2*(C+S)) V T := by
  intro i j hi hj y z
  have u := (loc i y).1
  have v := (loc j z).1
  rw [weight_fast b hi] at u
  rw [weight_slow b hj] at v
  exact estimate hb h.amplitude he hc hs (bound i) (bound j) u v

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.locate
#print axioms MHDFourCusp.MHD.General.SingleBump.Location.compare
