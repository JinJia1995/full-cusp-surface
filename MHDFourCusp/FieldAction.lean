import MHDFourCusp.FieldSymbol

/-!
# Two derivatives of the longitudinal matrix on a fixed eigenvector
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

variable {b : ℝ}

theorem pressure_term (b : ℝ) (j k : Family) :
    Twice (fun t => (rho (line b j t))⁻¹ * (1+w b k+t*(w b j*w b k)))
      (-1+(w b j-1)*w b k) (1+gamma+(1+gamma-2*w b j)*w b k) := by
  have e := (inverse_line b j).mul (Twice.affine (1+w b k) (w b j*w b k))
  simp only [line,variation_zero,background_rho,inv_one] at e
  convert e using 1 <;> ring

theorem action_twice (hb : b ∈ fields) (j k : Family) :
    Twice (fun t => longitudinal (line b j t) (col b k))
      (firstAction b j k) (secondAction b j k) := by
  simp_rw [action_line hb]
  have x : Twice (fun t => (1+t*gamma)*c b k) (gamma*c b k) 0 := by
    simpa only [smul_eq_mul,zero_mul] using (Twice.affine 1 gamma).scale (c b k)
  have z : Twice (fun t => (rho (line b j t))⁻¹ * (-b*w b k))
      (b*w b k) (-b*(1+gamma)*w b k) := by
    have e := (inverse_line b j).scale (-b*w b k)
    simp only [smul_eq_mul] at e
    convert e using 1 <;> ring
  have g := x.four (pressure_term b j k) z
    (Twice.affine (c b k - b*(-(b*w b k)/c b k)) (w b j*c b k))
  simpa only [zero_smul,zero_add] using ((Twice.affine 0 (c b j)).scale (col b k)).add g

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.pressure_term
#print axioms MHDFourCusp.MHD.General.SingleBump.action_twice
