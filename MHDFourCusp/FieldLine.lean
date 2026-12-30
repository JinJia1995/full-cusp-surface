import MHDFourCusp.FieldFour

/-!
# The plane symbol on a straight line through a rest state
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

variable {b : ℝ}

abbrev col (b : ℝ) (j : Family) := column j (background b)
abbrev row (b : ℝ) (j : Family) := magnetosonicRow j (background b)
abbrev line (b : ℝ) (j : Family) := variation j (background b)

theorem line_plane (b : ℝ) (j : Family) (t : ℝ) :
    PlaneBlock.Plane b (line b j t) := by
  obtain ⟨a,d,e,g⟩ := (PlaneBlock.mem_tangent _).mp
    (PlaneBlock.column_mem j (background_mag2 b))
  simp [line,variation,PlaneBlock.Plane,a,d,e,g,background_mag0,
    background_S,background_v,background_mag2]

theorem line_pressure (b : ℝ) (j : Family) (t : ℝ) :
    gamma * line b j t p = 1+t*gamma := by
  simp only [line,variation,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,
    column_p,background_p]
  unfold gamma
  ring

theorem line_velocity (b : ℝ) (j : Family) (t : ℝ) :
    line b j t (v 0) = 0+t*c b j := by
  simp only [line,variation,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,
    column_v0,background_v,c_eq]

theorem line_magnetic (hb : b ∈ fields) (j : Family) (t : ℝ) :
    line b j t (mag 1) = 1+t*w b j := by
  simp only [line,variation,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,
    (column_slots j hb).2,background_mag1]

theorem inverse_line (b : ℝ) (j : Family) :
    Twice (fun t => (rho (line b j t))⁻¹) (-1) (1+gamma) := by
  refine inverse_density.congr ?_
  have pos : ∀ᶠ t : ℝ in 𝓝 0, 0 < 1+t*gamma :=
    (show Continuous (fun t : ℝ => 1+t*gamma) by fun_prop).continuousAt.eventually
      (lt_mem_nhds (by simp))
  filter_upwards [pos] with t ht
  rw [PlaneBlock.rho_plane (line_plane b j t),line_pressure,Real.rpow_neg ht.le]

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.line_plane
#print axioms MHDFourCusp.MHD.General.SingleBump.line_pressure
#print axioms MHDFourCusp.MHD.General.SingleBump.line_velocity
#print axioms MHDFourCusp.MHD.General.SingleBump.line_magnetic
#print axioms MHDFourCusp.MHD.General.SingleBump.inverse_line
