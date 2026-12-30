import MHDFourCusp.MaterialPath

/-!
# The induction flux in a translating frame

Only first derivatives of the solution enter. Freezing the velocity
at the centre of a material tube gives an antisymmetric flux and
a remainder proportional to the velocity difference times div B.
-/
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
namespace MHDFourCusp.MHD.Divergence

variable {U : Field} {z : Point}

def frameFlux (U : Field) (a : State) (j i : Fin 3) (p : Point) : ℝ :=
  flux U j i p - a (v j) * field U (mag i) p + a (v i) * field U (mag j) p

theorem frame_swap (U : Field) (a : State) (j i : Fin 3) (p : Point) :
    frameFlux U a j i p = -frameFlux U a i j p := by
  unfold frameFlux flux
  ring

theorem frame_regular (h : ContDiffAt ℝ 1 U z) (a : State) (j i : Fin 3) :
    ContDiffAt ℝ 1 (frameFlux U a j i) z := by
  have reg (k) : ContDiffAt ℝ 1 (field U k) z := (coord k).contDiff.contDiffAt.comp z h
  exact ((((reg (v j)).mul (reg (mag i))).sub
    ((reg (mag j)).mul (reg (v i)))).sub
    (contDiffAt_const.mul (reg (mag i)))).add (contDiffAt_const.mul (reg (mag j)))

theorem frame_derivative (h : DifferentiableAt ℝ U z) (a : State) (j i : Fin 3) :
    D (dx j) (frameFlux U a j i) z = D (dx j) (flux U j i) z -
      a (v j)*D (dx j) (field U (mag i)) z + a (v i)*D (dx j) (field U (mag j)) z := by
  have df : DifferentiableAt ℝ (flux U j i) z :=
    ((field_diff h _).mul (field_diff h _)).sub ((field_diff h _).mul (field_diff h _))
  have scale (b : ℝ) (k : Slot) :
      D (dx j) (fun p => b*field U k p) z = b*D (dx j) (field U k) z := by
    rw [D_mul (differentiableAt_const _) (field_diff h _)]
    simp [D]
  unfold frameFlux
  rw [D_add (df.sub ((differentiableAt_const _).mul (field_diff h _)))
    ((differentiableAt_const _).mul (field_diff h _)),
    D_sub df ((differentiableAt_const _).mul (field_diff h _)),scale,scale]

theorem frame_equation (h : DifferentiableAt ℝ U z) (hs : SolvesAt U z) (a : State) (i : Fin 3) :
    D (flow a) (field U (mag i)) z =
      -(∑ j : Fin 3, D (dx j) (frameFlux U a j i) z) -
        (U z (v i)-a (v i))*divB U z := by
  have eq := induction_conservative h hs i
  have move : D (flow a) (field U (mag i)) z =
      D dt (field U (mag i)) z + ∑ j : Fin 3, a (v j)*D (dx j) (field U (mag i)) z :=
    D_flow (fun _ => a) z _
  simp only [move,frame_derivative h,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  unfold fluxDiv at eq
  change D dt (field U (mag i)) z + _ + U z (v i) * divB U z = 0 at eq
  unfold divB at *
  linarith only [eq]

end MHDFourCusp.MHD.Divergence
end
#print axioms MHDFourCusp.MHD.Divergence.frame_equation
