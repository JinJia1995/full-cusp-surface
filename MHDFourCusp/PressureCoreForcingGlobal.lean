import MHDFourCusp.PressureCoreProjectionGlobal

/-! The two actual projected forcing rows in fixed physical units. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.CoreProjection
open Cusp
open PressureRows (Eigen)
open scoped ContDiff

def projectedForceAt (e : Eigen) (z : Q) : Out :=
  project (forcing e z)

theorem projectedForceAt_smooth {e : Eigen} {z : Q}
    (h : (symbols e).RegularAt z) : ContDiffAt ℝ ∞ (projectedForceAt e) z :=
  project.contDiff.contDiffAt.comp z (forcing_smooth h)

theorem model_fixed_global {e : Eigen} {z : Q} {ε : ℝ} (he : ε ≠ 0) :
    (symbols (e.scaled ε)).model z = fixedModel ε ((symbols e).model z) := by
  have h (v : State) : ((symbols (e.scaled ε)).model z).RU v =
      ε • ((symbols e).model z).RU v := by
    rw [Normal.Symbols.model_RU, fixed_vector_derivative_global e z he]
    rfl
  have hh : ((symbols (e.scaled ε)).model z).RU = ε • ((symbols e).model z).RU :=
    ContinuousLinearMap.ext h
  unfold fixedModel SmallFrozen.scaleModel
  rw [← hh]
  rfl

theorem forcing_fixed_global {e : Eigen} {z : Q} {ε : ℝ} (he : ε ≠ 0) :
    project (forcing (e.scaled ε) z) =
      force0 ((symbols e).coeff z) ((symbols e).model z) +
      ε • force1 ((symbols e).coeff z) ((symbols e).model z) := by
  rw [project_apply]
  change projectedForce ((symbols (e.scaled ε)).coeff z) ((symbols (e.scaled ε)).model z) = _
  rw [coeff_fixed_global he, model_fixed_global he]
  exact force_fixed he _ _

end MHDFourCusp.MHD.PressureWord.CoreProjection
