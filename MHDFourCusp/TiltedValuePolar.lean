import MHDFourCusp.PressureOperator
import ValueRate

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureRows.Frame

variable (q : Frame)

def fixedProject (v : State) : State := v - q.ℓ v • q.R

def polarizedValueDerivative (h : Data) : State :=
  -(q.σ' h • q.F) - q.σ • q.F' h - q.G' h -
    (q.Λ' h - h.J * q.σ - q.J * q.σ' h) • q.V

theorem polarized_derivative (h : Data) :
    q.polarizedValueDerivative h =
      -q.fixedProject (q.G' h) - q.σ • q.R' h -
        (q.J * q.σ) • h.V - q.Λ' h • q.V := by
  simp only [polarizedValueDerivative,fixedProject,Frame.F,Frame.F',Frame.σ',
    smul_add,sub_smul,smul_smul,neg_smul]
  module

theorem polarized_slope_cancellation (h : Data) (hV : q.ℓ q.V = 0) :
    q.polarizedValueDerivative h =
      -q.fixedProject (q.M h.V + q.div h.W - q.drift h.K q.V + q.low h.U) -
        q.σ • q.R' h - (q.J * q.σ) • h.V - q.ΛU h.U • q.V := by
  rw [polarized_derivative,Frame.G'_eq,Frame.skew_eq,Frame.Λ']
  simp only [fixedProject, map_add, map_sub, map_smul,hV,smul_zero,sub_zero,add_smul]
  module

end MHDFourCusp.MHD.PressureRows.Frame

namespace MHDFourCusp.MHD.PressureWord
open Cusp
open PressureRows (Chart HasD)

theorem value_rhs_frame (q : Chart) (x : Point) :
    ValueRate.rhs (symbols q.e) (state q x) =
      (-(q.frame x).G - (q.frame x).σ • (q.frame x).F,
        (q.frame x).Λ - (q.frame x).J * (q.frame x).σ) := by
  rfl

theorem value_rhs_fixed_projection (q : Chart) (x a : Point) (v : q.Valid x) :
    HasD x a
      (fun z =>
        let f := ValueRate.rhs (symbols q.e) (state q z)
        f.1 - f.2 • (q.frame x).V)
      ((q.frame x).polarizedValueDerivative (q.jet a x)) := by
  have hF : HasD x a (fun z => (q.frame z).F) ((q.frame x).F' (q.jet a x)) :=
    (v.F_D a).congr (v.J_positive.mono fun z hz => (q.F_eq hz.ne').symm)
  have hU := ((HasD.const x a (0 : State)).sub (v.G_D a)).sub ((v.σ_D a).smul hF)
  have hΦ := (v.speed_D a).sub ((v.J_D a).smul (v.σ_D a))
  have hp := hU.sub (hΦ.smul (HasD.const x a (q.frame x).V))
  have hv := hp.congr (Filter.Eventually.of_forall fun z => by
    simp only [value_rhs_frame,zero_sub,smul_eq_mul]
    rfl)
  refine hv.change ?_
  simp only [PressureRows.Frame.polarizedValueDerivative,smul_zero,add_zero,
    zero_sub,smul_eq_mul]
  rw [show (q.frame x).J = q.J x from rfl]
  module

end MHDFourCusp.MHD.PressureWord
