import MHDFourCusp.TiltedClockCurl

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Column
open Column.Dir

variable (c : TimeCoeff) (x : Dir (Fin 2) → TimeData)

/-- All additional state terms are either in the range of M or
multiplied by J. The Y curl is not set to zero. -/
theorem clock_Z_curl_contraction (e : Errors (Fin 2) State)
    (hR : c.M c.R = 0) (hRi : ∀ i, c.M (c.Ri i) = c.C i c.R)
    (h₁ : c.J • c.D₀ (fun ν => (x ν).v) + c.Z (x a) + c.s (x a) • c.R -
      c.J • (∑ i, c.s (x (y i)) • c.Ri i) =
        e.v + ∑ i, c.C i (e.compat i - normalCurl x i • c.V))
    (h₂ : ∀ i, c.D₀ (fun ν => c.Y (x ν) i) + c.Z (x (y i)) +
      c.s (x (y i)) • c.R = c.ehat e i + ∑ j, c.C j (transverseCurlY c x i j)) :
    c.JL (fun ν => c.Z (x ν)) =
      c.M (e.v + ∑ i, c.C i (e.compat i)) + c.J • (∑ i, c.C i (c.ehat e i)) +
        (-(c.M (∑ i, c.C i (normalCurl x i • c.V))) +
          c.J • ∑ i, c.C i (∑ j, c.C j (transverseCurlY c x i j))) := by
  have hf := Cusp.Flux.frozen_state c.M.toLinearMap Finset.univ
    (fun i => (c.C i).toLinearMap) c.R c.Ri hR hRi c.J (c.s (x a))
    (fun i => c.s (x (y i))) _ _ (fun i => c.D₀ (fun ν => c.Y (x ν) i) +
      c.Z (x (y i))) (fun i => c.ehat e i + ∑ j, c.C j (transverseCurlY c x i j)) h₁ h₂
  refine (Eq.trans ?_ hf).trans ?_
  · rw [Coeff.JL, ← c.D₀_C (fun ν => c.Z (x ν)), c.D₀_Z]
    simp only [ContinuousLinearMap.coe_coe,map_add,map_smul,Finset.sum_add_distrib,smul_add]
    abel
  simp only [ContinuousLinearMap.coe_coe,map_add,map_sub,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,smul_add]
  abel

end MHDFourCusp.MHD.PressureWord.Recovery.Product
