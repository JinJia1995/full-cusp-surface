import MHDFourCusp.TiltedSignedCorrected

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Column
open Column.Dir

variable (c : TimeCoeff) (x : Dir (Fin 2) → TimeData)

def normalCurl (i : Fin 2) : ℝ := (x a).k i - (x (y i)).j
def transverseCurlK (i j : Fin 2) : ℝ := (x (y i)).k j - (x (y j)).k i
def transverseCurlY (i j : Fin 2) : State := c.Y (x (y i)) j - c.Y (x (y j)) i

theorem clock_red3_with_curl (e : Errors (Fin 2) State) (i : Fin 2)
    (hc : (x a).w i - c.J • (x (y i)).v -
      (∑ j, (x (y i)).k j • c.Ri j) - (x (y i)).j • c.V = e.compat i) :
    c.Y (x a) i = c.J • (x (y i)).v +
      (∑ j, (x (y i)).k j • c.Ri j) + e.compat i -
        normalCurl x i • c.V := by
  rw [Coeff.Y, ← hc, normalCurl,sub_smul]
  abel

/-- This uses the unswapped transverse sum. It does not require any
of the last three compatibility fields of Column.Raw. -/
theorem clock_Y_with_curl (e : Errors (Fin 2) State) (i : Fin 2)
    (hk : c.D₀ (fun ν => (x ν).k i) + c.J * c.s (x (y i)) = e.k i)
    (hw : c.along (fun ν => (x ν).w i) + (∑ j, c.D j ((x (y j)).w i)) +
      c.M (x (y i)).v + c.s (x (y i)) • (c.R + c.J • c.V) -
      (∑ j, (x (y j)).k i • c.C j c.V) = e.w i)
    (hc : (x a).w i - c.J • (x (y i)).v -
      (∑ j, (x (y i)).k j • c.Ri j) - (x (y i)).j • c.V = e.compat i) :
    c.JL (fun ν => c.Y (x ν) i) =
      c.J • c.ehat e i - (c.J * c.s (x (y i))) • c.R +
        c.M (e.compat i + ∑ j, (x (y i)).k j • c.Ri j - normalCurl x i • c.V) := by
  have hY : c.D₀ (fun ν => c.Y (x ν) i) + (∑ j, c.C j (c.Y (x (y j)) i)) =
      c.ehat e i - c.s (x (y i)) • c.R - c.M (x (y i)).v := by
    simp only [Coeff.Y,c.D₀_sub,c.D₀_smul,map_sub,map_smul,Finset.sum_sub_distrib,Coeff.ehat]
    rw [← hw, ← hk, ← c.D₀_C (fun ν => (x ν).w i)]
    simp only [add_smul,smul_add,smul_smul,mul_comm (c.s (x (y i)))]
    abel
  rw [Coeff.JL, ← c.D₀_C (fun ν => c.Y (x ν) i), hY, clock_red3_with_curl c x e i hc]
  simp only [map_add,map_sub,map_smul,smul_sub,smul_add,smul_smul]
  abel

/-- The two surviving compatibility errors in the B column have an
explicit left factor M. In particular no scalar division by J survives. -/
theorem clock_B_curl_contraction (e : Errors (Fin 2) State) (i : Fin 2)
    (hRi : ∀ j, c.M (c.Ri j) = c.C j c.R)
    (hY : c.JL (fun ν => c.Y (x ν) i) =
      c.J • c.ehat e i - (c.J * c.s (x (y i))) • c.R +
        c.M (e.compat i + ∑ j, (x (y i)).k j • c.Ri j - normalCurl x i • c.V))
    (hS : c.JL (fun ν => ((x ν).k i / c.J) • c.R) =
        (e.k i - c.J * c.s (x (y i))) • c.R + ∑ j, (x (y j)).k i • c.C j c.R) :
    c.JL (fun ν => Corrected.B c (x ν) i) =
      c.J • c.ehat e i + c.M (e.compat i) - e.k i • c.R +
        c.M (-(normalCurl x i • c.V) + ∑ j, transverseCurlK x i j • c.Ri j) := by
  unfold Corrected.B
  rw [Corrected.JL_sub,hY,hS]
  simp only [transverseCurlK,sub_smul,Finset.sum_sub_distrib,map_add,map_sub,map_neg,
    map_sum,map_smul,hRi]
  abel

end MHDFourCusp.MHD.PressureWord.Recovery.Product
