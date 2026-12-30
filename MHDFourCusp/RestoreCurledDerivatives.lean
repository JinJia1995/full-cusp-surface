import MHDFourCusp.TiltedCurlReduce
import MHDFourCusp.TestedCurlEntrance

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Column

/-- Restore the coefficient derivatives of the two tested variables
without using Raw: the frozen arrays can carry nonzero curls. -/
theorem restore_curled_column_derivatives (c : TimeCoeff) (u : TimeData)
    (X : Dir (Fin 2) → TimeData) (δ : Dir (Fin 2) → Change (Fin 2) State)
    (b : Dir (Fin 2) → Curve (Fin 2) State)
    (dR : Dir (Fin 2) → State) (dJ : Dir (Fin 2) → ℝ)
    (hc : 0 < c.J) (hR : c.M c.R = 0)
    (hb : ∀ ν, (b ν).Realizes c u (X ν) (δ ν))
    (hR' : ∀ ν, HasDerivAt (fun s => ((b ν).coeff s).R) (dR ν) 0)
    (hJ' : ∀ ν, HasDerivAt (fun s => ((b ν).coeff s).J) (dJ ν) 0) :
    c.JL (fun ν => deriv (b ν).Z 0) =
      c.JL (fun ν => c.Z (X ν)) + c.JL (fun ν => c.T u (δ ν)) ∧
    ∀ i, c.JL (fun ν => deriv (Corrected.Bcurve (b ν) i) 0) =
      c.JL (fun ν => Corrected.B c (X ν) i) -
        (u.k i / c.J) • Corrected.bracket c (fun ν => (δ ν).V) dR dJ := by
  constructor
  · simp only [fun ν => (hb ν).derivZ.deriv, Coeff.dZ_restore, Coeff.JL_add]
  · intro i
    have hs (ν : Dir (Fin 2)) :
      deriv (Corrected.speed (b ν)) 0 =
        (δ ν).V + Corrected.dquot c (dR ν) (dJ ν) :=
      (Corrected.hasDerivAt_speed hc (hb ν) (hR' ν) (hJ' ν)).deriv
    have hd (ν : Dir (Fin 2)) :=
      (Corrected.hasDerivAt_B hc (hb ν) (hR' ν) (hJ' ν) i).deriv
    simp_rw [hd, hs, Corrected.JL_sub, Corrected.JL_smul]
    exact congrArg (fun v : State => c.JL (fun ν => Corrected.B c (X ν) i) - v)
      (Corrected.regular_product hc hR (fun ν => (δ ν).V) dR dJ
        (u.k i) (u.k i / c.J) (by field_simp [hc.ne'] <;> ring))

/-- Match the curl sources from the frozen contractions to the
actual pressure-row source vectors of the weighted estimate. -/
theorem tested_curl_vectors_eq (q : PressureRows.Chart) (p : Point)
    (X : Dir (Fin 2) → TimeData) :
    let c := Top.c q p
    let w := fun (i j : Fin 2) => (X (.y i)).w j - (X (.y j)).w i
    testedCurlZ q p (normalCurl X) (transverseCurlK X) w =
      (-(c.M (∑ i, c.C i (normalCurl X i • c.V))) +
        c.J • (∑ i, c.C i (∑ j, c.C j (transverseCurlY c X i j)))) ∧
    ∀ i, testedCurlB q p (normalCurl X) (transverseCurlK X) i =
      c.M (-(normalCurl X i • c.V) + ∑ j, transverseCurlK X i j • c.Ri j) := by
  let c := Top.c q p
  have h (i j : Fin 2) :
      (X (.y i)).w j - (X (.y j)).w i - transverseCurlK X i j • c.V =
        transverseCurlY c X i j := by
    simp only [transverseCurlK, transverseCurlY, Coeff.Y, sub_smul]
    abel
  constructor
  · have hfun :
        (fun i j : Fin 2 =>
          (X (.y i)).w j - (X (.y j)).w i -
            transverseCurlK X i j • c.V) =
        (fun i j : Fin 2 => transverseCurlY c X i j) := by
      funext i j
      exact h i j
    exact congrArg (fun f : Fin 2 → Fin 2 → State =>
      -(c.M (∑ i, c.C i (normalCurl X i • c.V))) +
        c.J • (∑ i, c.C i (∑ j, c.C j (f i j)))) hfun
  · intro i
    rfl

end MHDFourCusp.MHD.PressureWord.Recovery.Product
