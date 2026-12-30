import MHDFourCusp.TiltedCurlState

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Column
open Column.Dir

variable (c : TimeCoeff) (x : Dir (Fin 2) → TimeData)

/-- Reduction of the actual v and normal compatibility rows. The
compatibility defect occurs inside the state flux with its sign intact. -/
theorem clock_red1_with_curl (e : Errors (Fin 2) State)
    (hv : c.J • c.along (fun ν => (x ν).v) + c.M (x a).v +
      c.J • (∑ i, c.D i (x (y i)).v) +
      (∑ i, c.C i (∑ j, (x (y i)).k j • c.Ri j)) +
      c.s (x a) • c.R - c.J • (∑ i, c.s (x (y i)) • c.Ri i) = e.v)
    (hc : ∀ i, (x a).w i - c.J • (x (y i)).v -
      (∑ j, (x (y i)).k j • c.Ri j) - (x (y i)).j • c.V = e.compat i) :
    c.J • c.D₀ (fun ν => (x ν).v) + c.Z (x a) + c.s (x a) • c.R -
      c.J • (∑ i, c.s (x (y i)) • c.Ri i) =
        e.v + ∑ i, c.C i (e.compat i - normalCurl x i • c.V) := by
  have hd := congrArg (fun u : State => c.J • u) (c.D₀_C (fun ν => (x ν).v))
  simp only [smul_add] at hd
  have hY (i : Fin 2) : c.Y (x a) i =
      c.J • (x (y i)).v + (∑ j, (x (y i)).k j • c.Ri j) +
        (e.compat i - normalCurl x i • c.V) := by
    rw [clock_red3_with_curl c x e i (hc i)]
    abel
  have hz : c.Z (x a) = c.M (x a).v + (c.J • (∑ i, c.C i (x (y i)).v) +
      (∑ i, c.C i (∑ j, (x (y i)).k j • c.Ri j)) +
        ∑ i, c.C i (e.compat i - normalCurl x i • c.V)) := by
    simp only [Coeff.Z, hY, map_add, map_smul, Finset.sum_add_distrib, Finset.smul_sum]
  rw [hz, ← hv]
  rw [show c.J • c.D₀ (fun ν => (x ν).v) =
    c.J • c.along (fun ν => (x ν).v) + c.J • (∑ i, c.D i (x (y i)).v) -
      c.J • (∑ i, c.C i (x (y i)).v) from eq_sub_of_add_eq hd]
  abel

/-- Reduction of the transverse actual rows without replacing their
curl by the original-coordinate zero identity. -/
theorem clock_red2_with_curl (e : Errors (Fin 2) State) (i : Fin 2)
    (hk : c.D₀ (fun ν => (x ν).k i) + c.J * c.s (x (y i)) = e.k i)
    (hw : c.along (fun ν => (x ν).w i) + (∑ j, c.D j ((x (y j)).w i)) +
      c.M (x (y i)).v + c.s (x (y i)) • (c.R + c.J • c.V) -
      (∑ j, (x (y j)).k i • c.C j c.V) = e.w i) :
    c.D₀ (fun ν => c.Y (x ν) i) + c.Z (x (y i)) +
      c.s (x (y i)) • c.R = c.ehat e i + ∑ j, c.C j (transverseCurlY c x i j) := by
  have hswap (j : Fin 2) : c.Y (x (y i)) j =
      c.Y (x (y j)) i + transverseCurlY c x i j := by
    unfold transverseCurlY
    abel
  have hz : c.Z (x (y i)) = c.M (x (y i)).v +
      ((∑ j, c.C j ((x (y j)).w i)) - ∑ j, (x (y j)).k i • c.C j c.V) +
      ∑ j, c.C j (transverseCurlY c x i j) := by
    have hbase : (∑ j, c.C j (c.Y (x (y j)) i)) =
        ((∑ j, c.C j ((x (y j)).w i)) - ∑ j, (x (y j)).k i • c.C j c.V) := by
      simp only [Coeff.Y, map_sub, map_smul, Finset.sum_sub_distrib]
    conv_lhs => rw [Coeff.Z]
    calc
      _ = c.M (x (y i)).v +
          ((∑ j, c.C j (c.Y (x (y j)) i)) +
            ∑ j, c.C j (transverseCurlY c x i j)) := by
        congr 1
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hswap j, map_add]
      _ = _ := by rw [hbase]; abel
  rw [hz, c.D₀_Y, Coeff.ehat, ← hw, ← hk, ← c.D₀_C (fun ν => (x ν).w i)]
  rw [add_smul, smul_add, smul_smul, mul_comm (c.s (x (y i)))]
  abel

/-- Corrected frozen geometry uses only the k row and the physical
kernel identity, not the lost commuting-coordinate compatibilities. -/
theorem clock_frozen_slope_from_k (e : Errors (Fin 2) State) (i : Fin 2)
    (hJ : 0 < c.J) (hR : c.M c.R = 0)
    (hk : c.D₀ (fun ν => (x ν).k i) + c.J * c.s (x (y i)) = e.k i) :
    c.JL (fun ν => ((x ν).k i / c.J) • c.R) =
      (e.k i - c.J * c.s (x (y i))) • c.R + ∑ j, (x (y j)).k i • c.C j c.R := by
  have hs : (fun ν => ((x ν).k i / c.J) • c.R) =
      (fun ν => c.J⁻¹ • (x ν).k i • c.R) := by
    funext ν
    rw [smul_smul, div_eq_mul_inv, mul_comm]
  rw [hs, Corrected.JL_smul c c.J⁻¹ (fun ν => (x ν).k i • c.R), Coeff.JL,
    ← c.D₀_C (fun ν => (x ν).k i • c.R), c.D₀_smul (fun ν => (x ν).k i) c.R,
    map_smul, hR, smul_zero, zero_add, smul_smul, inv_mul_cancel₀ hJ.ne', one_smul,
    eq_sub_of_add_eq hk]
  simp only [map_smul]

end MHDFourCusp.MHD.PressureWord.Recovery.Product
