import Equivalence
import Coupling

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery
open Cusp Column

variable {ι E : Type*} [Fintype ι] [Nonempty ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The residual state and its corrected fine test are controlled by the
same top-column square. In particular an endpoint source proportional to
the residual does not have to be estimated by the energy of all words. -/
theorem endpoint_same_column_pair
    (c : Coeff ι E) (u : Data ι E) (A : LocalEnergy.Form E) {δ M L : ℝ}
    (hb : Equivalence.Bounds c δ M) (hδ : 0 < δ) (hl : Equivalence.Lower c δ)
    (hJ : 0 < c.J) (hR : c.ℓ c.R = 1) (hV : c.ℓ c.V = 0)
    (huV : c.ℓ u.v = 0) (huW : ∀ i, c.ℓ (u.w i) = 0)
    (hA : ∀ v, ‖v‖^2 ≤ L * A v v) :
    let T := (c.Z u,Corrected.B c u)
    let D := (2*M+1) * ((2*M+1) * M * (2*M+1))
    2 * (‖T‖ * ‖(u.v,u.w)‖) ≤ (1+D) * L *
      Coupling.square A T.1 T.2 := by
  intro T D
  classical
  let S := Coupling.square A T.1 T.2
  have hEq := Equivalence.equivtop (u := u) hb hδ hl hJ hR hV huV huW
  have hD : 0 ≤ D := zero_le_one.trans hEq.one
  have hT : ‖T.1‖^2 + Equivalence.sq T.2 ≤ L*S := by
    unfold S Coupling.square
    rw [mul_add]
    refine add_le_add (hA _) ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hA (T.2 i)
  have hPi (v : ι → E) : ‖v‖^2 ≤ Equivalence.sq v := by
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖v i‖) Finset.univ_nonempty
    have hv : ‖v‖ ≤ ‖v i‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      (fun j => hi j (Finset.mem_univ _))
    exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hv).trans
      (Finset.single_le_sum (f := fun j => ‖v j‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  have hProd (v : E × (ι → E)) : ‖v‖^2 ≤ ‖v.1‖^2 + Equivalence.sq v.2 := by
    rw [Prod.norm_def]
    rcases le_total ‖v.1‖ ‖v.2‖ with h | h
    · rw [max_eq_right h]
      exact (hPi _).trans (le_add_of_nonneg_left (sq_nonneg _))
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (Equivalence.sq_nonnegative _)
  have hV0 : ‖(u.v,u.w)‖^2 ≤ D*(L*S) := by
    refine (hProd _).trans ?_
    have h0 : 0 ≤ Equivalence.sq u.k / c.J^2 := div_nonneg (Equivalence.sq_nonnegative _) (sq_nonneg _)
    exact (le_add_of_nonneg_right h0).trans (hEq.reverse.trans (mul_le_mul_of_nonneg_left hT hD))
  have hTT : ‖T‖^2 ≤ L*S := (hProd T).trans hT
  calc
    _ ≤ ‖T‖^2 + ‖(u.v,u.w)‖^2 := by nlinarith only [sq_nonneg (‖T‖-‖(u.v,u.w)‖)]
    _ ≤ L*S + D*(L*S) := add_le_add hTT hV0
    _ = _ := by ring

end MHDFourCusp.MHD.PressureWord.Recovery

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.endpoint_same_column_pair
