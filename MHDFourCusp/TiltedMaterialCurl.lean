import MHDFourCusp.TiltedMaterialBackground
import MHDFourCusp.TestedCurlPair

/-!
# Size of both transverse corrections

The correction to each row is the curl of the good unknown Y.
Writing it as the W curl minus the K curl times V retains the
physical factor ε² in the second part.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
open Cusp
open PressureEnergy (Coeff Graph Col)
open PressureRows (Axis)
open Recovery.Product

def sideCurl (b : Coeff) (X : PressureEnergy.Dir → Col) (i : Axis) : State :=
  ∑ j, b.C j (transverseCurlY b X i j)

theorem side_curl_split (b : Coeff) (X : PressureEnergy.Dir → Col) (i : Axis) :
    b.ehat (lowerCurlRows b X) i = b.ehat (lowerNativeRows b X) i + sideCurl b X i := by
  simp only [lowerCurlRows,Column.Coeff.ehat,sideCurl]
  abel

theorem side_curl_size (b : Coeff) (X : PressureEnergy.Dir → Col)
    {P ε J : ℝ} (hP : 1 ≤ P) (he : 0 ≤ ε) (he₁ : ε ≤ 1) (hJ : J ≤ 1)
    (hc : ∀ i, ‖b.C i‖ ≤ P) (hV : ‖b.V‖ ≤ P*ε^2) :
    let k := transverseCurlK X
    let w := fun i j => (X (.y i)).w j - (X (.y j)).w i
    Real.sqrt J * (∑ i, ‖sideCurl b X i‖) ≤ P^2 * curlSize J ε 0 k w := by
  intro k w
  have hP₀ := zero_le_one.trans hP
  have hr := Real.sqrt_nonneg J
  have ht : Real.sqrt J * ε ≤ 1 :=
    (mul_le_of_le_one_left he (Real.sqrt_le_one.mpr hJ)).trans he₁
  have hP₂ : P ≤ P^2 := by simpa only [sq] using le_mul_of_one_le_right hP₀ hP
  have h₀ (i j : Axis) : ‖transverseCurlY b X i j‖ ≤ ‖w i j‖ + (P*ε^2)*|k i j| := by
    have hy : transverseCurlY b X i j = w i j - k i j • b.V := by
      unfold w k transverseCurlY transverseCurlK Column.Coeff.Y
      rw [sub_smul]
      abel
    rw [hy]
    refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
    rw [norm_smul,Real.norm_eq_abs,mul_comm (P*ε^2)]
    exact mul_le_mul_of_nonneg_left hV (abs_nonneg _)
  have h₁ (i j : Axis) :
      Real.sqrt J * ‖b.C j (transverseCurlY b X i j)‖ ≤
        P^2 * (ε * |k i j| + Real.sqrt J * ‖w i j‖) := by
    have hv := ((b.C j).le_opNorm _).trans (mul_le_mul (hc j) (h₀ i j) (norm_nonneg _) hP₀)
    calc
      _ ≤ Real.sqrt J * (P * (‖w i j‖ + (P*ε^2)*|k i j|)) :=
        mul_le_mul_of_nonneg_left hv hr
      _ = P^2 * ((Real.sqrt J*ε) * (ε * |k i j|)) + P * (Real.sqrt J * ‖w i j‖) := by ring
      _ ≤ P^2 * (ε * |k i j|) + P^2 * (Real.sqrt J * ‖w i j‖) := by
        exact add_le_add (mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left (mul_nonneg he (abs_nonneg _)) ht) (sq_nonneg P))
          (mul_le_mul_of_nonneg_right hP₂ (mul_nonneg hr (norm_nonneg _)))
      _ = _ := (mul_add _ _ _).symm
  have h₂ (i : Axis) : Real.sqrt J * ‖sideCurl b X i‖ ≤
      ∑ j, P^2 * (ε * |k i j| + Real.sqrt J * ‖w i j‖) := by
    unfold sideCurl
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hr).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => h₁ i j
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun i _ => h₂ i).trans_eq ?_
  simp only [curlSize,Pi.zero_apply,abs_zero,Finset.sum_const_zero,mul_zero,zero_add,
    Finset.mul_sum,mul_add,Finset.sum_add_distrib]

theorem side_error_size (b : Coeff) (X : PressureEnergy.Dir → Col)
    {P ε J u A B S : ℝ} (hP : 1 ≤ P) (he : 0 ≤ ε) (he₁ : ε ≤ 1) (hJ : J ≤ 1)
    (hc : ∀ i, ‖b.C i‖ ≤ P) (hV : ‖b.V‖ ≤ P*ε^2) (hu : 0 ≤ u)
    (hn : ∀ i, u * (Real.sqrt J * ‖b.ehat (lowerNativeRows b X) i‖) ≤ A*S)
    (hs : u * curlSize J ε 0 (transverseCurlK X)
      (fun i j => (X (.y i)).w j - (X (.y j)).w i) ≤ B*S) :
    (∑ i, u * (Real.sqrt J * ‖b.ehat (lowerCurlRows b X) i‖)) ≤ (2*A + P^2 * B)*S := by
  have hr := Real.sqrt_nonneg J
  have h₀ : u * (Real.sqrt J * (∑ i, ‖sideCurl b X i‖)) ≤ P^2 * (B*S) := by
    refine (mul_le_mul_of_nonneg_left (side_curl_size b X hP he he₁ hJ hc hV) hu).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hs (sq_nonneg _)
  have h₁ (i : Axis) : u * (Real.sqrt J * ‖b.ehat (lowerCurlRows b X) i‖) ≤
      A*S + u * (Real.sqrt J * ‖sideCurl b X i‖) := by
    rw [side_curl_split]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (norm_add_le _ _) hr) hu).trans ?_
    rw [mul_add,mul_add]
    exact add_le_add (hn i) le_rfl
  refine (Finset.sum_le_sum fun i _ => h₁ i).trans ?_
  rw [Finset.sum_add_distrib]
  rw [Finset.mul_sum,Finset.mul_sum] at h₀
  refine (add_le_add le_rfl h₀).trans_eq ?_
  rw [Fin.sum_univ_two]
  ring

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
end
