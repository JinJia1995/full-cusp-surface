import MHDFourCusp.TiltedRowSplit

/-!
# Two shares for the original row

The normal image estimate uses the inverse of the tilted clock
matrix. Its Young parameter is a fraction of the normal damping.
A second fraction measures the allowed expenditure of compression.
Neither fraction depends on the number of letters in a word.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
noncomputable section
namespace MHDFourCusp.MHD.PressureEnergy.Fields
open Cusp

variable {ι : Type} (I : Finset ι)

/-- A uniform input estimate is squared before summing over the words. -/
def nativeRowCost (C : ℝ) : ℝ := (I.card : ℝ) * (2*C^2)

theorem native_input_squares (u : ι → ℝ) (E : ι → State) {g C H S : ℝ}
    (hg : 0 < g) (hH : 0 ≤ H) (hu : ∀ i ∈ I, 0 ≤ u i)
    (hE : ∀ i ∈ I, u i * ‖E i‖ ≤ C * (Real.sqrt H + S)) :
    (∑ i ∈ I, (u i * ‖g • E i‖)^2) ≤ g^2 * nativeRowCost I C * (H+S^2) := by
  have hsq : (Real.sqrt H + S)^2 ≤ 2*(H+S^2) := by
    nlinarith only [sq_nonneg (Real.sqrt H-S), Real.sq_sqrt hH]
  calc
    _ ≤ ∑ _i ∈ I, g^2 * (C^2 * (2*(H+S^2))) := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hg, mul_left_comm, mul_pow]
      have h₁ := pow_le_pow_left₀ (mul_nonneg (hu i hi) (norm_nonneg _)) (hE i hi) 2
      rw [mul_pow C] at h₁
      exact mul_le_mul_of_nonneg_left
        (h₁.trans (mul_le_mul_of_nonneg_left hsq (sq_nonneg C))) (sq_nonneg g)
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,nativeRowCost]; ring

theorem lower_image_shares (f : Fields) (p : Point) (a : Fin 2 → ℝ)
    (u : ι → ℝ) (Z E : ι → State)
    (hu : f.U p ∈ Ω) (hs : ∀ i : Fin 2, axis (f.U p) i.succ ≤ 7/4)
    (ha : ∑ i, |a i| ≤ 1/4)
    (hm : |f.m p| * bound (f.U p) (f.K p) (f.Λ p) ≤ 1/2)
    (hw : ∀ i ∈ I, 0 ≤ u i)
    {g ε c r C R H V S τ η : ℝ}
    (hg : 0 < g) (hd : 0 < f.m' p) (hτ : 0 < τ) (hη : 0 ≤ η)
    (hr : c*g*ε ≤ r) (hR : 1 ≤ R) (hV : 0 ≤ V) (hH : 0 ≤ H) (hHV : H ≤ R*V)
    (hE : ∀ i ∈ I, u i * ‖E i‖ ≤ C * (Real.sqrt H + S))
    (hsmall : 6 * ‖f.A p‖ * nativeRowCost I C * R ≤ τ * η * c * ε * f.m' p) :
    f.lowerImageWork p a I u Z (fun i => g • E i) ≤
      (τ*g*f.m' p) * f.lowerNormalSum p a I u Z + (η*r)*V + (η*c*g*ε)*S^2 := by
  have hδ : 0 < τ*g*f.m' p := by positivity
  have hy := f.lower_image_sum p a I u Z (fun i => g • E i) hu hs ha hm hw hδ
  have hsum := native_input_squares I u E hg hH hw hE
  let d := f.m' p
  let B := nativeRowCost I C
  have hd' : 0 < d := hd
  have hB : 0 ≤ B := by unfold B nativeRowCost; positivity
  have hcost : (6*‖f.A p‖/(τ*g*d)) * (∑ i ∈ I, (u i * ‖g • E i‖)^2) ≤
      (η*r)*V + (η*c*g*ε)*S^2 := by
    have hcomp : H + S^2 ≤ R*(V+S^2) := by
      rw [mul_add]
      exact add_le_add hHV (le_mul_of_one_le_left (sq_nonneg S) hR)
    calc
      _ ≤ (6*‖f.A p‖/(τ*g*d)) * (g^2 * B * (R*(V+S^2))) :=
        mul_le_mul_of_nonneg_left
          (hsum.trans (mul_le_mul_of_nonneg_left hcomp (by positivity))) (by positivity)
      _ = (6*‖f.A p‖*B*R) * ((g/(τ*d)) * (V+S^2)) := by field_simp; ring
      _ ≤ (τ*η*c*ε*d) * ((g/(τ*d)) * (V+S^2)) :=
        mul_le_mul_of_nonneg_right hsmall (by positivity)
      _ = (η*(c*g*ε))*V + (η*c*g*ε)*S^2 := by field_simp; ring
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hη) hV) le_rfl
  rw [add_assoc]
  exact hy.trans (add_le_add_left hcost _)

end MHDFourCusp.MHD.PressureEnergy.Fields

#print axioms MHDFourCusp.MHD.PressureEnergy.Fields.lower_image_shares
