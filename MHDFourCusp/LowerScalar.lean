import MHDFourCusp.RecoveryProductLower
import MHDFourCusp.LowerRowUnweighted
import MHDFourCusp.LowerRows

/-!
# The two regions for the lower normal test

The same error appears twice. With a factor J we use the full energy.
Without J we use the unweighted column bound at the center. On the
exterior we use J ≥ j₀, only once.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.LowerTest
open Cusp Set
open PressureRows (Chart)
open PressureEnergy (Box event)
open PressureEnergy.Solution (graph Bounds)
open Top (Tube μ)
open Hierarchy (w positive lower raw)
open Recovery.Product (power Data density size scale Coefficients LowerUniform)
open StripNorm (UniformTest)

variable {q : Chart} {b : Box} {cut : ℝ → ℝ} {u : State} {r R D c₀ t : ℝ}
  {ν δ c L : ℝ} {N : ℕ} {α : Word} {x : Point} {K : Set Q} {M H : ℝ}
  {U P m A J₀ : ℝ}


variable {d η E X Y Z W I j V B F T κ : ℝ}

/-- The absorption condition is expressed as a product, so we do
not have to divide by the multiplier derivative. -/
theorem young (hh : 0 ≤ H) (hη : 0 ≤ η) (hd : 0 ≤ d)
    (hz : 0 ≤ Z) (hw : 0 ≤ W) (hx : X^2 ≤ H*Z) (hy : Y^2 ≤ P*W)
    (ht : A^2 * H * P ≤ η*d) :
    A * X * Y ≤ 1/4 * (d * Z) + η * W := by
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul hx hy (sq_nonneg _) (mul_nonneg hh hz))
    (sq_nonneg A)
  have h₂ := mul_le_mul_of_nonneg_right ht (mul_nonneg hz hw)
  have hr : 0 ≤ 1/4 * (d * Z) + η * W := by positivity
  have h₃ : (A * X * Y)^2 ≤ (1/4 * (d * Z) + η * W)^2 := by
    linarith only [h₁,h₂,sq_nonneg (1/4 * (d * Z) - η * W)]
  exact (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) hr).mp (by rwa [sq_abs]))

/-- The product multiplied by J. The derivative of the next word
costs at most the factor κ, as does the error. -/
theorem transverse (hj : 0 ≤ j) (hw : 0 ≤ W) (ht : 0 ≤ T) (hE : 0 ≤ E) (hf : 0 ≤ F)
    (hu : 1 ≤ κ) (hv : 0 ≤ V)
    (h₁ : W * √j * T ≤ V) (h₂ : W * √j * E ≤ B * κ * V)
    (h₃ : W * √j * F ≤ 2 * κ * V) :
    W^2 * (j * T * (T + E + F)) ≤ (3+B) * κ * V^2 := by
  have he : W * √j * (T+E+F) ≤ (3+B)*κ*V := by
    rw [mul_add, mul_add]
    linarith only [h₁,h₂,h₃,le_mul_of_one_le_left hv hu]
  have hh := mul_le_mul h₁ he (by positivity) hv
  calc
    _ = (W * √j * T) * (W * √j * (T+E+F)) := by
      conv => lhs; rw [← Real.sq_sqrt hj]
      ring
    _ ≤ _ := hh.trans_eq (by ring)

/-- Away from the core there is no division by the small compression
rate. That distinction matters when j₀ has size ε^4. -/
theorem exterior (hj : 0 < J₀) (hj' : J₀ ≤ j) (ha : 0 ≤ A)
    (ht : 0 ≤ T) (hE : 0 ≤ E) (hf : 0 ≤ F) (hl : 0 ≤ L) (hx : X ≤ L*T)
    (h : W^2 * (j * T * (T + E + F)) ≤ I) :
    W^2 * (A * X * (T+E)) ≤ A * L / J₀ * I := by
  have h₁ : X * (T+E) ≤ L * (T*(T+E+F)) :=
    (mul_le_mul_of_nonneg_right hx (add_nonneg ht hE)).trans
      ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hf) (mul_nonneg hl ht)).trans_eq
        (by ring))
  have h₂ := mul_le_mul_of_nonneg_left hj' (show 0 ≤ W^2*(T*(T+E+F)) by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ hj]
  linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ W^2*A*J₀ by positivity),
    mul_le_mul_of_nonneg_left h₂ (mul_nonneg ha hl),mul_le_mul_of_nonneg_left h (mul_nonneg ha hl)]

end MHDFourCusp.MHD.PressureWord.LowerTest
end
