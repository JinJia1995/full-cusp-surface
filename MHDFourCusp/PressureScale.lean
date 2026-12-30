import MHDFourCusp.PressureTrial
import MHDFourCusp.LowerMatrixScale

/-!
# Dependence on the width of the lower multiplier

The exterior lower bound on the spacing is η ε⁴. A single inverse
power of this bound suffices for every term. The cutoff contribution
is independent of the multiplier derivative.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Closing
open Cusp Set
open PressureRows (Chart Eigen)
open PressureEnergy (Box event)
open PressureEnergy.Solution (graph Bounds)
open Top (Tube μ)
open Hierarchy (sliceSup energy damping augmented vol EndSigns bigBound CollarData)
open LowerMatrix (Prepared)
open scoped ContDiff

variable {q : Chart} {b : Box} {cut : ℝ → ℝ} {u : State} {r R D c₀ t : ℝ}
  {ν δ c L : ℝ} {N : ℕ} {α : Word} {x : Point} {K : Set Q} {M H : ℝ}
  {V S δ₁ B C j J₀ T A I E Z O : ℝ}


variable {η κ ε ν₀ Δ X Y Z₀ : ℝ}


theorem weaken (he : 0 < ε) (hu : ε ≤ 1) (hx : 0 ≤ X) : X ≤ X/ε^4 :=
  (le_div_iff₀ (pow_pos he 4)).mpr (mul_le_of_le_one_right hx (pow_le_one₀ he.le hu))

theorem add_scaled (h₁ : X ≤ Y/ε^4) (h₂ : A ≤ B/ε^4) :
    X+A ≤ (Y+B)/ε^4 := by rw [add_div]; exact add_le_add h₁ h₂

theorem mul_scaled (h₁ : X ≤ Y/ε^4) (h₂ : 0 ≤ A) :
    A*X ≤ A*Y/ε^4 := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h₁ h₂

theorem right_scaled (h₁ : X ≤ Y/ε^4) (h₂ : 0 ≤ A) :
    X*A ≤ Y*A/ε^4 := by rw [mul_comm X,mul_comm Y]; exact mul_scaled h₁ h₂

theorem source_scaled (he : 0 < ε) (hu : ε ≤ 1) (hL : 1 ≤ L)
    (hU : 0 ≤ E) (hP : 0 ≤ Z) (N : ℕ) (η : ℝ) :
    LowerTest.sourceCost N E Z L (η*ε^4) ≤ LowerTest.sourceCost N E Z L η / ε^4 := by
  unfold LowerTest.sourceCost
  apply right_scaled _ (LowerTest.row_nonneg _ hU hP)
  refine add_scaled (weaken he hu (LowerRows.price_nonneg hL)) ?_
  simp only [div_eq_mul_inv,mul_inv_rev]
  exact le_of_eq (by ring)


namespace Constants
variable (k : Constants q.e u r R D c₀ K δ₁ M H V L S j N)

theorem coefficient_scaled (g : Recovery.Bounds q.e u r R δ₁ B M H C K)
    (he : 0 < ε) (hu : ε ≤ 1) (hη : 0 < η) (hn : 0 ≤ ν₀) (hc : 0 < c) :
    k.coefficient c (η*ε^4) (ν₀/ε) ≤ k.coefficient c η ν₀ / ε^4 := by
  unfold coefficient LowerTest.fee LowerTest.cost
  apply add_scaled (weaken he hu k.high_pos)
  refine right_scaled ?_ (zero_le_one.trans (Hierarchy.constant_one g.test))
  refine mul_scaled ?_ (Nat.cast_nonneg _)
  refine add_scaled ?_ (weaken he hu (LowerTest.share_pos N hc).le)
  exact add_scaled (source_scaled he hu k.large
    ((zero_le_one.trans k.products).trans (le_max_left _ _)) k.price_pos N η)
    (LowerMatrix.cost_scaled he hu k.first.large hη hn g.test.major)

theorem load_scaled (g : Recovery.Bounds q.e u r R δ₁ B M H C K)
    (he : 0 < ε) (hu : ε ≤ 1) (hη : 0 < η) (hn : 0 ≤ ν₀)
    (hc : 0 < c) (hE : 0 ≤ E) (b : Box) (A : ℝ) :
    Sobolev.load b E (k.coefficient c (η*ε^4) (ν₀/ε)) (k.edgeCost b A) ≤
      Sobolev.load b E (k.coefficient c η ν₀) (k.edgeCost b A) / ε^4 :=
  add_scaled (right_scaled (k.coefficient_scaled g he hu hη hn hc)
    (add_nonneg (Hierarchy.vol_pos b (left_mem_Icc.mpr b.time)) hE))
      (weaken he hu (k.edgeCost_nonneg b A))

end Constants
end MHDFourCusp.MHD.PressureWord.Closing
end
