import MHDFourCusp.PressureResidual
import MHDFourCusp.RecoveryProduct

/-!
# All top order and geometric volume integrals

The geometric source comes with μ^(4/5). The square of the complete
commutator costs at most μ^(-8/5), so the result is integrable. The
top order normal equation requires the separate recovery estimate.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Hierarchy
open Cusp Set Filter Topology
open PressureRows (Chart)
open PressureEnergy (Box event)
open PressureEnergy.Solution (graph Bounds)
open StripNorm (UniformTest testedCost topWords lowPower)
open scoped ContDiff
open Cusp.Equivalence (Compare)
open Top (Tube μ)

variable {q : Chart} {b : Box} {cut : ℝ → ℝ} {u : State} {r R D c₀ t : ℝ}
  {ν δ c L : ℝ} {N : ℕ} {α : Word} {x : Point} {K : Set Q} {M H : ℝ}

variable {P F G A S P₁ C₁ B C H₀ δ₁ : ℝ}

variable {T W : ℝ}

open Recovery.Product (Slope Uniform topCost errorCost)

def slopeCost (G L : ℝ) := max (√(2*G)) L

def bigBound (S R G L : ℝ) := max S (max R (slopeCost G L))


def volumePrice (N : ℕ) (U T B M H C D : ℝ) :=
  (StripNorm.geoSourceCost (Fin 2) M H * errorCost N U T +
    (topWords Index N).card * topCost N U T B M H C D) * constant M H

def unpaid (b : Box) (q : Chart) (cut : ℝ → ℝ) (ν : ℝ) (N : ℕ) (t : ℝ) :=
  geoCollar b q N t + weighted b q (lower N) (lowerRest b q cut ν) t +
    μ b q t ^ (-(4:ℝ)/5) * topCollar b q N t

variable (h : Tube b q cut u r R D c₀)
include h

theorem full_slope (a : Bounds b q cut ν δ c L) (e : EndSigns b q G)
    (ht : t ∈ Icc b.start b.stop) : Slope b q (slopeCost G L) t := by
  intro z hz i hi
  cases i with
  | none => exact (hi rfl).elim
  | some j =>
    cases j using Fin.cases with
    | zero =>
      have he : Top.dJ q (event t z) .a = step (some 0) q.J (event t z) :=
        PressureEnergy.partial_eq ((h.smooth t ht z hz).valid.J_D 0).diff .a
      rw [← he]
      exact (slope_bound h e t ht z hz).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
    | succ k =>
      have hd := (h.smooth t ht z hz).valid
      have he : PressureEnergy.partialD (.y k) q.J (event t z) =
          step (sideIndex k) q.J (event t z) :=
        PressureEnergy.partial_eq (hd.J_D 0).diff _
      change |step (sideIndex k) q.J (event t z)| ≤ _
      rw [← he]
      exact ((a.compression t ht z hz).gradient k).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))

variable (g : Recovery.Bounds q.e u r R δ₁ B M H C K)
include g

theorem volume_paid (a : Bounds b q cut ν δ c L) (e : EndSigns b q G)
    (p : Uniform q.e K N (bigBound S R G L) T)
    (ht : t ∈ Icc b.start b.stop) (hn : 2 ≤ N) (ha : sliceSup b q N S t)
    (hA : 2 ≤ 9/10 * (N:ℝ) - 6/5 * Weights.s₀ 3) :
    rest b q cut N ν B M H C D t ≤
      volumePrice N (bigBound S R G L) T B M H C D *
      μ b q t ^ (-(9:ℝ)/10) * augmented b q cut ν N t + unpaid b q cut ν N t := by
  let U := bigBound S R G L
  let X := StripNorm.geoSourceCost (Fin 2) M H
  let Y := X * errorCost N U T + (topWords Index N).card * topCost N U T B M H C D
  have hp := full_slope h a e ht
  have hm := h.clock.pos t ht
  have hx : 0 ≤ X := StripNorm.geoSourceCost_nonneg _ _ _
  have hy : 0 ≤ Y := add_nonneg (mul_nonneg hx (Recovery.Product.errorCost_nonneg _ _ _))
    (mul_nonneg (Nat.cast_nonneg _) (Recovery.Product.topCost_nonneg _ _ _ _ _ _ _ _))
  have h₁ : sourceFactor M H (μ b q t) * errorSum b q N t ≤
      X * μ b q t ^ (-(4:ℝ)/5) * (errorCost N U T * direct b q N t) := by
    have hh := mul_le_mul_of_nonneg_left (p.error_sum g h ht hn ha hp)
      (mul_nonneg hx (Real.rpow_pos_of_pos hm (-(4:ℝ)/5)).le)
    refine le_trans (le_of_eq ?_) hh
    rw [mul_assoc X, ← mul_assoc (_ ^ (-(4:ℝ)/5)),← Real.rpow_add hm,
      show -(4:ℝ)/5+8/5=4/5 by norm_num]
    unfold sourceFactor X
    ring
  have h₂ : (∑ α ∈ topWords Index N, topTerm b q N B M H C D α t) ≤
      (topWords Index N).card * (topCost N U T B M H C D * direct b q N t) := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_le_sum fun α hα => p.top_mass g h ht hn ha hp hA hα
  have h₃ := mul_le_mul_of_nonneg_left h₂ (Real.rpow_pos_of_pos hm (-(4:ℝ)/5)).le
  have h₄ := mul_le_mul_of_nonneg_left (compare h a g.test (on_range h g) N ht).reverse
    (mul_nonneg hy (Real.rpow_pos_of_pos hm (-(4:ℝ)/5)).le)
  have h₅ := compare_cost hm (h.mu_le_one ht) (show -(9:ℝ)/10 ≤ -4/5 by norm_num)
    (nonneg h a N ht).1 (mul_nonneg hy (zero_le_one.trans (constant_one g.test))) (vol_pos b ht) le_rfl
  unfold rest baseRest geoRest volumePrice unpaid augmented
  dsimp only [Y,X,U] at h₁ h₃ h₄ h₅
  linarith only [h₁,h₃,h₄,h₅]

end MHDFourCusp.MHD.PressureWord.Hierarchy
end
