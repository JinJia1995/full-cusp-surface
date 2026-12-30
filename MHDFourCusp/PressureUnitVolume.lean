import MHDFourCusp.PressureVolumeSeparateClock
import MHDFourCusp.RecoveryUnitRemainder

/-! The geometric source retains its own bound. The unit recovery and
the actual raw-to-measured mass comparison enter separately. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Hierarchy
open Cusp Set Filter Topology
open PressureRows (Chart)
open PressureEnergy (Box event)
open PressureEnergy.Solution (graph Bounds)
open StripNorm (UniformTest testedCost topWords lowPower)
open Cusp.Equivalence (Compare)
open Top (Tube μ)
open Recovery.Product (Slope Uniform topCost errorCost)

def rest_units (b : Box) (q : Chart) (cut : ℝ → ℝ) (N : ℕ)
    (ν B M H M_g T t : ℝ) :=
  baseRest b q cut ν M_g H N t +
    μ b q t ^ (-(4:ℝ)/5) * ((∑ α ∈ topWords Index N, topTerm b q N B M H T 1 α t) +
                            topCollar b q N t)

def volumePrice_units (N : ℕ) (U T B M H M_g Q₀ : ℝ) :=
  (StripNorm.geoSourceCost (Fin 2) M_g H * errorCost N U T +
    (topWords Index N).card * topCost N U T B M H T 1) * Q₀

variable {q : Chart} {b : Box} {cut : ℝ → ℝ} {u : State} {r R D c₀ t : ℝ}
  {ν δ c L : ℝ} {N : ℕ} {α : Word} {x : Point} {K : Set Q}
  {M H G S B T M_g Q₀ : ℝ}
variable (h : Tube b q cut u r R D c₀)
include h

theorem volume_paid_units (a : Bounds b q cut ν δ c L) (e : EndSigns b q G)
    (p : Uniform q.e K N (bigBound S R G L) T)
    (hk : b.On (fun x => state q x ∈ K))
    (sources : Recovery.SourceOn b q M H)
    (ht : t ∈ Icc b.start b.stop) (hn : 2 ≤ N) (ha : sliceSup b q N S t)
    (hA : 2 ≤ 9/10 * (N:ℝ) - 6/5 * Weights.s₀ 3)
    (hmass : direct b q N t ≤ Q₀ * augmented b q cut ν N t) :
    rest_units b q cut N ν B M H M_g T t ≤
      volumePrice_units N (bigBound S R G L) T B M H M_g Q₀ *
      μ b q t ^ (-(4:ℝ)/5) * augmented b q cut ν N t + unpaid b q cut ν N t := by
  let U := bigBound S R G L
  let X := StripNorm.geoSourceCost (Fin 2) M_g H
  let Y := X * errorCost N U T + (topWords Index N).card * topCost N U T B M H T 1
  have hp := full_slope h a e ht
  have hm := h.clock.pos t ht
  have hx : 0 ≤ X := StripNorm.geoSourceCost_nonneg _ _ _
  have hy : 0 ≤ Y := add_nonneg (mul_nonneg hx (Recovery.Product.errorCost_nonneg _ _ _))
    (mul_nonneg (Nat.cast_nonneg _) (Recovery.Product.topCost_nonneg _ _ _ _ _ _ _ _))
  have h₁ : sourceFactor M_g H (μ b q t) * errorSum b q N t ≤
      X * μ b q t ^ (-(4:ℝ)/5) * (errorCost N U T * direct b q N t) := by
    have hh := mul_le_mul_of_nonneg_left (p.error_sum_units hk h ht hn ha hp)
      (mul_nonneg hx (Real.rpow_pos_of_pos hm (-(4:ℝ)/5)).le)
    refine le_trans (le_of_eq ?_) hh
    rw [mul_assoc X, ← mul_assoc (_ ^ (-(4:ℝ)/5)),← Real.rpow_add hm,
      show -(4:ℝ)/5+8/5=4/5 by norm_num]
    unfold sourceFactor X
    ring
  have h₂ : (∑ α ∈ topWords Index N, topTerm b q N B M H T 1 α t) ≤
      (topWords Index N).card * (topCost N U T B M H T 1 * direct b q N t) := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_le_sum fun α hα => p.top_mass_units hk h sources ht hn ha hp hA hα
  have h₃ := mul_le_mul_of_nonneg_left h₂ (Real.rpow_pos_of_pos hm (-(4:ℝ)/5)).le
  have h₄ := mul_le_mul_of_nonneg_left hmass
    (mul_nonneg hy (Real.rpow_pos_of_pos hm (-(4:ℝ)/5)).le)
  unfold rest_units baseRest geoRest volumePrice_units unpaid augmented
  dsimp only [Y,X,U] at h₁ h₃ h₄
  unfold augmented at h₄
  rw [mul_add]
  linarith only [h₁,h₃,h₄]

end MHDFourCusp.MHD.PressureWord.Hierarchy
end

#print axioms MHDFourCusp.MHD.PressureWord.Hierarchy.volume_paid_units
