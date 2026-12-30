import MHDFourCusp.PressureVolume
import MHDFourCusp.FullCoefficientsTame

/-! The volume part of recovery retains its own four-fifths exponent.
The three unpaid terms are unchanged. -/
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

variable (h : Tube b q cut u r R D c₀)
include h

variable (g : Recovery.Bounds q.e u r R δ₁ B M H C K)
include g

theorem volume_paid_four_fifths (a : Bounds b q cut ν δ c L) (e : EndSigns b q G)
    (p : Uniform q.e K N (bigBound S R G L) T)
    (ht : t ∈ Icc b.start b.stop) (hn : 2 ≤ N) (ha : sliceSup b q N S t)
    (hA : 2 ≤ 9/10 * (N:ℝ) - 6/5 * Weights.s₀ 3) :
    rest b q cut N ν B M H C D t ≤
      volumePrice N (bigBound S R G L) T B M H C D *
      μ b q t ^ (-(4:ℝ)/5) * augmented b q cut ν N t + unpaid b q cut ν N t := by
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
  have h₅ : (Y * constant M H) * μ b q t ^ (-(4:ℝ)/5) * energy b q cut ν N t ≤
      (Y * constant M H) * μ b q t ^ (-(4:ℝ)/5) *
        (vol b t + energy b q cut ν N t) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (vol_pos b ht))
      (mul_nonneg (mul_nonneg hy (zero_le_one.trans (constant_one g.test)))
        (Real.rpow_pos_of_pos hm _).le)
  unfold rest baseRest geoRest volumePrice unpaid augmented
  dsimp only [Y,X,U] at h₁ h₃ h₄ h₅
  linarith only [h₁,h₃,h₄,h₅]

omit h g in
theorem volumePrice_smul (N : ℕ) (U P B M H C D k : ℝ) :
    volumePrice N U (k*P) B M H C D = k^2 * volumePrice N U P B M H C D := by
  unfold volumePrice Recovery.Product.errorCost Recovery.Product.topCost
    Recovery.Product.reducedCost Recovery.Product.rowCost Recovery.Product.nonlinearCost
    Recovery.Product.singleCost
  ring

/-- For a fixed physical compact, couple the full coefficient estimate
to the recovery volume without charging the lower-volume exponent. -/
theorem scaled_recovery_volume {e : PressureRows.Eigen}
    (hK : IsCompact K) (hreg : ∀ z ∈ K, (symbols e).RegularAt z)
    (hU : 1 ≤ bigBound S R G L) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → q.e = e.scaled ε →
      ∀ (a : Bounds b q cut ν δ c L) (signs : EndSigns b q G)
        (ht : t ∈ Icc b.start b.stop), 2 ≤ N → sliceSup b q N S t →
        2 ≤ 9/10 * (N:ℝ) - 6/5 * Weights.s₀ 3 →
        rest b q cut N ν B M H C D t ≤
          (volumePrice N (bigBound S R G L) P B M H C D / ε^2) *
          μ b q t ^ (-(4:ℝ)/5) * augmented b q cut ν N t + unpaid b q cut ν N t := by
  obtain ⟨P,hP,p⟩ := Recovery.Product.uniform_scaled_full N hK hU hreg
  refine ⟨P,hP,?_⟩
  intro ε he hu eq a signs ht hn hs hN
  have hp : Uniform q.e K N (bigBound S R G L) (P/ε) := eq.symm ▸ p ε he hu
  have hh := volume_paid_four_fifths h g a signs hp ht hn hs hN
  have eqPrice : volumePrice N (bigBound S R G L) (P/ε) B M H C D =
      volumePrice N (bigBound S R G L) P B M H C D / ε^2 := by
    rw [div_eq_inv_mul, volumePrice_smul, div_eq_mul_inv, inv_pow, mul_comm]
  simpa only [eqPrice] using hh

include h g in
theorem accounted_with_separate_recovery {C₀ : ℝ}
    (a : Bounds b q cut ν δ c L) (hs : Recovery.Small b q δ₁)
    (w₀ : Top.Controlled q.e u r R D C₀) (hc : 0 ≤ C₀)
    (ge : Top.Envelope q.e u r H₀) (hH : 0 < H₀) (hN : Top.Large N C₀ c₀)
    (hA : 2 ≤ 9/10 * (N:ℝ) - 6/5 * Weights.s₀ 3) (hn : 2 ≤ N)
    (v : StripNorm.GeoRange (symbols q.e) K D P)
    (s : StripNorm.GeoFormCost (symbols q.e) Top.form K D P F)
    (hF : 0 ≤ F) (z : Top.Range q.e K D P₁ C₁) (e : EndSigns b q G)
    (hv : valueCost q K N A) (p : Uniform q.e K N (bigBound S R G L) T)
    (ht : t ∈ Ico b.start b.stop) (ha : sliceSup b q N S t) :
    ∃ d, HasDerivWithinAt (energy b q cut ν N) d (Ici t) t ∧
      d + damping b q cut ν c c₀ N t ≤
        priceSum N c₀ L H₀ R A S M H P F G P₁ B C D *
          μ b q t ^ (-(9:ℝ)/10) * augmented b q cut ν N t +
        volumePrice N (bigBound S R G L) T B M H C D *
          μ b q t ^ (-(4:ℝ)/5) * augmented b q cut ν N t + unpaid b q cut ν N t := by
  obtain ⟨d,hd,estimate⟩ := accounted h g a hs w₀ hc ge hH hN hA hn v s hF z e hv ht ha
  have hvol := volume_paid_four_fifths h g a e p (Ico_subset_Icc_self ht) hn ha hA
  exact ⟨d,hd,estimate.trans (by linarith only [hvol])⟩

end MHDFourCusp.MHD.PressureWord.Hierarchy

#print axioms MHDFourCusp.MHD.PressureWord.Hierarchy.volume_paid_four_fifths

#print axioms MHDFourCusp.MHD.PressureWord.Hierarchy.scaled_recovery_volume

#print axioms MHDFourCusp.MHD.PressureWord.Hierarchy.accounted_with_separate_recovery
