import MHDFourCusp.PressureGeoSum

/-!
# Costs which do not require a commutator estimate

The differentiated value equation and the coefficient terms of the
first three rows are estimated by a single multiple of μ^(-9/10).
The other terms contain a commutator or a derivative of a cut-off.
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

variable {P F B A S P₁ C₁ : ℝ}

def basePrice (N : ℕ) (A S M H P F B P₁ : ℝ) :=
  familyValue N A S * constant M H + (1 + geoCost P F B * constant M H) +
    2 * coefficientCost H P₁ * constant M H

def baseRest (b : Box) (q : Chart) (cut : ℝ → ℝ) (ν M H : ℝ) (N : ℕ) (t : ℝ) :=
  geoRest b q N M H t + weighted b q (lower N) (lowerRest b q cut ν) t

theorem split_left (b : Box) (q : Chart) (t : ℝ) (N : ℕ) :
    weighted b q (positive N) (valueLeft b q) t =
      μ b q t ^ (-(1:ℝ)/2) * (2 * weighted b q (positive N)
        (fun α => b.mass (Top.valueSq q α)) t) +
        (geoSum b q N t + geoCollar b q N t) := by
  unfold geoSum geoCollar weighted
  rw [Finset.mul_sum, Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  unfold valueLeft geoTerm
  ring

variable (h : Tube b q cut u r R D c₀)
include h

theorem budget_bound (g : UniformTest (symbols q.e) Top.form K M H)
    (hk : b.On (fun x => state q x ∈ K)) (a : Bounds b q cut ν δ c L)
    (ht : t ∈ Icc b.start b.stop) (N : ℕ) (A S : ℝ)
    {p : ℝ} (hp : -(9:ℝ)/10 ≤ p) :
    μ b q t ^ p * valueBudget b q N A S t ≤
      (Products.cost N A S)^2 * constant M H *
        μ b q t ^ (-(9:ℝ)/10) * augmented b q cut ν N t := by
  have hu := (compare h a g hk N ht).reverse
  have hv := vol_pos b ht
  have h₁ : vol b t + direct b q N t ≤ constant M H * augmented b q cut ν N t := by
    rw [augmented,mul_add]
    exact add_le_add (le_mul_of_one_le_left hv (constant_one g)) hu
  have he : 0 ≤ augmented b q cut ν N t := add_nonneg hv (nonneg h a N ht).1
  have hm := h.clock.pos t ht
  have h₂ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg (Real.rpow_pos_of_pos hm p).le
    (sq_nonneg (Products.cost N A S)))
  have h₃ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hm
    (h.mu_le_one ht) hp) (mul_nonneg (sq_nonneg (Products.cost N A S))
      (mul_nonneg (zero_le_one.trans (constant_one g)) he))
  unfold valueBudget
  linarith only [h₂,h₃]

theorem base_paid (g : UniformTest (symbols q.e) Top.form K M H)
    (v : StripNorm.GeoRange (symbols q.e) K D P)
    (s : StripNorm.GeoFormCost (symbols q.e) Top.form K D P F)
    (hF : 0 ≤ F) (z : Top.Range q.e K D P₁ C₁)
    (hk : b.On (fun x => state q x ∈ K)) (e : EndSigns b q B)
    (a : Bounds b q cut ν δ c L) (ht : t ∈ Icc b.start b.stop) (hn : 0 < N)
    (ha : sliceSup b q N S t) (hv : valueCost q K N A) :
    weighted b q (positive N) (valueLeft b q) t +
      weighted b q (lower N) (remaining b q cut ν) t ≤
      basePrice N A S M H P F B P₁ * μ b q t ^ (-(9:ℝ)/10) *
        augmented b q cut ν N t + baseRest b q cut ν M H N t := by
  have hm := h.clock.pos t ht
  have h₁ := mul_le_mul_of_nonneg_left (value_sum h ht hn ha hv hk)
    (mul_nonneg (Real.rpow_pos_of_pos hm (-(1:ℝ)/2)).le zero_le_two)
  have h₂ := mul_le_mul_of_nonneg_left
    (budget_bound h g hk a ht N A S (show -(9:ℝ)/10 ≤ -1/2 by norm_num))
    (mul_nonneg zero_le_two (Nat.cast_nonneg (α := ℝ) (positive N).card))
  have h₃ := geo_sum h g v s hF hk e a ht N
  have h₄ := lower_paid h g z hk a N ht
  have h₅ := compare_cost hm (h.mu_le_one ht) (show -(9:ℝ)/10 ≤ 9/10 by norm_num)
    (nonneg h a N ht).1 (mul_nonneg (mul_nonneg zero_le_two (coefficientCost_nonneg g.metric P₁))
      (zero_le_one.trans (constant_one g))) (vol_pos b ht) le_rfl
  rw [split_left]
  unfold basePrice familyValue baseRest geoRest
  change _ ≤ _ * _ * (vol b t + energy b q cut ν N t) + _
  unfold augmented at h₂ h₃
  linarith only [h₁,h₂,h₃,h₄,h₅]

end MHDFourCusp.MHD.PressureWord.Hierarchy
end
