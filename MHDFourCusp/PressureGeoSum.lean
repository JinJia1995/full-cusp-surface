import MHDFourCusp.PressureValueIntegral
import MHDFourCusp.PressureCorrection

/-!
# Sum of the value and geometry equations

The cut-off derivative on the collar has no sign. Keep its actual
integral apart from the volume estimate. The positive factor μ^(4/5)
multiplying the squares of the source terms will be needed later.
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

variable {P F B A S : ℝ}

def geoCollar (b : Box) (q : Chart) (N : ℕ) :=
  weighted b q (positive N) (fun α => b.collar (Geometry.current q α))

def geoRest (b : Box) (q : Chart) (N : ℕ) (M H t : ℝ) :=
  sourceFactor M H (μ b q t) * errorSum b q N t + geoCollar b q N t

def familyValue (N : ℕ) (A S : ℝ) :=
  (2 * ((positive N).card : ℝ)) * (Products.cost N A S)^2

def augmented (b : Box) (q : Chart) (cut : ℝ → ℝ) (ν : ℝ) (N : ℕ) (t : ℝ) :=
  vol b t + energy b q cut ν N t

theorem vol_pos (b : Box) (ht : t ∈ Icc b.start b.stop) : 0 ≤ vol b t :=
  Box.mass_nonneg (fun _ _ _ _ => zero_le_one) ht

theorem compare_cost {e v f m p C : ℝ}
    (hm : 0 < m) (hu : m ≤ 1) (hp : -(9:ℝ)/10 ≤ p)
    (hf : 0 ≤ f) (hc : 0 ≤ C) (hv : 0 ≤ v) (he : f ≤ e) :
    C * m ^ p * f ≤ C * m ^ (-(9:ℝ)/10) * (v + e) :=
  mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hm hu hp) hc)
    (he.trans (le_add_of_nonneg_left hv)) hf (mul_nonneg hc (Real.rpow_pos_of_pos hm _).le)

variable (h : Tube b q cut u r R D c₀)
include h

theorem geo_sum (g : UniformTest (symbols q.e) Top.form K M H)
    (v : StripNorm.GeoRange (symbols q.e) K D P)
    (s : StripNorm.GeoFormCost (symbols q.e) Top.form K D P F)
    (hF : 0 ≤ F) (hk : b.On (fun x => state q x ∈ K)) (e : EndSigns b q B)
    (a : Bounds b q cut ν δ c L) (ht : t ∈ Icc b.start b.stop) (N : ℕ) :
    geoSum b q N t ≤ (1 + geoCost P F B * constant M H) *
      μ b q t ^ (-(9:ℝ)/10) * augmented b q cut ν N t +
        sourceFactor M H (μ b q t) * errorSum b q N t := by
  have hm := h.clock.pos t ht
  have ho := h.mu_le_one ht
  have hg : 0 ≤ geoCost P F B :=
    GeometryCost.multiplier_nonneg _ s.nonneg hF (Real.sqrt_nonneg _)
  have hh : geoSum b q N t ≤
      μ b q t ^ (-(4:ℝ)/5) * weighted b q (positive N) (first b q) t +
      sourceFactor M H (μ b q t) * errorSum b q N t +
      geoCost P F B * μ b q t ^ (-(1:ℝ)/2) * direct b q N t := by
    unfold geoSum errorSum direct weighted
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun β _ => ?_
    refine (mul_le_mul_of_nonneg_left (geo_mass h g v s hF hk e ht N β)
      (Real.rpow_pos_of_pos hm _).le).trans_eq ?_
    ring
  have hf : weighted b q (positive N) (first b q) t ≤ energy b q cut ν N t :=
    (le_add_of_nonneg_right (positive_sum h ht
      (fun β => ((h.column β).nonneg a ht).1))).trans (le_add_of_nonneg_right (h.total_nonneg ht N))
  have h₁ := compare_cost hm ho (show -(9:ℝ)/10 ≤ -4/5 by norm_num)
    (positive_sum h ht (first_nonneg h ht)) zero_le_one (vol_pos b ht) hf
  have h₂ := mul_le_mul_of_nonneg_left (compare_cost hm ho
    (show -(9:ℝ)/10 ≤ -1/2 by norm_num) (nonneg h a N ht).1
      (zero_le_one.trans (constant_one g)) (vol_pos b ht) le_rfl) hg
  have h₃ := mul_le_mul_of_nonneg_left (compare h a g hk N ht).reverse
    (mul_nonneg hg (Real.rpow_pos_of_pos hm (-(1:ℝ)/2)).le)
  unfold augmented
  linarith only [h₁,h₂,h₃,hh]

end MHDFourCusp.MHD.PressureWord.Hierarchy
end
