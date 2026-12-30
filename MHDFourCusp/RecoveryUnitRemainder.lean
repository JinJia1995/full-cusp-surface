import MHDFourCusp.RecoveryUnitHit

/-! The native μ^{-4/5} clock of the recovered singleton is retained.
Only the unit-size recovery constants appear in the surcharge. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery
open Cusp Set
open PressureRows (Chart)
open PressureEnergy (Box)
open Top (Tube μ)
open Hierarchy (energy weighted)
open StripNorm (topWords mem_topWords)

variable {q : Chart} {b : Box} {cut : ℝ → ℝ} {u : State}
  {r R B M L D c₀ t P₀ : ℝ} {α : Word} {N : ℕ} {ν a c P : ℝ}
variable (h : Tube b q cut u r R D c₀)
include h

theorem data_bound_units (e : UnitDensity b q B M L)
    (hstate : 0 ≤ stateCost M L) (hgeo : 0 ≤ geoCost M L)
    (hop : HitOn b q P₀) (sources : SourceOn b q M L) (ht : t ∈ Icc b.start b.stop)
    (hN : 2 ≤ N) (hα : α.length = N) (H₀ : ℝ) :
    Top.dataCost b q N c₀ H₀ R α t ≤
      coefficient N B M L P₀ 1 * control b q N t + dataRest b q N B M L P₀ 1 c₀ H₀ R α t := by
  have hh := fine_weighted_units h e hstate hgeo hop sources ht hN hα
  unfold adjusted at hh
  unfold Top.dataCost Top.amount dataRest
  linarith only [hh]

theorem remainder_le_units (ha : PressureEnergy.Solution.Bounds b q cut ν a c P)
    (e : UnitDensity b q B M L)
    (hstate : 0 ≤ stateCost M L) (hgeo : 0 ≤ geoCost M L)
    (hop : HitOn b q P₀) (sources : SourceOn b q M L) (ht : t ∈ Icc b.start b.stop) (hN : 2 ≤ N) (H₀ : ℝ) :
    Hierarchy.remainder b q cut ν c₀ H₀ R N t ≤
      surcharge N B M L P₀ 1 * μ b q t ^ (-(4:ℝ)/5) * energy b q cut ν N t +
        residualCost b q cut ν B M L P₀ 1 c₀ H₀ R N t := by
  have hc := control_le h ha ht N
  have hsurcharge : 0 ≤ surcharge N B M L P₀ 1 := by
    unfold surcharge coefficient hitFactor cost
    have hf := fineFactor_nonneg M L
    positivity
  have hp := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hc (Real.rpow_pos_of_pos (h.clock.pos t ht) (-(4:ℝ)/5)).le)
    hsurcharge
  have hb := Finset.sum_le_sum (s := topWords Index N)
    fun α hα => data_bound_units h e hstate hgeo hop sources ht hN (mem_topWords.mp hα) H₀
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at hb
  have hf := mul_le_mul_of_nonneg_left hb
    (Real.rpow_pos_of_pos (h.clock.pos t ht) (-(4:ℝ)/5)).le
  unfold Hierarchy.remainder Top.forcingCost Top.squareCost residualCost
  unfold surcharge at hp ⊢
  linarith only [hp,hf]


end MHDFourCusp.MHD.PressureWord.Recovery
end

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.remainder_le_units
