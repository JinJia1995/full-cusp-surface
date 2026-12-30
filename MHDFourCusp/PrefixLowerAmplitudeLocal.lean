import MHDFourCusp.PrefixLowerAmplitude
import MHDFourCusp.ProjectedLowerVolumeOnReadyLocal
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set MHD MHD.PressureWord ClockVariation
open PressureEnergy (Box)
open Hierarchy (bigBound sliceSup EndSigns weighted waveDamping direct)
open LowerTest (volume sourceFee slowFee projectedLevel ρ)
open Recovery.Product (Uniform)

/-- A fixed physical compact and a fixed coefficient price numerator,
both chosen before the amplitude, the prefix and the cutoff. -/
theorem projected_lower_volume_scaled_on_ready_local {i : Family}
    {κ R D D₂ A Λ : ℝ} {N : ℕ} {k : PrefixCosts i κ R D D₂ A Λ}
    {ψ : ℝ → ℝ} {b : Box} {f : PressureRows.Chart} {ε c t B G C₀ V : ℝ}
    {P : ℝ}
    (rows : PrefixRowCost i κ R D A)
    (p : PrefixProjectedCosts i κ R (bigBound B R V k.S) N)
    (ready : k.Ready ψ b f ε c)
    (he : 0 < ε) (hε : ε ≤ 1) (heq : f.e = (fixedSelection i).e.scaled ε)
    (hG : 1 ≤ G) (hB : C₀+3 ≤ B) (hB₀ : 0 ≤ B)
    (hu : Recovery.Product.Uniform f.e (rangeSet κ (R+1)) N (bigBound B R V k.S) (P/ε))
    (hend : EndSigns b f V) (ht : t ∈ Icc b.start b.stop)
    (hres : b.On (fun x => ∀ α : Word, α.length ≤ 13 →
      ‖(jet α (state f) x).2.2‖ ≤ (C₀+3)*ε^2))
    (hscale : Top.μ b f t ^ (1/10 : ℝ) ≤ G*ε) (hS : sliceSup b f N B t)
    (hΛ : projectedLevel N (p.cost G B) rows.L₂ k.M k.H ≤ Λ) :
    0 ≤ weighted b f (Hierarchy.lower N) (waveDamping b f ψ (k.ν₀/ε) (fraction i*ε)) t ∧
    volume b f ψ (k.ν₀/ε) N t ≤
      1/2 * weighted b f (Hierarchy.lower N) (waveDamping b f ψ (k.ν₀/ε) (fraction i*ε)) t +
      ((sourceFee N (bigBound B R V k.S) P rows.L₂ (fraction i)/ε) * ρ (Top.μ b f t) +
        (slowFee N (bigBound B R V k.S) P rows.L₂ k.η k.price/ε^5) *
          Top.μ b f t ^ (-(1:ℝ)/2)) * direct b f N t := by
  obtain ⟨hp,hv⟩ := projected_lower_volume_on_ready_local rows p ready he hε heq
    hG hB hB₀ hu hend ht hres hscale hS hΛ
  have hprice : 0 ≤ k.price := LowerMatrix.cost_nonneg k.constants.test.major
    k.constants.coeff.large k.positive k.constants.plan.strength.le
  have hm := ready.tube.clock.pos t ht
  have ha := LowerTest.regular_fee_scaled N he hε rows.large (fraction_pos i).le
    (U := bigBound B R V k.S) (P := P)
  have hb := LowerTest.exterior_fee_scaled N he hε rows.large k.positive hprice
    (U := bigBound B R V k.S) (P := P)
  exact ⟨hp,hv.trans (add_le_add_left (mul_le_mul_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg hm.le _))
      (mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hm.le _)))
    (Sobolev.direct_nonneg ready.tube ht N)) _)⟩

end MHDFourCusp.Terminal.EntranceCell

#print axioms MHDFourCusp.Terminal.EntranceCell.projected_lower_volume_scaled_on_ready_local

end
