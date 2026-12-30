import MHDFourCusp.PrefixProjectedCosts
import MHDFourCusp.PrefixThresholdForLowerRows
import MHDFourCusp.LowerPairProjectedSplitSlice

/-! Use one physical prefix and one multiplier for both lower terms.
This is the conditional lower-volume estimate, not Increase. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set MHD MHD.PressureWord ClockVariation
open PressureRows (Chart)
open PressureEnergy (Box event)
open Hierarchy (bigBound sliceSup EndSigns weighted waveDamping direct)
open LowerTest (volume sourceFee slowFee projectedLevel ρ)

theorem projected_lower_volume_on_ready {i : Family}
    {κ R D D₂ A Λ : ℝ} {N : ℕ} {k : PrefixCosts i κ R D D₂ A Λ}
    {ψ : ℝ → ℝ} {b : Box} {f : PressureRows.Chart} {ε c t B G C₀ V : ℝ}
    {δ₁ B₁ M₁ H₁ Cᵣ P : ℝ} {K₁ : Set Q}
    (rows : PrefixRowCost i κ R D A)
    (p : PrefixProjectedCosts i κ R (bigBound B R V k.S) N)
    (ready : k.Ready ψ b f ε c)
    (he : 0 < ε) (hε : ε ≤ 1) (heq : f.e = (fixedSelection i).e.scaled ε)
    (hG : 1 ≤ G) (hB : C₀+3 ≤ B) (hB₀ : 0 ≤ B)
    (hg : Recovery.Bounds f.e rest κ R δ₁ B₁ M₁ H₁ Cᵣ K₁)
    (hu : Recovery.Product.Uniform f.e K₁ N (bigBound B R V k.S) P)
    (hend : EndSigns b f V) (ht : t ∈ Icc b.start b.stop)
    (hres : b.On (fun x => ∀ α : Word, α.length ≤ 13 →
      ‖(jet α (state f) x).2.2‖ ≤ (C₀+3)*ε^2))
    (hscale : MHD.PressureWord.Top.μ b f t ^ (1/10 : ℝ) ≤ G*ε) (hS : sliceSup b f N B t)
    (hΛ : projectedLevel N (p.cost G B) rows.L₂ k.M k.H ≤ Λ) :
    0 ≤ weighted b f (Hierarchy.lower N) (waveDamping b f ψ (k.ν₀/ε) (fraction i*ε)) t ∧
    volume b f ψ (k.ν₀/ε) N t ≤
      1/2 * weighted b f (Hierarchy.lower N) (waveDamping b f ψ (k.ν₀/ε) (fraction i*ε)) t +
      (sourceFee N (bigBound B R V k.S) P rows.L₂ (fraction i*ε) * ρ (MHD.PressureWord.Top.μ b f t) +
        slowFee N (bigBound B R V k.S) P rows.L₂ (k.η*ε^4) (k.price/ε^4) *
          MHD.PressureWord.Top.μ b f t ^ (-(1:ℝ)/2)) * direct b f N t := by
  have hnorm : b.On (fun x => LowerMatrix.normalized ε (state f x) ∈ rangeSet κ (R+1)) :=
    fun s hs z hz => (ready.normalized s hs z hz).2.1
  have hJ := mul_pos k.positive (pow_pos he 4)
  have hprice : 0 ≤ k.price := LowerMatrix.cost_nonneg k.constants.test.major
    k.constants.coeff.large k.positive k.constants.plan.strength.le
  have hC : 0 ≤ p.cost G B := by
    have hU : 0 ≤ bigBound B R V k.S := hB₀.trans (le_max_left _ _)
    have hP := p.p_nonneg
    have hD := p.derivatives.pos
    unfold PrefixProjectedCosts.cost Recovery.Product.lowerCost
      Recovery.Product.pairCost CoreProjection.twoPointBadCost
    positivity
  have hF := div_nonneg hprice (pow_nonneg he.le 4)
  have hrow := rows.on_ready ready he hε heq
  have hsplit := LowerTest.projected_threshold_of_prepared ready.prepared hΛ
  have hcore := p.at_actual_slice ready he hε heq hG hB hB₀ ht hend hres hscale hS
  refine ⟨Hierarchy.positive_sum ready.tube ht
    (fun α => ((ready.tube.column α).nonneg ready.bounds ht).2), ?_⟩
  exact LowerTest.mass_projected_split_slice ready.tube hg ready.bounds
    (mul_pos (fraction_pos i) he) hend hu he hε heq k.constants.test hnorm
    hrow hJ hF hC (fun β => ready.estimate N β) hsplit ht hS (fun z hz α hα _ => hcore z hz α hα)

end MHDFourCusp.Terminal.EntranceCell

#print axioms MHDFourCusp.Terminal.EntranceCell.projected_lower_volume_on_ready
