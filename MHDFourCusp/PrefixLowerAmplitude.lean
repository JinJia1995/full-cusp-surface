import MHDFourCusp.ProjectedLowerVolumeOnReady
import MHDFourCusp.FullCoefficientsTame
import MHDFourCusp.PressureEmbeddingWeight

/-! Keep the two powers of the clock separate when specializing the
checked real-prefix lower-volume estimate to amplitude ε. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.LowerTest
open Cusp Hierarchy

theorem regular_fee_scaled (N : ℕ) {U P L₂ c₀ ε : ℝ}
    (he : 0 < ε) (hu : ε ≤ 1) (hL : 1 ≤ L₂) (hc : 0 ≤ c₀) :
    sourceFee N U (P/ε) L₂ (c₀*ε) ≤ sourceFee N U P L₂ c₀ / ε := by
  have hw : 0 ≤ LowerRows.price L₂ := LowerRows.price_nonneg hL
  have hc' : 0 ≤ share N c₀ := div_nonneg hc (by unfold divisor; positivity)
  have e2 : ε^2 ≤ 1 := by nlinarith [mul_nonneg he.le (sub_nonneg.mpr hu)]
  have h (a : ℝ) :
      ε * (3 + Recovery.Product.rowCost N U (a/ε)) ≤
        3 + Recovery.Product.rowCost N U a := by
    unfold Recovery.Product.rowCost Recovery.Product.nonlinearCost
    field_simp [he.ne']
    nlinarith [mul_nonneg he.le (sub_nonneg.mpr hu)]
  have hsh : ε * share N (c₀*ε) ≤ share N c₀ := by
    have hh : ε * share N (c₀*ε) = ε^2 * share N c₀ := by unfold share; ring
    rw [hh]
    exact mul_le_of_le_one_left hc' e2
  apply (le_div_iff₀ he).mpr
  unfold sourceFee regularPrice
  rw [mul_comm _ ε, mul_left_comm ε, mul_add, ← mul_assoc ε,
    mul_comm ε (LowerRows.price L₂), mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (h P) hw) hsh) (Nat.cast_nonneg _)

theorem exterior_fee_scaled (N : ℕ) {U P L₂ J₀ F ε : ℝ}
    (he : 0 < ε) (hu : ε ≤ 1) (hL : 1 ≤ L₂) (hj : 0 < J₀) (hF : 0 ≤ F) :
    slowFee N U (P/ε) L₂ (J₀*ε^4) (F/ε^4) ≤
      slowFee N U P L₂ J₀ F / ε^5 := by
  have hthird (a : ℝ) :
      ε * (3 + Recovery.Product.rowCost N U (a/ε)) ≤
        3 + Recovery.Product.rowCost N U a := by
    unfold Recovery.Product.rowCost Recovery.Product.nonlinearCost
    field_simp [he.ne']
    nlinarith [mul_nonneg he.le (sub_nonneg.mpr hu)]
  have cost : 0 ≤ LowerRows.price L₂ * gapCost L₂ / J₀ :=
    div_nonneg (mul_nonneg (LowerRows.price_nonneg hL) (gap_nonneg hL)) hj.le
  have A : ε^5 * exteriorPrice N U (P/ε) L₂ (J₀*ε^4) =
      (LowerRows.price L₂ * gapCost L₂ / J₀) *
        (ε * (3 + Recovery.Product.rowCost N U (P/ε))) := by
    unfold exteriorPrice
    field_simp [he.ne',hj.ne'] <;> ring
  have B : ε^5 * (F/ε^4) = ε*F := by field_simp [he.ne'] <;> ring
  have C : ε*F ≤ F := mul_le_of_le_one_left hF hu
  apply (le_div_iff₀ (pow_pos he 5)).mpr
  unfold slowFee
  rw [mul_comm _ (ε^5), mul_left_comm (ε^5), mul_add, A, B]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (hthird P) cost) C) (Nat.cast_nonneg _)

end MHDFourCusp.MHD.PressureWord.LowerTest

#print axioms MHDFourCusp.MHD.PressureWord.LowerTest.regular_fee_scaled
#print axioms MHDFourCusp.MHD.PressureWord.LowerTest.exterior_fee_scaled

namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set MHD MHD.PressureWord ClockVariation
open PressureEnergy (Box)
open Hierarchy (bigBound sliceSup EndSigns weighted waveDamping direct)
open LowerTest (volume sourceFee slowFee projectedLevel ρ)
open Recovery.Product (Uniform)

/-- A fixed physical compact and a fixed coefficient price numerator,
both chosen before the amplitude, the prefix and the cutoff. -/
theorem prefix_recovery_cost {i : Family} {κ H R U : ℝ}
    (hr : LowRadius i κ H) (hU : 1 ≤ U) (N : ℕ) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      Recovery.Product.Uniform ((fixedSelection i).e.scaled ε) (rangeSet κ R) N U (P/ε) := by
  obtain ⟨s,_,_⟩ := hr.toRadius.region (zero_lt_one : 0 < (1:ℝ)) R
  have he : branch i 1 = (fixedSelection i).e := by simp [branch,PressureRows.Eigen.scaled]
  rw [he] at s
  exact Recovery.Product.uniform_scaled_full N s.compact hU
    (fun z hz => s.smooth z (s.inside hz))

theorem projected_lower_volume_scaled_on_ready {i : Family}
    {κ R D D₂ A Λ : ℝ} {N : ℕ} {k : PrefixCosts i κ R D D₂ A Λ}
    {ψ : ℝ → ℝ} {b : Box} {f : PressureRows.Chart} {ε c t B G C₀ V : ℝ}
    {δ₁ B₁ M₁ H₁ Cᵣ P : ℝ} {K₁ : Set Q}
    (rows : PrefixRowCost i κ R D A)
    (p : PrefixProjectedCosts i κ R (bigBound B R V k.S) N)
    (ready : k.Ready ψ b f ε c)
    (he : 0 < ε) (hε : ε ≤ 1) (heq : f.e = (fixedSelection i).e.scaled ε)
    (hG : 1 ≤ G) (hB : C₀+3 ≤ B) (hB₀ : 0 ≤ B)
    (hg : Recovery.Bounds f.e rest κ R δ₁ B₁ M₁ H₁ Cᵣ K₁)
    (hu : Recovery.Product.Uniform f.e K₁ N (bigBound B R V k.S) (P/ε))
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
  obtain ⟨hp,hv⟩ := projected_lower_volume_on_ready rows p ready he hε heq
    hG hB hB₀ hg hu hend ht hres hscale hS hΛ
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

#print axioms MHDFourCusp.Terminal.EntranceCell.prefix_recovery_cost
#print axioms MHDFourCusp.Terminal.EntranceCell.projected_lower_volume_scaled_on_ready
