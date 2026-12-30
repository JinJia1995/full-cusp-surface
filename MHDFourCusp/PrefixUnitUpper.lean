import MHDFourCusp.PressureUnitUpper
import MHDFourCusp.PrefixRecoveryGeometryUnits
import MHDFourCusp.PressureValueTwoPoint
import MHDFourCusp.PrefixShiftFromLow
import MHDFourCusp.SmallMassCell
import MHDFourCusp.SmallOrders

/-! Select the constants on the fixed compact set, then apply the
separated upper estimate to the single actual Ready chart. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set MHD MHD.PressureWord ClockVariation
open PressureRows (Chart)
open PressureEnergy (Box)
open Hierarchy (sliceSup augmented direct energy damping EndSigns)

structure UnitUpperCosts (i : Family) (κ R D : ℝ) (N : ℕ) (S G L : ℝ) where
  B : ℝ
  P : ℝ
  F : ℝ
  A : ℝ
  T : ℝ
  X : ℝ
  hp : 0 ≤ P
  hf : 0 ≤ F
  ha : 0 ≤ A
  ht : 0 ≤ T
  select : StripNorm.GeoRange (symbols (fixedSelection i).e) (rangeSet κ (R+1)) D P
  forms : StripNorm.GeoFormCost (symbols (fixedSelection i).e) Top.form
    (rangeSet κ (R+1)) D P F
  value : ∀ ε, 0 < ε → ε ≤ 1 →
    Products.Derivatives (rangeSet κ (R+1)) N (A/ε) (Hierarchy.valueRhs (branch i ε))
  product : ∀ ε, 0 < ε → ε ≤ 1 →
    Recovery.Product.Uniform (branch i ε) (rangeSet κ (R+1)) N (Hierarchy.bigBound S R G L) (T/ε)
  shift : Products.Derivatives (rangeSet κ (R+1)) 0 X (CoreProjection.speedByResidual (fixedSelection i).e)

namespace UnitUpperCosts
variable {i : Family} {κ R D S G L : ℝ} {N : ℕ}
variable (a : UnitUpperCosts i κ R D N S G L)

def price₄ (M H H₀ c₀ ε Q₀ : ℝ) :=
  1 + Recovery.surcharge N a.B M H (a.T/ε) 1 +
    Hierarchy.exchangePriceAt N c₀ H₀ R (a.A/ε) S Q₀ +
      Hierarchy.volumePrice_units N (Hierarchy.bigBound S R G L) (a.T/ε) a.B M H (M/ε^2) Q₀
def price₁ (H ε Q₀ : ℝ) :=
  Hierarchy.familyValue N (a.A/ε) S * (1+Q₀) +
    Hierarchy.geoCost (a.P/ε) (a.F/ε^4) G * Q₀ +
    2 * Hierarchy.coefficientCost H (a.P/ε) * Q₀
end UnitUpperCosts

theorem choose_unit_upper {i : Family} {κ H R D D₂ A Λ S G : ℝ} {N : ℕ}
    (hr : LowRadius i κ H) (k : PrefixCosts i κ R D D₂ A Λ) (hD : 0 ≤ D) (hS : 1 ≤ S) :
    ∃ w : UnitUpperCosts i κ R D N S G k.S, 0 < w.B ∧
      ∀ {ψ : ℝ → ℝ} {b : Box} {f : PressureRows.Chart} {ε c J : ℝ},
        (he : 0 < ε) → (hu : ε ≤ 1) → f.e = branch i ε → k.Ready ψ b f ε c →
        b.On (fun x => SmallCoefficient.Low f x ε J) → w.X*J*ε ≤ allowance i →
        Recovery.UnitDensity b f w.B k.M k.H := by
  obtain ⟨B,hB,hinv⟩ := prefix_recovery_geometry_units (R := R) hr
  obtain ⟨region,dom,_⟩ := hr.toRadius.region (zero_lt_one : 0 < (1:ℝ)) (R+1)
  have heq : branch i 1 = (fixedSelection i).e := by simp [branch,PressureRows.Eigen.scaled]
  rw [heq] at region
  have hK := region.compact
  have hreg := k.constants.test.regular
  have hs (z) (hz : z ∈ rangeSet κ (R+1)) := Top.form_smooth (dom z hz)
  obtain ⟨P,hP,rg⟩ := StripNorm.geoRange_exists hK hreg D
  obtain ⟨F,hF,fg⟩ := StripNorm.geoFormCost_exists hK hreg hs D P hP
  obtain ⟨A',hA',av⟩ := Hierarchy.valueRhs_cost_scaled (N := N) hK hreg
  obtain ⟨T,hT,p⟩ := Recovery.Product.uniform_scaled_full N hK
    (hS.trans (le_max_left _ _)) hreg
  obtain ⟨X,hX⟩ := CoreProjection.speedByResidual_finite_cost (N := 0) hK hreg
  refine ⟨⟨B,P,F,A',T,X,hP,hF,hA',hT,rg,fg,av,p,hX⟩,hB,?_⟩
  intro ψ b f ε c J he hu eq ready low small
  exact hinv he eq ready (prefix_shift_from_low ready eq he (fun t ht z hz => (low t ht z hz).residual) hX small)

theorem unit_upper_ready {i : Family} {κ R D D₂ A Λ S G C : ℝ} {N : ℕ}
    {k : PrefixCosts i κ R D D₂ A Λ}
    (w : UnitUpperCosts i κ R D N S G k.S) (mc : MassControl i κ (R+1) C)
    {ψ : ℝ → ℝ} {b : Box} {f : PressureRows.Chart} {ε H₀ Z c t : ℝ}
    (ready : k.Ready ψ b f ε c) (he : 0 < ε) (hu : ε ≤ 1) (hD : 0 ≤ D)
    (eq : f.e = branch i ε)
    (unit : Recovery.UnitDensity b f w.B k.M k.H)
    (control : Top.ControlledOn b f Z) (hZ : 0 ≤ Z)
    (env : Top.Envelope f.e rest κ H₀) (hH : 0 < H₀) (hN : Top.Large N Z (c*ε))
    (hn : 2 ≤ N) (hA : 2 ≤ 9/10 * (N:ℝ) - 6/5 * Weights.s₀ 3)
    (signs : EndSigns b f G)
    (sup : ∀ t ∈ Icc b.start b.stop, sliceSup b f N S t)
    (ht : t ∈ Ico b.start b.stop) :
    ∃ d, HasDerivWithinAt (Hierarchy.energy b f ψ (k.ν₀/ε) N) d (Ici t) t ∧
      d + damping b f ψ (k.ν₀/ε) (fraction i*ε) (c*ε) N t ≤
        Hierarchy.rate N (c*ε) k.S * Top.μ b f t ^ (-(9:ℝ)/10) * augmented b f ψ (k.ν₀/ε) N t +
        w.price₄ k.M k.H H₀ (c*ε) ε (C/ε^2) *
          Top.μ b f t ^ (-(4:ℝ)/5) * augmented b f ψ (k.ν₀/ε) N t +
        w.price₁ k.H ε (C/ε^2) *
          Top.μ b f t ^ (-(1:ℝ)/2) * augmented b f ψ (k.ν₀/ε) N t +
        Hierarchy.unpaid b f ψ (k.ν₀/ε) N t := by
  have hk : b.On (fun x => state f x ∈ rangeSet κ (R+1)) :=
    fun t ht z hz => (ready.normalized t ht z hz).1
  have hkn : b.On (fun x => LowerMatrix.normalized ε (state f x) ∈ rangeSet κ (R+1)) :=
    fun t ht z hz => (ready.normalized t ht z hz).2.1
  have src := Recovery.source_bounds_units k.constants.test eq he hu hkn
    (fun t ht z hz => ⟨(ready.tube.smooth t ht z hz).valid.positive.le,ready.tube.upper t ht z hz⟩)
  have test := Hierarchy.column_test_scaled k.constants.test he hu
  have rg := geo_range_scaled w.select hD he hu
  have fg := geo_form_cost_scaled w.forms hD he hu
  have heq : f.e = (fixedSelection i).e.scaled ε := eq
  rw [← heq] at test rg fg
  have hv : Hierarchy.valueCost f (rangeSet κ (R+1)) N (w.A/ε) := by
    rw [Hierarchy.valueCost, eq]
    exact w.value ε he hu
  have p : Recovery.Product.Uniform f.e (rangeSet κ (R+1)) N
      (Hierarchy.bigBound S R G k.S) (w.T/ε) := by rw [eq]; exact w.product ε he hu
  have hit := p.hit_on hk ready.tube (by omega : 1 ≤ N) sup
    (fun t ht => Hierarchy.full_slope ready.tube ready.bounds signs ht)
  have hM := k.constants.test.major
  have hH' := k.constants.test.metric
  have hstate : 0 ≤ Recovery.stateCost k.M k.H := mul_nonneg
    (zero_le_one.trans hH') (zero_le_one.trans (StripNorm.columnCost_one hM))
  have hgeo : 0 ≤ Recovery.geoCost k.M k.H := mul_nonneg
    (zero_le_one.trans (StripNorm.geoCost_one hM)) (zero_le_one.trans hH')
  have hi := Ico_subset_Icc_self ht
  have hQ : 0 ≤ C/ε^2 := div_nonneg (zero_le_one.trans mc.one) (sq_nonneg _)
  have rec := mc.recovery he hu eq ready.tube ready.bounds hkn N hi
  have hmass : direct b f N t ≤ (C/ε^2) * augmented b f ψ (k.ν₀/ε) N t := by
    calc
      _ ≤ (C * Hierarchy.energy b f ψ (k.ν₀/ε) N t)/ε^2 :=
        (le_div_iff₀ (pow_pos he 2)).mpr (by simpa only [mul_comm] using rec)
      _ = (C/ε^2) * Hierarchy.energy b f ψ (k.ν₀/ε) N t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Hierarchy.vol_pos b hi)) hQ
  exact Hierarchy.accounted_local_units ready.tube ready.bounds test hk unit src hit hstate hgeo hQ
    control hZ env hH hN hA hn rg fg (div_nonneg w.hf (pow_nonneg he.le 4)) rg.first signs hv p ht
    (sup t hi) hmass

/-- The only small highest-order coefficient is on the actual chart. The
`HighCell.near_low` theorem supplies this low bound, so the same fixed
order works as ε tends to zero. No global `Top.Controlled` is used. -/
theorem unit_upper_ready_fixed {i : Family} {κ R D D₂ A Λ S G C J O : ℝ} {N n₀ : ℕ}
    {k : PrefixCosts i κ R D D₂ A Λ}
    (w : UnitUpperCosts i κ R D N S G k.S) (mc : MassControl i κ (R+1) C)
    (o : FixedOrder i κ R J O n₀)
    {ψ : ℝ → ℝ} {b : Box} {f : PressureRows.Chart} {ε H₀ t : ℝ}
    (ready : k.Ready ψ b f ε (fraction i)) (he : 0 < ε) (hu : ε ≤ 1) (hD : 0 ≤ D)
    (eq : f.e = branch i ε) (hn : n₀ ≤ N)
    (unit : Recovery.UnitDensity b f w.B k.M k.H)
    (low : b.On (fun x => SmallCoefficient.Low f x ε (J+1)))
    (env : Top.Envelope f.e rest κ H₀) (hH : 0 < H₀)
    (signs : EndSigns b f G)
    (sup : ∀ t ∈ Icc b.start b.stop, sliceSup b f N S t)
    (ht : t ∈ Ico b.start b.stop) :
    ∃ d, HasDerivWithinAt (Hierarchy.energy b f ψ (k.ν₀/ε) N) d (Ici t) t ∧
      d + damping b f ψ (k.ν₀/ε) (fraction i*ε) (fraction i*ε) N t ≤
        Hierarchy.rate N (fraction i*ε) k.S * Top.μ b f t ^ (-(9:ℝ)/10) * augmented b f ψ (k.ν₀/ε) N t +
        w.price₄ k.M k.H H₀ (fraction i*ε) ε (C/ε^2) *
          Top.μ b f t ^ (-(4:ℝ)/5) * augmented b f ψ (k.ν₀/ε) N t +
        w.price₁ k.H ε (C/ε^2) *
          Top.μ b f t ^ (-(1:ℝ)/2) * augmented b f ψ (k.ν₀/ε) N t +
        Hierarchy.unpaid b f ψ (k.ν₀/ε) N t := by
  have hN : 2 ≤ N := by have hs := o.size; omega
  exact unit_upper_ready w mc ready he hu hD eq unit
    (o.coefficient he hu eq ready.tube low) (mul_nonneg o.pos.le he.le)
    env hH (o.scaled he hn) hN (o.low N hn) signs sup ht

end MHDFourCusp.Terminal.EntranceCell
end

#print axioms MHDFourCusp.Terminal.EntranceCell.choose_unit_upper
#print axioms MHDFourCusp.Terminal.EntranceCell.unit_upper_ready

#print axioms MHDFourCusp.Terminal.EntranceCell.unit_upper_ready_fixed
