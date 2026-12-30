import MHDFourCusp.TiltedRowWork
import MHDFourCusp.TiltedRowRegular

/-!
# Native lower work with fixed controls

All constants in the two costs can be fixed before the physical
solution, its amplitude, the least spacing and the chosen multiplier.
The lower time matrix is controlled by the same plan as the other
sources. The compact normalized range may meet J = 0.
-/
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 150000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
open Cusp Filter Topology Set
open PressureRows (Axis Eigen D dy db clockChange)
open PressureEnergy (Fields)
open Divergence (dt)
open Recovery.Product
open scoped ContDiff

/-- Choose the four constants in the leading top coefficient
before the order and the low normalized derivative budget. The
higher clock estimates do not enter the bound for the lapse. -/
theorem row_constants_before_order {e : Eigen} {K W₀ : Set Q} {D₀ : ℝ}
    (t : Point →L[ℝ] ℝ) (ψ : Point → ℝ) {X : Set Point}
    (reg : NormalRows.Region (symbols e) K W₀) (hΩ : ∀ z ∈ K, z.1 ∈ Ω)
    (hD : 1 ≤ D₀) (hX : IsCompact X) (hψ : ContDiff ℝ ∞ ψ) :
    ∃ M L G₀ A₀ : ℝ, StripNorm.UniformTest (symbols e) Top.form K M L ∧
    ∀ (N : ℕ) (U : ℝ), 1 ≤ U →
      ∃ B₀ Γ P CF CO K₀ K₁ K₂ : ℝ,
        RowClockBounds t ψ X N G₀ B₀ Γ ∧
        RowCoefficients e K N D₀ U G₀ P A₀ CF CO K₀ K₁ K₂ := by
  obtain ⟨M,L,ht⟩ := StripNorm.uniform_test (S := Top.form) reg
    (fun z hz => ((metric_smooth (hΩ z hz)).comp z contDiffAt_fst).continuousAt.continuousWithinAt)
    (fun z hz => metric_pos (hΩ z hz)) (fun z _ => metric_comm z.1)
  obtain ⟨G₀,_,_,hg⟩ := row_clock_bounds t ψ 0 hX hψ
  obtain ⟨A₀,_,ha⟩ := compact_value (f := Top.form) reg.compact
    (fun z hz => (metric_smooth (hΩ z hz)).comp z contDiffAt_fst)
  refine ⟨M,L,G₀,A₀,ht,?_⟩
  intro N U hU
  obtain ⟨_,B₀,Γ,hc⟩ := row_clock_bounds t ψ N hX hψ
  obtain ⟨P,_,CF,CO,K₀,K₁,K₂,h⟩ := row_coefficients N G₀ reg hΩ hD hU
  exact ⟨B₀,Γ,P,CF,CO,K₀,K₁,K₂,⟨hg.lapse,hc.derivative,hc.branches⟩,
    ⟨h.physical,ha,h.composition,h.first⟩⟩

theorem fixed_row_constants {e : Eigen} {K W₀ : Set Q} {D₀ U : ℝ}
    (t : Point →L[ℝ] ℝ) (ψ : Point → ℝ) {X : Set Point} (N : ℕ)
    (reg : NormalRows.Region (symbols e) K W₀) (hΩ : ∀ z ∈ K, z.1 ∈ Ω)
    (hD : 1 ≤ D₀) (hU : 1 ≤ U) (hX : IsCompact X) (hψ : ContDiff ℝ ∞ ψ) :
    ∃ M L G₀ B₀ Γ P A₀ CF CO K₀ K₁ K₂ : ℝ,
      StripNorm.UniformTest (symbols e) Top.form K M L ∧
      RowClockBounds t ψ X N G₀ B₀ Γ ∧
      RowCoefficients e K N D₀ U G₀ P A₀ CF CO K₀ K₁ K₂ := by
  obtain ⟨M,L,G₀,A₀,ht,h⟩ := row_constants_before_order t ψ reg hΩ hD hX hψ
  obtain ⟨B₀,Γ,P,CF,CO,K₀,K₁,K₂,hg,hc⟩ := h N U hU
  exact ⟨M,L,G₀,B₀,Γ,P,A₀,CF,CO,K₀,K₁,K₂,ht,hg,hc⟩

theorem spacingSegment_time (t : Point →L[ℝ] ℝ) (x : Point) (i : Index)
    (J ρ s : ℝ) (hi : i ≠ none) (hb : t db = 0) (hy : ∀ j : Axis, t (dy j) = 0) :
    t (spacingSegment x i J ρ s) = t x := by
  have h : t (Cartesian.e i) = 0 := by
    cases i with
    | none => exact (hi rfl).elim
    | some j =>
      fin_cases j
      · exact hb
      · exact hy 0
      · exact hy 1
  rw [spacingSegment,map_add,map_smul,h,smul_zero,add_zero]

namespace NativeData
variable (d : NativeData)

theorem spatial_low_of_box {ρ : ℝ} (hρ : 0 ≤ ρ) (hJ : d.J ≤ 1)
    (h : ∀ i : Index, i ≠ none → ∀ s : ℝ, |s| ≤ ρ →
      let y := d.x + s • Cartesian.e i
      0 ≤ d.q.J (d.F y) ∧ ContDiffAt ℝ ∞ d.zN y ∧ ‖jet [i,i] d.zN y‖ ≤ d.U) :
    d.SpatialLow ρ := by
  intro i hi s hs
  have hj : Real.sqrt d.J ≤ 1 := (Real.sqrt_le_sqrt hJ).trans_eq Real.sqrt_one
  have hh : |ρ * Real.sqrt d.J * s| ≤ ρ := by
    rw [abs_mul,abs_of_nonneg (mul_nonneg hρ (Real.sqrt_nonneg _))]
    exact (mul_le_of_le_one_right (mul_nonneg hρ (Real.sqrt_nonneg _)) (abs_le.mpr hs)).trans
      (mul_le_of_le_one_right hρ hj)
  exact h i hi _ hh

theorem native_fixed_eighth
    {ψ : Point → ℝ} {X : Set Point} {W₀ : Set Q} {D₀ B₀ ρ : ℝ}
    (h : d.Fixed ψ X W₀ D₀ B₀ ρ)
    {G L H c Λ B C ν₀ Δ : ℝ}
    (hr : c * d.g d.x * d.ε ≤ d.r)
    (hν : d.ν = ν₀ / d.ε) (hcut : LowerMatrix.Profile d.cut (Δ*d.ε^2))
    (hx : |d.p (some 0)| ≤ Δ*d.ε^2) (hC : d.squaredCost ≤ C)
    (hplan : LowerMatrix.Plan G L H c
      (LowerMatrix.jointThreshold Λ d.A₀ B C d.R) ν₀ Δ)
    (haxis : ∀ j, PressureEnergy.axis (d.f.U d.p) j ≤ 2)
    (hk : ∀ i, |d.f.K d.p i| ≤ 1) (hker : ∃ v, v ≠ 0 ∧ d.f.M d.p v = 0) :
    d.total ≤ (1/8*d.g d.x*d.f.m' d.p)*d.Q₀ + (1/8*d.r)*d.V +
      (1/8*c*d.g d.x*d.ε)*d.S^2 + d.m ^ (-(4/5:ℝ))*d.errorCost*d.S^2 := by
  obtain ⟨v,hv,hMv⟩ := hker
  have hm : |d.f.m d.p| * PressureEnergy.bound (d.f.U d.p) (d.f.K d.p) (d.f.Λ d.p) ≤ 1/2 := by
    rw [Fields.m,show d.f.ν = ν₀ / d.ε from hν]
    exact PressureEnergy.small_cutoff h.smooth.valid.ambient haxis hk hv hMv
      (div_pos hplan.strength h.amp).le (hcut.bound _) (hplan.scale_small h.amp h.amp_le)
  exact d.native_eighth (d.regular_of_fixed h hm) hr hν hcut hx hC hplan

end NativeData
end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial

#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.row_constants_before_order
#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.fixed_row_constants
#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData.native_fixed_eighth
