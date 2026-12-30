import MHDFourCusp.GeneralParityExchange
import MHDFourCusp.GeneralParityPair

/-!
# Uniform separation of branch speeds on the actual first slice
-/
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.EqualRates
open Cusp Set Filter Topology
open FullBoundary (Development)
open FullAtlas (event)
open FullCover (Angles)
open Divergence (Point)
open Parity (Partner Paired)
open Comparison (CompleteSlice RoofResult)
open MHDFourCusp.Cauchy (SurfaceData Height)
variable {b : ↥fields} {g : Cauchy.Datum} {d : PlaneBounds} {τ a x : Family → ℝ}
    {ε ρ l t : ℝ} {G H₀ : ℝ → ℝ} {U : PlaneRays.Profile} {T Y : SurfaceData}
    {u : Development (Cauchy.problem (Metric.ball (background b) ρ) g)}
    {R : Height} {A : Set Point} {i j : Family} {y : Angles}
open scoped ContDiff

def threshold (d : PlaneBounds) : ℝ := min 1 (d.s / (8 * (2*d.C+3)))

theorem threshold_pos (d : PlaneBounds) : 0 < threshold d := by
  have hs := d.positive.2.1
  have hp := d.positive.2.2.2.2.2.2
  unfold threshold
  positivity

theorem first_large (he : ε ∈ Ioo 0 (threshold d))
    (plane : PlaneResult b (pulse even b) ε ρ d (prediction even b) τ a x l G H₀ U)
    (ht : l - ε^50/2 ≤ t) : 2*(2*d.C+3)*ε < 3/4*t := by
  obtain ⟨i,eq⟩ := plane.envelope.minimum.2
  have late : d.s < l := by
    rw [eq]
    exact (plane.actual.face i).late.trans_lt (plane.actual.face i).interval.1
  have hp := d.positive.2.2.2.2.2.2
  obtain ⟨one,small⟩ := lt_min_iff.mp he.2
  have h := (lt_div_iff₀ (by positivity : 0 < 8 * (2*d.C+3))).mp small
  have power : ε^50 ≤ ε := by
    simpa using pow_le_pow_of_le_one he.1.le one.le (show 1 ≤ 50 by decide)
  linarith only [h,he.1,ht,late,power,mul_pos hp he.1]

theorem location (roof : RoofResult u b ε ρ d (prediction even b) τ x T Y R)
    (eq : t = T i y) :
    |Y i y - (c b i*t+i.sign*offset)| ≤ (2*d.C+3)*ε := by
  have h := ((roof.expansion i).1 y 0 (by decide)).2
  rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at h
  rw [eq, ← show (prediction even b i).ξ = i.sign * offset from (leading even b i).2]
  exact h

theorem identify (roof : RoofResult u b ε ρ d (prediction even b) τ x T Y R)
    (ht : 0 < t) (large : 2*(2*d.C+3)*ε < 3/4*t)
    (eq : t = T i y) (matchPoint : Partner T Y t i y j) : j = exchange i := by
  obtain ⟨_,sign,time,pos⟩ := matchPoint
  have e₁ := location roof eq
  have e₂ := location roof time
  rw [sign,pos] at e₂
  by_contra h
  have gap : 3/4 < |c b j-c b (exchange i)| := characteristic_gap h (background_mem b.property)
  rw [exchange_c] at gap
  have limit : 3/4*t < |(c b j- -c b i)*t| := by
    rw [abs_mul,abs_of_pos ht]
    exact mul_lt_mul_of_pos_right gap ht
  rcases lt_abs.mp limit with lt|lt <;>
    linarith only [large,(abs_le.mp e₁).1,(abs_le.mp e₁).2,(abs_le.mp e₂).1,(abs_le.mp e₂).2,lt]

end MHDFourCusp.MHD.General.EqualRates
end
#print axioms MHDFourCusp.MHD.General.EqualRates.threshold_pos
#print axioms MHDFourCusp.MHD.General.EqualRates.first_large
#print axioms MHDFourCusp.MHD.General.EqualRates.location
#print axioms MHDFourCusp.MHD.General.EqualRates.identify
