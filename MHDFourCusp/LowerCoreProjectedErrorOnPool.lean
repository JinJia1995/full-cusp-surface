import MHDFourCusp.LowerBudgetFixed
import MHDFourCusp.PressureTwoPointWeightedCore

/-! Recover the actual LowerTest.major used in the central pairing. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.LowerTest
open Cusp
open PressureRows (Chart Eigen)
open StripNorm (UniformTest)
open Recovery.Product (Data Composition lowerCost)
open CoreProjection (SampleCosts speedByResidual source_two_point_paid twoPointBadCost)

theorem projected_bound_on_pool {q : Chart} {x : Point} {e : Eigen}
    {K Ω : Set Q} {cut : ℝ → ℝ} {N : ℕ}
    {m U P ε B G D M H ν : ℝ} (d : Data q N m U x)
    (test : UniformTest (symbols e) Top.form K M H)
    (hz : LowerMatrix.normalized ε (state q x) ∈ K)
    (he : 0 < ε) (hε : ε ≤ 1) (heq : q.e = e.scaled ε)
    (hr : (symbols e).RegularAt (state q x)) (hΩ : state q x ∈ Ω)
    (hd : Products.Derivatives Ω N D (speedByResidual e))
    (hsample : SampleCosts e Ω N U P)
    (hS : Products.Sup N m B (state q) x) (hG : 1 ≤ G)
    (hscale : m ^ (1/10 : ℝ) ≤ G*ε)
    (hz₀ : ‖CoreProjection.hSlot (state q x)‖ ≤ B)
    (hsmall : ∀ β : Word, β.length ≤ 13 →
      ‖CoreProjection.hSlot (jet β (state q) x)‖ ≤ B*ε)
    {α : Word} (hα : α ∈ Hierarchy.lower N) :
    weight m α * projectedErrNorm q x α ≤
      (3*lowerCost N U P + twoPointBadCost N D G B) *
        (major q cut ν N m M H x + m ^ (-(3:ℝ)/10) * Recovery.Product.size q N m x) := by
  let T := major q cut ν N m M H x
  have hT : 0 ≤ T := Real.sqrt_nonneg _
  have hy (β : Word) (hβ : β ∈ Hierarchy.lower N) :
      m ^ Recovery.Product.power β * ‖jet β (state q) x‖ ≤ T :=
    jet_major_fixed test hz d he hε heq cut ν β hβ
  have hx := source_two_point_paid d he hε heq hr hΩ hd hsample hT hy hS hG
    hscale hz₀ hsmall hα
  exact hx

end MHDFourCusp.MHD.PressureWord.LowerTest
