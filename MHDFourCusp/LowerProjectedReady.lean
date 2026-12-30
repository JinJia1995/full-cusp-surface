import MHDFourCusp.LowerRowScaled
import MHDFourCusp.LowerPairProjectedSplit
import MHDFourCusp.LowerMatrixUniform

/-! Restrict the fixed coefficient test to the actual prepared prefix. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.LowerTest
open Cusp Set
open PressureRows (Chart Eigen)
open PressureEnergy (Box)
open PressureEnergy.Solution (graph)
open LowerMatrix (Normalized Prepared)
open scoped ContDiff

variable {e : Eigen} {K : Set Q} {D : ℝ}

theorem row_on_normalized_prefix (hc : IsCompact K)
    (hr : ∀ z ∈ K, (symbols e).RegularAt z)
    (hs : ∀ z ∈ K, ContDiffAt ℝ ∞ Top.form z) :
    ∃ L ≥ (1:ℝ), ∀ {b : Box} {q : Chart} {ε : ℝ},
      0 < ε → ε ≤ 1 → q.e = e.scaled ε →
      b.On (Smooth q) → Normalized b q K D ε →
      b.On (fun x => LowerRows.Bounds q x L) := by
  obtain ⟨L,hL,hrow⟩ := LowerRows.uniform_scaled hc hr hs D
  refine ⟨L,hL,?_⟩
  intro b q ε he hε heq hsm hz t ht z hz'
  obtain ⟨_,hk,hgrad⟩ := hz t ht z hz'
  exact hrow he hε heq (hsm t ht z hz') hk hgrad

theorem projected_threshold_of_prepared {b : Box} {q : Chart} {cut : ℝ → ℝ}
    {ν G L₁ H₁ c Λ J₀ T C L M H : ℝ} {N : ℕ}
    (ready : Prepared b q cut ν G L₁ H₁ c Λ J₀ T)
    (hΛ : projectedLevel N C L M H ≤ Λ) :
    b.On (fun x => projectedLevel N C L M H ≤ c * (graph q cut ν).fields.m' x ∨
      J₀ ≤ q.J x) := by
  intro t ht z hz
  exact (ready.extra t ht z hz).imp (hΛ.trans ·) id

end MHDFourCusp.MHD.PressureWord.LowerTest
end
