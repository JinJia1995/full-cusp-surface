import MHDFourCusp.GeneralEntranceDistance

/-!
# Arbitrary finite order bounds at the incoming points in all four families
-/
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 9000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology
open PlaneRays (Background X α Profile)
open PlaneEquations (Point pulled amplitude)
open Regional (Attained)
open Interaction (spacing graph)
open scoped ContDiff
variable {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {b : P → ℝ} {φ : P → ℝ → State} {a τ : P → Family → ℝ} {c : PlaneBounds} {D A s L : ℝ}

theorem interior_rays (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (hm : ∀ p, InitialTest (background (b p)) (φ p) (a p) (τ p))
    (hf : ∀ n, Continuous (jet (fun p => (hm p).profile) n))
    (hd : 0 ≤ D) (hs : ∀ p x, D < |x| → φ p x = 0)
    (ha : D*17 < A) (ht : 4*A < s) (hl : 0 ≤ L) (N : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p T U,
      Patch (b p) (φ p) ε T U → (∀ x, T x ≤ L/ε) →
      ∀ i (q : Point), Attained T U i q.1 q.2 → s ≤ q.1 → |q.2| ≤ A →
        let Y := X U i
        0 < spacing Y q ∧ Mixed.Bounds i U Y q N 3 C ε ∧
        ‖U (graph Y q)-background (b p)‖ ≤ C*ε := by
  obtain ⟨C,hC,mixed⟩ := regular_estimates hb hc (fun p => (hm p).profile)
    hf hd hs N (n := 3) (by decide) (by norm_num; exact ha) ht hl
  refine ⟨C,hC,?_⟩
  filter_upwards [mixed] with ε mix
  rintro p T U ⟨hT,hpos,h₀,sol,smooth⟩ top i q hq late small
  let z := graph (X U i) q
  have hbelow : PlaneFlow.Below T z := hq.below
  have htime : z.1 ≤ L/ε := hbelow.2.le.trans (top _)
  have inv : α U i z = q.2 := hq.inverse
  have principal : |α U i z| ≤ A := by rw [inv]; exact small
  have eq : Bootstrap.q (α U) i z = q := Prod.ext rfl inv
  have r := mix p T U hT hpos h₀ sol smooth z hbelow htime
  have j := r.2.1 i
  have m := ((r.2.2.2 late).2 i principal).2
  unfold Bootstrap.J at j
  rw [eq] at j m
  exact ⟨j,m,r.1⟩

theorem spacing_bound {i : Family} {U : Profile} {Y : Point → ℝ} {q : Point}
    {N m : ℕ} {C ε : ℝ} (h : Mixed.Bounds i U Y q N m C ε) :
    |spacing Y q| ≤ C := by
  exact (show |spacing Y q| ≤ C*1 from h .spacing 0 0 (by omega)).trans (mul_one C).le

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.interior_rays
#print axioms MHDFourCusp.MHD.General.spacing_bound
