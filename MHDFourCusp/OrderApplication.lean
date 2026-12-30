import MHDFourCusp.OrderWave

/-!
# All twenty-four orders with common thresholds and one nonplanar perturbation
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7800
noncomputable section
namespace MHDFourCusp.MHD.General.Prescribed
open Cusp Filter Set Topology
open scoped ContDiff

open Comparison
open FullBoundary (Development)
open FullAtlas (event)
open FullCover (Angles)
open MHDFourCusp.Cauchy (SurfaceData)
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 1150
variable {I : Family → Set ℝ} {a α σ : Family → ℝ} {s : Schedule}
    {l : Layout I a} {A C ε ρ t : ℝ} {d : PlaneBounds}
    {r : Rank} {T X : SurfaceData} {m N P : ℕ}

/-- Uniform over every ranking and both fixed-component experiments, with
the same amplitude threshold even for the nonplanar realization. -/
theorem formation_permutations (m : ℕ) :
    Fintype.card Rank = 24 ∧ exampleLayout.Pairs ∧
    (∀ r, Strict r (grid r) ∧ delta r (grid r) = 1/30) ∧
    ∃ d : PlaneBounds, ∃ ρ₀ > (0:ℝ), ∃ N₀ : ℕ, max m 16+11 ≤ N₀ ∧
      ∀ N ≥ N₀, ∃ P : ℕ, 0 < P ∧ ∀ ρ ∈ Ioc (0:ℝ) ρ₀, ∃ A ≥ (1:ℝ),
        ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) ε₀,
          (∀ (b : Fixed) (r : Rank),
            exampleLayout.Balls (choice b r) r (max m 16) N P d A ρ ε) ∧
          ∀ Q ≥ P, SharedWave (max m 16) N Q d A ρ ε := by
  obtain ⟨count,pairs,strict,d,ρ₀,hρ₀,N₀,hN₀,go⟩ := all_orders m
  refine ⟨count,pairs,strict,d,ρ₀,hρ₀,N₀,hN₀,?_⟩
  intro N hN
  have low : 2 ≤ N := by omega
  obtain ⟨P,hP,get⟩ := go N hN
  refine ⟨P,hP,?_⟩
  intro ρ hρ
  obtain ⟨A,hA,ε₀,hε₀,run⟩ := get ρ hρ
  obtain ⟨ε₁,hε₁,wave⟩ :=
    wave_threshold (A := A) (ρ := ρ) (d := d) (m := max m 16) (P := P) low
  refine ⟨A,hA,min ε₀ ε₁,lt_min hε₀ hε₁,?_⟩
  intro ε he
  obtain ⟨h₀,h₁⟩ := lt_min_iff.mp he.2
  have balls := fun b r => choice_balls b r (run ε ⟨he.1,h₀⟩ b r) he.1 low
  exact ⟨balls,fun Q hQ => wave ε ⟨he.1,h₁⟩ Q hQ balls⟩

/-- The two slow families can both arrive before either fast family. -/
def slowFirst : Rank where
  toFun
    | .leftFast => 2
    | .leftSlow => 0
    | .rightSlow => 1
    | .rightFast => 3
  invFun i := ![Family.leftSlow,.rightSlow,.leftFast,.rightFast] i
  left_inv i := by cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

theorem slow_first (h : SurfaceOrder C ε (1/30) a (grid slowFirst) σ T X t)
    (he : 0 < ε) :
    (∀ w z, T .leftSlow w < T .rightSlow z) ∧
    (∀ w z, T .rightSlow w < T .leftFast z) ∧
    (∀ w z, T .leftFast w < T .rightFast z) ∧
    (∀ i z, t = T i z → i = .leftSlow) := by
  rw [← grid_delta slowFirst] at h
  have lt (i j) := (h.ranked_iff (i := i) (j := j) (grid_strict slowFirst) he).mp
  refine ⟨lt _ _ (by decide),lt _ _ (by decide),lt _ _ (by decide),?_⟩
  intro i z eq
  exact slowFirst.injective (h.ranked_first (grid_strict slowFirst) eq)

end MHDFourCusp.MHD.General.Prescribed
end

#print axioms MHDFourCusp.MHD.General.Prescribed.formation_permutations
#print axioms MHDFourCusp.MHD.General.Prescribed.slow_first
