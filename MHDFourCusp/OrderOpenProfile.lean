import MHDFourCusp.OrderOpenTest

/-!
# A uniform C³ neighborhood in the original vector-valued profiles
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7800
noncomputable section
namespace MHDFourCusp.MHD.General.Prescribed
open Cusp Filter Set Topology
open scoped ContDiff

open Localization (Minimum of_initial_test)
variable {φ ψ : ℝ → State} {a τ : Family → ℝ} {β η : ℝ}

/-- The open C³ test on the whole real line. The support of a perturbation
need not fit inside the support of the reference pulse. -/
def NearThree {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (δ : ℝ) (f g : ℝ → E) : Prop :=
  ∀ n : ℕ, n ≤ 3 → ∀ x, dist (iteratedDeriv n g x) (iteratedDeriv n f x) < δ

theorem near_compressions (β : ℝ) (hη : 0 < η) :
    ∃ δ > (0:ℝ), ∀ φ ψ, PlaneProfile φ → PlaneProfile ψ → NearThree δ φ ψ →
      ∀ i, CloseSlope (compression (background β) φ i)
        (compression (background β) ψ i) η := by
  let L (i : Family) : State →L[ℝ] ℝ :=
    genuine i (background β) • magnetosonicRow i (background β)
  choose d hd control using fun i =>
    Metric.uniformContinuous_iff.mp (L i).uniformContinuous η hη
  obtain ⟨δ,hδ,le⟩ := common_radius d hd
  refine ⟨δ,hδ,?_⟩
  intro φ ψ hf hg h i x
  have bound (n : ℕ) (hn : n+1 ≤ 3) :
      |iteratedDeriv n (compression (background β) ψ i) x -
        iteratedDeriv n (compression (background β) φ i) x| < η := by
    rw [compression_jet hg,compression_jet hf,← Real.dist_eq]
    exact control i ((h (n+1) hn x).trans_le (le i))
  have e₀ := bound 0 (by decide)
  have e₂ := bound 2 (by decide)
  rw [iteratedDeriv_zero,iteratedDeriv_zero] at e₀
  simp only [iteratedDeriv_succ,iteratedDeriv_zero] at e₂
  exact ⟨e₀,e₂⟩

theorem profile_open (h : InitialTest (background β) φ a τ)
    (inj : Function.Injective τ) (hη : 0 < η) :
    ∃ δ > (0:ℝ), ∀ ψ, PlaneProfile ψ → NearThree δ φ ψ →
      ∃ b σ, InitialTest (background β) ψ b σ ∧
        dist b a < η ∧ dist σ τ < η ∧ (∀ i j, σ i < σ j ↔ τ i < τ j) := by
  obtain ⟨e,he,stable⟩ := stable_test h inj hη
  obtain ⟨δ,hδ,ok⟩ := near_compressions β he
  exact ⟨δ,hδ,fun ψ hg close => stable ψ hg (ok φ ψ h.profile hg close)⟩

end MHDFourCusp.MHD.General.Prescribed
end

#print axioms MHDFourCusp.MHD.General.Prescribed.near_compressions
#print axioms MHDFourCusp.MHD.General.Prescribed.profile_open
