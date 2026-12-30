import MHDFourCusp.TiltedChartFour

/-!
# Reading the original pressure-cell estimates for all the tilted clocks

Only the first four derivatives of position are used. The comparison
point is allowed to vary arbitrarily with the sample. In particular,
no derivative of the map returning the old pressure label occurs.
-/
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Filter Set Topology
open FullBoundary (Problem Development)
open PressureRows (Chart dy)

theorem Source.of_comparison {P : Problem 2 State} {u : Development P} {q : Chart}
    {a b : Strip.Point 2} {t₀ ε C σ A : ℝ} {n : ℕ} {i : Family}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (π : Point →L[ℝ] F) (hπ : ∀ j : Fin 2, π (dy j) = 0) (f : F → ℝ)
    (he : 0 < ε) (hu : ε ≤ 1) (hn : 3 ≤ n) (small : C*ε ≤ i.k/2)
    (smooth : ∀ y : Icc a b, Smooth q (atLabel t₀ y))
    (field : ∀ y : Icc a b, q.u =ᶠ[𝓝 (q.graph (atLabel t₀ y))] u.sol)
    (clock : |sInf (range (fun y : Icc a b => q.J (atLabel t₀ y))) - i.k*ε^51| ≤ C*ε^52)
    (curve : ∀ y : Icc a b, σ/2 ≤ jet [some 0,some 0] q.J (atLabel t₀ y))
    (ordinary : ∀ y : Icc a b, ∀ α : Word, α.length ≤ n+1 → 0 < α.length →
      |jet α q.Φ (atLabel t₀ y)| ≤ A)
    (compare : ∀ y : Icc a b, ∃ p : Point, ∀ α : Word, α.length ≤ n+1 →
      ‖jet α q.Φ (atLabel t₀ y) - jet α (f ∘ π) p‖ ≤ ε^110) :
    Source u q t₀ ε (i.k/2) (σ/4) A a b := by
  refine ⟨smooth,field,?_,?_,?_⟩
  · intro y
    have below : BddBelow (range (fun z : Icc a b => q.J (atLabel t₀ z))) := by
      refine ⟨0,?_⟩
      rintro _ ⟨z,rfl⟩
      exact (smooth z).valid.positive.le
    refine le_trans ?_ (csInf_le below (mem_range_self y))
    have h := (abs_le.mp clock).1
    rw [show ε^52 = ε*ε^51 by ring] at h
    linarith only [h,mul_le_mul_of_nonneg_right small (pow_pos he 51).le]
  · intro y
    exact (show 2*(σ/4) = σ/2 by ring).trans_le (curve y)
  · intro y
    obtain ⟨p,hp⟩ := compare y
    exact EntryWords.of_comparison he hu hn π hπ f p (ordinary y) hp

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Source.of_comparison
