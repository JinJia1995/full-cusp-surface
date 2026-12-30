import MHDFourCusp.TiltedRestart27StripLimit

/-!
# Passing to the common incoming strip after a data-dependent index

At fixed amplitude, the support at angle zero is long enough for
the common strip on a set of indices belonging to the fixed filter.
Using exactly that filter keeps the limiting physical development,
time, position, state and all mixed derivatives in agreement.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Roof
open Cusp Set Filter Topology
open FullCover (Angles)
open FullSine (X)
open CartesianEnergy.FiniteLimit (value)
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {r τ B C : ℝ} {f : ℕ → X → E}

omit [FiniteDimensional ℝ E] in
theorem after_index {s : Set X} {p : (X → E) → Prop}
    (ready : ∀ᶠ j in CartesianEnergy.FiniteLimit.along, p (f j))
    (keep : ∀ g : ℕ → X → E, (∀ j, p (g j)) →
      ContDiffOn ℝ 10 (value g) s ∧
      ∀ y ∈ s, ∀ v : ℕ → X, Tendsto v CartesianEnergy.FiniteLimit.along (𝓝[s] y) →
        Tendsto (fun j => g j (v j)) CartesianEnergy.FiniteLimit.along (𝓝 (value g y)) ∧
        ∀ n ≤ 10, Tendsto (fun j => iteratedFDerivWithin ℝ n (g j) s (v j))
          CartesianEnergy.FiniteLimit.along (𝓝 (iteratedFDerivWithin ℝ n (value g) s y))) :
    ContDiffOn ℝ 10 (value f) s ∧
    ∀ y ∈ s, ∀ v : ℕ → X, Tendsto v CartesianEnergy.FiniteLimit.along (𝓝[s] y) →
      Tendsto (fun j => f j (v j)) CartesianEnergy.FiniteLimit.along (𝓝 (value f y)) ∧
      ∀ n ≤ 10, Tendsto (fun j => iteratedFDerivWithin ℝ n (f j) s (v j))
        CartesianEnergy.FiniteLimit.along (𝓝 (iteratedFDerivWithin ℝ n (value f) s y)) := by
  classical
  obtain ⟨m,hm⟩ := ready.exists
  let g := fun j => if p (f j) then f j else f m
  have safe (j) : p (g j) := by
    by_cases h : p (f j)
    · rw [show g j = f j from if_pos h]
      exact h
    · rw [show g j = f m from if_neg h]
      exact hm
  have same : ∀ᶠ j in CartesianEnergy.FiniteLimit.along, g j = f j := ready.mono (fun j hj => if_pos hj)
  have eq : value g = value f := by
    funext y
    unfold value limUnder
    rw [Filter.map_congr (show (fun j => g j y) =ᶠ[CartesianEnergy.FiniteLimit.along] (fun j => f j y) from
      same.mono fun j hj => congrFun hj y)]
  have res := keep g safe
  rw [eq] at res
  refine ⟨res.1,?_⟩
  intro y hy v hv
  obtain ⟨a,b⟩ := res.2 y hy v hv
  refine ⟨a.congr' (same.mono fun j hj => congrFun hj (v j)),?_⟩
  intro n hn
  exact (b n hn).congr' (same.mono fun j hj =>
    congrArg (fun g => iteratedFDerivWithin ℝ n g s (v j)) hj)

theorem late_strip (hc : 0 ≤ C)
    (ready : ∀ᶠ j in CartesianEnergy.FiniteLimit.along,
      ContDiffOn ℝ 11 (f j) (closedStrip (-r) r τ) ∧
      ∀ y ∈ closedStrip (-r) r τ, ∀ n ≤ 11,
        ‖iteratedFDerivWithin ℝ n (f j) (closedStrip (-r) r τ) y‖ ≤ C) :
    let W := closedStrip (-r) r τ
    ContDiffOn ℝ 10 (value f) W ∧
    ∀ y ∈ W, ∀ v : ℕ → X, Tendsto v CartesianEnergy.FiniteLimit.along (𝓝[W] y) →
      Tendsto (fun j => f j (v j)) CartesianEnergy.FiniteLimit.along (𝓝 (value f y)) ∧
      ∀ n ≤ 10, Tendsto (fun j => iteratedFDerivWithin ℝ n (f j) W (v j))
        CartesianEnergy.FiniteLimit.along (𝓝 (iteratedFDerivWithin ℝ n (value f) W y)) := by
  intro W
  exact after_index (f := f)
    (p := fun g => ContDiffOn ℝ 11 g W ∧
      ∀ y ∈ W, ∀ n ≤ 11, ‖iteratedFDerivWithin ℝ n g W y‖ ≤ C) ready
    (fun g good => strip_compactness hc (fun j => (good j).1) (fun j => (good j).2))

theorem late_derivatives (hc : 0 ≤ C)
    (ready : ∀ᶠ j in CartesianEnergy.FiniteLimit.along,
      ContDiffOn ℝ 10 (f j) (closedStrip (-r) r τ) ∧
      ContDiffOn ℝ 11 (f j) (openStrip (-r) r τ) ∧
      (∀ y ∈ closedStrip (-r) r τ, ∀ n ≤ 10,
        ‖iteratedFDerivWithin ℝ n (f j) (closedStrip (-r) r τ) y‖ ≤ C) ∧
      ∀ y ∈ openStrip (-r) r τ, ∀ n ≤ 11, ‖iteratedFDeriv ℝ n (f j) y‖ ≤ C) :
    let W := closedStrip (-r) r τ
    ContDiffOn ℝ 10 (value f) W ∧
    ∀ y ∈ W, ∀ v : ℕ → X, Tendsto v CartesianEnergy.FiniteLimit.along (𝓝[W] y) →
      Tendsto (fun j => f j (v j)) CartesianEnergy.FiniteLimit.along (𝓝 (value f y)) ∧
      ∀ n ≤ 10, Tendsto (fun j => iteratedFDerivWithin ℝ n (f j) W (v j))
        CartesianEnergy.FiniteLimit.along (𝓝 (iteratedFDerivWithin ℝ n (value f) W y)) := by
  intro W
  let U := openStrip (-r) r τ
  exact after_index (f := f)
    (p := fun g => ContDiffOn ℝ 10 g W ∧ ContDiffOn ℝ 11 g U ∧
      (∀ y ∈ W, ∀ n ≤ 10, ‖iteratedFDerivWithin ℝ n g W y‖ ≤ C) ∧
      ∀ y ∈ U, ∀ n ≤ 11, ‖iteratedFDeriv ℝ n g y‖ ≤ C) ready
    (fun g good => strip_derivatives hc (fun j => (good j).1) (fun j => (good j).2.1)
      (fun j => (good j).2.2.1) (fun j => (good j).2.2.2))

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Roof
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Roof.late_strip
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Roof.late_derivatives
