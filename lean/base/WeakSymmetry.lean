import SobolevData

/-!
# Transverse periods of the weak derivatives

The mollified perturbation has each transverse period pointwise.
Translation commutes with its spatial derivatives, so the mollified
weak derivatives have the same period. Almost everywhere convergence
at both points of a translated pair gives the assertion for the
original weak derivatives.
-/
namespace Cusp.Cartesian
open Filter MeasureTheory Strip

variable {n N : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {period : Fin n → ℝ} {P D₀ : ℝ}
  {J : List (Fin (n+1)) → Point n → E}

theorem WeakPerturbation.periodic_derivative (data : WeakPerturbation N period P D₀ J)
    (α : List (Fin (n+1))) (hα : α.length ≤ N+1) (j : Fin n) :
    ∀ᵐ x ∂volume, J α (x + period j • (Pi.single j.succ 1 : Point n)) = J α x := by
  let v := period j • (Pi.single j.succ 1 : Point n)
  let e := fun k : Fin (n+1) => (Pi.single k 1 : Point n)
  have hr : (0:ℝ) < 1 := zero_lt_one
  have limit := mollify_ae hr (data.local_integrable α hα)
  filter_upwards [limit,(quasiMeasurePreserving_add_right volume v).ae limit] with x hx hv
  refine tendsto_nhds_unique_of_eventuallyEq hv hx (Eventually.of_forall fun i => ?_)
  change mollify hr i (J α) (x+v) = mollify hr i (J α) x
  rw [← data.mixed_mollify hr i α hα]
  let u := mollify hr i (J [])
  have eq : (fun z => u (z+v)) = u := funext (mollify_period hr i (data.periodic j))
  exact congrFun ((StripNorm.mixed_translate e α u v).symm.trans
    (congrArg (Chain.mixed e α) eq)) x

end Cusp.Cartesian
