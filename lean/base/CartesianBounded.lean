import SmoothLift
import Relabel

/-!
# Bounded spatial perturbations on the cylinder

At time zero every point has a periodic representative with the same
longitudinal coordinate. Restrict that coordinate to the support interval
and take the supremum on a compact set. Lifting the datum leaves its
range unchanged.
-/
namespace Cusp.Cartesian
open Set SimpleWave Strip
noncomputable section

variable {n : ℕ} {R P D₀ : ℝ} {period : Fin n → ℝ} {E : Type}
  {h : Point n → E}

theorem lift_transverse (hr : 0 < R) (hp : ∀ i, 0 < period i)
    (per : ∀ i : Fin n, Function.Periodic h (period i • (Pi.single i.succ 1 : Point n))) (i : Fin n) :
    Function.Periodic (lift h) ((axes hr period hp).period i) := by
  have H := lift_period (per i)
  rwa [map_smul,spatial_single,← axes_period hr period hp i] at H

variable [NormedAddCommGroup E]

theorem lift_bounded (hr : 0 < R) (hp : ∀ i, 0 < period i)
    (cont : Continuous h) (supp : ∀ x, D₀ ≤ |x 0-P| → h x = 0)
    (per : ∀ i : Fin n, Function.Periodic h (period i • (Pi.single i.succ 1 : Point n))) :
    ∃ B : ℝ, ∀ x, ‖lift h x‖ ≤ B := by
  let ax := axes hr period hp
  let Z := ↥(Icc (lower R) (upper R period))
  let f : ℝ × Z → E := fun q => lift h (ax.representative (0,q.1) q.2)
  have cf : Continuous f :=
    (cont.comp (spaceProj n).continuous).comp
      (ax.representative_continuous.comp ((continuous_const.prodMk continuous_fst).prodMk
        continuous_snd))
  have kc : IsCompact ((Icc (P-D₀) (P+D₀)) ×ˢ (univ : Set Z)) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨B,bound⟩ := kc.exists_bound_of_continuousOn cf.continuousOn
  refine ⟨max B 0,fun x => ?_⟩
  let u := spaceProj n x
  by_cases far : D₀ ≤ |u 0-P|
  · change ‖h u‖ ≤ _
    rw [supp u far,norm_zero]
    exact le_max_right _ _
  obtain ⟨z,v,eq,_,_,shift⟩ := ax.representative_exists (lift h)
    (axes_span hr period hp) (lift_transverse hr hp per) (spatial n u)
  have stay : u 0 ∈ Icc (P-D₀) (P+D₀) := by
    obtain ⟨hl,hu⟩ := abs_lt.mp (lt_of_not_ge far)
    constructor <;> linarith
  change ‖lift h (spatial n u)‖ ≤ _
  rw [eq,shift]
  exact (bound (u 0,z) ⟨stay,mem_univ _⟩).trans (le_max_left _ _)

end
end Cusp.Cartesian
