import FriedrichsCylinderEnergyCutoff
import FriedrichsCylinderDivergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

namespace Cusp.LocalConstruction
open Set MeasureTheory Strip
variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]

/-- The cutoff balance closes time continuity of the full energy once
its post-cancellation residual has a uniform L¹ bound. In particular
the bare time derivative need not be globally integrable. -/
theorem cylinder_full_energy_continuous
    {I : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I)
    (u v ut vt : ℝ → Cylinder3 p q → ℝ)
    (huC : ∀ t ∈ I, Continuous (u t)) (hvC : ∀ t ∈ I, Continuous (v t))
    (hutC : ContinuousOn (fun z : ℝ × Cylinder3 p q => ut z.1 z.2) (I ×ˢ univ))
    (hvtC : ContinuousOn (fun z : ℝ × Cylinder3 p q => vt z.1 z.2) (I ×ˢ univ))
    (hud : ∀ t ∈ I, ∀ x, HasDerivAt (fun s => u s x) (ut t x) t)
    (hvd : ∀ t ∈ I, ∀ x, HasDerivAt (fun s => v s x) (vt t x) t)
    (hu : ∀ t ∈ I, Integrable (u t)) (hv : ∀ t ∈ I, Integrable (v t))
    {c : ℝ} (hc : 0 < c)
    (hco : ∀ t ∈ I, ∀ x, 0 ≤ u t x ∧ c * u t x ≤ v t x)
    (ax : Fin 3 → Point 2)
    (Q D : ℕ → ℝ → Fin 3 → Cylinder3 p q → ℝ)
    (L : ℕ → ℝ → Cylinder3 p q → ℝ)
    (hFlux : ∀ n t, t ∈ I → ∀ j,
      Integrable (Q n t j) ∧ Integrable (D n t j) ∧ Continuous (D n t j) ∧
      ∀ z : Point 2, HasDerivAt
        (fun r : ℝ => Q n t j (cover3 (z+r • ax j))) (D n t j (cover3 z)) 0)
    (hBal : ∀ n t, t ∈ I → ∀ x,
      energyCutoff n x * vt t x = L n t x - ∑ j, D n t j x)
    {C : ℝ} (hL : ∀ n t, t ∈ I → Integrable (L n t) ∧ (∫ x, ‖L n t x‖) ≤ C) :
    ContinuousOn (fun t => ∫ x, u t x) I := by
  refine continuous_energy_of_cutoff_derivative (C := C) hIc u v energyCutoff
    (fun n => (energyCutoff_continuous n).measurable)
    (fun _ _ => dataBump.nonneg) (fun _ _ => dataBump.le_one)
    energyCutoff_eventually_one hu hv hc hco ?_ ?_
  · intro n t ht
    exact (cylinder_cutoff_energy_hasDerivAt hI ht u ut huC hutC hud n).2.continuousAt.continuousWithinAt
  · intro n t ht
    obtain ⟨_,hv'⟩ := cylinder_cutoff_energy_hasDerivAt hI ht v vt hvC hvtC hvd n
    obtain ⟨hLi,hLC⟩ := hL n t ht
    have hDi (j : Fin 3) := (hFlux n t ht j).2.1
    have hz (j : Fin 3) : ∫ x, D n t j x = 0 := by
      obtain ⟨hQi,hDi',hDC,hDd⟩ := hFlux n t ht j
      exact cylinder_flux_derivative_integral_zero (ax j) _ _ hQi hDi' hDC hDd
    have hEq : (∫ x, energyCutoff n x * vt t x) = ∫ x, L n t x := by
      simp_rw [hBal n t ht]
      rw [integral_sub hLi (integrable_finset_sum _ (fun i _ => hDi i)),
        integral_finset_sum _ (fun i _ => hDi i)]
      simp [hz]
    exact ⟨(∫ x, L n t x), (norm_integral_le_integral_norm _).trans hLC, hEq ▸ hv'⟩

end Cusp.LocalConstruction

#print axioms Cusp.LocalConstruction.cylinder_full_energy_continuous
