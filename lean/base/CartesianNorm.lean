import SobolevSum

/-!
# Initial mass in spatial coordinates

The ordered words include the empty word, which measures the field
itself. All other terms are spatial derivatives of the perturbation.
The time-independent lift preserves these derivatives, and subtraction
cancels the plane profile in each term of the energy.
-/
namespace Cusp.Cartesian
open Set Strip Chain SimpleWave StripNorm MeasureTheory Filter
open scoped ContDiff

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def initialMass (N : ℕ) (a b : Point n) (h : Point n → E) : ℝ :=
  ∑ α ∈ words (Fin (n+1)) (N+1),
    ∫ x in Icc a b, ‖mixed (fun i => (Pi.single i 1 : Point n)) α h x‖^2

theorem initial_mass (N : ℕ) (a b : Point n) (f : ℝ → E) (h : Point n → E)
    (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h) :
    Reg.mass e none N a b (Axes.origin e none) (spatial n)
      ((f ∘ longitudinal n) + lift h) (f ∘ longitudinal n) 0 = initialMass N a b h := by
  let d := fun i : Fin (n+1) => (Pi.single i 1 : Point n)
  have base := hf.comp (longitudinal n).contDiff
  have full : ContDiff ℝ ∞ ((f ∘ longitudinal n) + lift h) := base.add (lift_smooth hh)
  rw [Reg.mass_eq_jet_sum _ _ _ _ _ _ _ _ _ _ full base]
  refine Eq.trans ?_ (spatial_sum n (N+1) (fun α => ∫ x in Icc a b, ‖mixed d α h x‖^2))
  refine Finset.sum_congr rfl fun β hβ => ?_
  obtain ⟨α, _, rfl⟩ := spatial_letters (N+1) β hβ
  rw [List.filterMap_map, Function.id_comp, List.filterMap_some]
  unfold Reg.smoothJet
  rw [← MemLp.toLp_sub, Reg.cell_norm_sq]
  refine Eq.trans ?_ (integral_subtype_comap measurableSet_Icc (fun x => ‖mixed d α h x‖^2))
  apply integral_congr_ae
  filter_upwards with z
  rw [Pi.sub_apply, Reg.mixed_add_local e _ base.contDiffAt (lift_smooth hh).contDiffAt,
    add_sub_cancel_left, mixed_lift hh, lift_cell]

end Cusp.Cartesian
