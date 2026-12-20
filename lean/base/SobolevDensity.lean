import SobolevApproximation
import SobolevRows
import SobolevSum
import JetData

/-!
# Density in the initial cell norm

The background depends on the longitudinal coordinate alone. We add
the same background to each regularized perturbation and restrict to
the cell only after taking spatial derivatives. The energy is written
as a sum over words in the spatial indices, with no time index.
-/
namespace Cusp.Cartesian
open Filter MeasureTheory Set Strip
open scoped ContDiff Topology
noncomputable section

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

variable {N : ℕ} {period : Fin n → ℝ} {P D₀ : ℝ}
  {J J' : List (Fin (n+1)) → Point n → E}

theorem WeakPerturbation.supported (data : WeakPerturbation N period P D₀ J)
    {R : ℝ} (hr : 0 < R) (hp : ∀ i, 0 < period i)
    (a b : Point n) (f : ℝ → E) (hf : ContDiff ℝ ∞ f) :
    StripNorm.SupportedJets (axes hr period hp) N a b P D₀ (f ∘ longitudinal n)
      (data.rows a b f hf) := by
  let base := f ∘ longitudinal n
  have hb : ContDiff ℝ ∞ base := hf.comp (longitudinal n).contDiff
  let u := fun i => regularize P D₀ i (J [])
  refine ⟨fun i => base + lift (u i),fun i => hb.add (lift_smooth (data.smooth i)),?_,?_,?_⟩
  · intro i x _ far
    change base x + regularize P D₀ i (J []) (spaceProj n x) = base x
    rw [data.support i (spaceProj n x) far,add_zero]
  · intro i j
    have bg : Function.Periodic base ((axes hr period hp).period j) := by
      intro x
      simp only [base, Function.comp_apply,map_add,
        ((axes hr period hp).common_period j).2,add_zero]
    have pg := lift_period (data.regular_period i j)
    rw [map_smul,spatial_single,← axes_period hr period hp j] at pg
    intro x
    exact congrArg₂ (· + ·) (bg x) (pg x)
  · intro β hβ
    obtain ⟨α,hα,rfl⟩ := spatial_letters (N+1) β hβ
    rw [data.rows_map a b f hf α hα]
    exact data.jet_limit a b base hb α hα

omit [FiniteDimensional ℝ E] in
theorem WeakPerturbation.mass_identity (data : WeakPerturbation N period P D₀ J)
    (a b : Point n) (f : ℝ → E) (hf : ContDiff ℝ ∞ f) :
    (∑ β ∈ Cell.spatialWords (none : Index n) (N+1),
      ‖data.rows a b f hf β - Reg.smoothJet e a b (SimpleWave.Axes.origin e none)
        (spatial n) 0 (f ∘ longitudinal n) (hf.comp (longitudinal n).contDiff) β‖^2) =
      ∑ α ∈ StripNorm.words (Fin (n+1)) (N+1), ∫ x in Icc a b, ‖J α x‖^2 :=
  (data.energy a b f hf).trans (spatial_sum n (N+1) (fun α => ∫ x in Icc a b, ‖J α x‖^2))

theorem WeakPerturbation.closed_ball (data : WeakPerturbation N period P D₀ J)
    {R : ℝ} (hr : 0 < R) (hp : ∀ i, 0 < period i)
    (a b : Point n) (f : ℝ → E) (hf : ContDiff ℝ ∞ f) {r : ℝ} (size : 0 ≤ r)
    (bound : (∑ α ∈ StripNorm.words (Fin (n+1)) (N+1), ∫ x in Icc a b, ‖J α x‖^2) ≤ r^2) :
    let base := f ∘ longitudinal n
    let ax := axes hr period hp
    ∃ (g : ℕ → Space n → E) (sm : ∀ i, ContDiff ℝ ∞ (g i)),
      (∀ i x, time n x = 0 → D₀ ≤ |longitudinal n x-P| → g i x = base x) ∧
      (∀ i j, Function.Periodic (g i) (ax.period j)) ∧
      (∀ i, Reg.mass e none N a b (SimpleWave.Axes.origin e none) (spatial n) (g i) base 0 ≤ r^2) ∧
      (∀ β ∈ Cell.spatialWords none (N+1), Tendsto (fun i =>
        Reg.smoothJet e a b (SimpleWave.Axes.origin e none) (spatial n) 0 (g i) (sm i) β)
        atTop (𝓝 (data.rows a b f hf β))) := by
  intro base ax
  apply (data.supported hr hp a b f hf).closed_ball (hf.comp (longitudinal n).contDiff) _ size
  · exact (data.mass_identity a b f hf).le.trans bound
  intro i x
  simp only [Function.comp_apply,map_add,((axes hr period hp).common_period i).2,add_zero]

end
end Cusp.Cartesian
