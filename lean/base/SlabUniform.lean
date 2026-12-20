import SlabBounds
import SlabInput

/-!
# Pointwise estimates from a cylinder slice bound

The relative mass controls the difference from the plane datum. Adding
the bound for that datum gives one constant for every field and time
satisfying the same slice estimate.
-/
namespace Cusp.Cartesian
open Set SimpleWave StripNorm Chain Weights
open scoped ContDiff

variable {n : ℕ} {R : ℝ} {period : Fin n → ℝ} {E : Type} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E]
  {A : E → E →L[ℝ] E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ} {Ω : Set E}

theorem slab_uniform (hr : 0 < R) (hp : ∀ i, 0 < period i)
    (prof : Branch.Profile A f w x₀ Ω) (a : ℝ) (ha : 0 < a) (M : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ U : Space n → E, ContDiff ℝ ∞ U →
      (∀ i, Function.Periodic U ((axes hr period hp).period i)) →
      ∀ (H : Set E) (x : Space n), |longitudinal n x| ≤ a →
      SliceBound (axes hr period hp) (cylinderVolume hr period hp)
        (f ∘ longitudinal n) H U (time n x) M →
      U x ∈ H ∧ ∀ α : List (Index n), α.length ≤ sob (n+1)+2 → none ∉ α →
        ‖mixed e α U x‖ ≤ L := by
  have order : sob (n+1)+1 + sob (n+1) ≤ 2*sob (n+1)+1 := by omega
  obtain ⟨C,hC,embed⟩ := slab_low (E := E) (K := sob (n+1)+1) hr hp ha order
  obtain ⟨B,hB,bound⟩ := profile_bound (n := n) prof (sob (n+1)+2)
  let g := f ∘ longitudinal n
  have hg : ContDiff ℝ ∞ g := prof.smooth.comp (longitudinal n).contDiff
  have pg (i) : Function.Periodic g ((axes hr period hp).period i) := by
    intro x
    simp only [g,Function.comp_apply,map_add,((axes hr period hp).common_period i).2,add_zero]
  refine ⟨C * Real.sqrt M + B,add_nonneg (mul_nonneg hC (Real.sqrt_nonneg _)) hB,?_⟩
  intro U hu pu H x hx h
  refine ⟨mem_of_cylinder hr hp pu x h.1,?_⟩
  intro α hα hn
  have mass := slab_mass_bound hr period hp a hu prof.smooth h
  have diff := embed U g hu hg pu pg (time n x) x rfl hx α hα hn
  have close := diff.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt mass) hC)
  exact (sub_le_iff_le_add.mp (norm_sub_norm_le (mixed e α U x) (mixed e α g x))).trans
    (add_le_add close (bound x α hα))

end Cusp.Cartesian
