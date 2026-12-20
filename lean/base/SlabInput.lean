import SlabVolume
import SliceTrace

/-!
# Spatial estimates on a fixed Cartesian slab

The norm on a cylinder slice counts the squares of the spatial derivatives
up to order 2 sob(n+1) + 2. Discarding words of higher order and restricting
the longitudinal coordinate both preserve the same upper bound. In particular
the initial Cauchy estimate for a pair of solutions passes to any fixed slab.
-/

namespace Cusp.Cartesian
open Set MeasureTheory StripNorm Entry Weights SimpleWave
open scoped ContDiff

variable {n : ℕ} {R : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (hr : 0 < R) (period : Fin n → ℝ) (hp : ∀ i, 0 < period i)

/-- Restrict the integral and the set of words independently. -/
theorem slab_mass_le (a : ℝ) {U V : Space n → E} {t : ℝ} {k N : ℕ}
    (hk : k ≤ N) (hU : ContDiff ℝ ∞ U) (hV : ContDiff ℝ ∞ V)
    (hi : Integrable (fun z => spatialDensity e none N U V ((axes hr period hp).cylinder t z))
      (cylinderVolume hr period hp)) :
    Reg.mass e none k (lower a) (upper a period) (Axes.origin e none) (spatial n) U V t ≤
      ∫ z, spatialDensity e none N U V ((axes hr period hp).cylinder t z)
        ∂cylinderVolume hr period hp := by
  refine le_trans ?_ (box_integral_le hr period hp (lower a) (upper a period) (fun _ => rfl)
    (fun _ => rfl) t _ (Reg.spatial_cont e none N hU hV) (spatialDensity_nonneg _ _ _ _ _) hi)
  let X : Icc (lower a) (upper a period) → Space n :=
    fun z => Axes.origin e none t + spatial n z.val
  have cx : Continuous X := continuous_const.add ((spatial n).continuous.comp continuous_subtype_val)
  have int (m : ℕ) : Integrable (fun z => spatialDensity e none m U V (X z))
      (Cell.cellVolume (lower a) (upper a period)) :=
    Spatial.integrable_slice _ ((Reg.spatial_cont e none m hU hV).comp cx)
  refine integral_mono (int k) (int N) fun z => ?_
  unfold spatialDensity
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
  intro α hα
  obtain ⟨len, ht⟩ := Cell.mem_spatialWords.mp hα
  exact Cell.mem_spatialWords.mpr ⟨len.trans (Nat.succ_le_succ hk), ht⟩

/-- The full spatial estimate relative to the fixed background. -/
theorem slab_mass_bound (a : ℝ) {U : Space n → E} {f : ℝ → E} {H : Set E} {t M : ℝ}
    (hU : ContDiff ℝ ∞ U) (hf : ContDiff ℝ ∞ f)
    (h : SliceBound (axes hr period hp) (cylinderVolume hr period hp)
      (f ∘ longitudinal n) H U t M) :
    Reg.mass e none (2*sob (n+1)+1) (lower a) (upper a period) (Axes.origin e none)
      (spatial n) U (f ∘ longitudinal n) t ≤ M :=
  (slab_mass_le hr period hp a le_rfl hU (hf.comp (longitudinal n).contDiff) h.2.1).trans h.2.2

/-- The lower order initial estimate used in the local comparison. -/
theorem slab_mass_cauchy (a : ℝ) {W : ℕ → Space n → E}
    (smooth : ∀ i, ContDiff ℝ ∞ (W i))
    (initial : SliceCauchy (axes hr period hp) (cylinderVolume hr period hp) W 0) :
    ∀ ε : ℝ, 0 < ε → ∃ i₀ : ℕ, ∀ i ≥ i₀, ∀ j ≥ i₀,
      Reg.mass e none (sob (n+1)) (lower a) (upper a period) (Axes.origin e none)
        (spatial n) (W i) (W j) 0 ≤ ε := by
  intro ε hε
  obtain ⟨i₀, h⟩ := initial ε hε
  refine ⟨i₀, fun i hi j hj => ?_⟩
  obtain ⟨integ, bound⟩ := h i hi j hj
  have order : sob (n+1) ≤ 2*sob (n+1)+1 := by omega
  exact (slab_mass_le hr period hp a order (smooth i) (smooth j) integ).trans bound

end Cusp.Cartesian
