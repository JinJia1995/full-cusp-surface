import MHDFourCusp.TiltedRestart27Within

/-!
# Moving evaluation in the common pressure strip

The derivative lattice may stop one order earlier on the terminal
face than on the open strip. This makes no difference to the
Lipschitz control at the highest closed order: the inequality on
the open convex portion extends to the closed face by continuity.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
open Set Filter Topology
open scoped ContDiff
variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {s u : Set X} {C : ℝ}
  {n : ℕ}

theorem dense_degree {f : X → E}
    (hu : UniqueDiffOn ℝ s) (sub : u ⊆ s) (dense : s ⊆ closure u)
    (cv : Convex ℝ u) (diff : UniqueDiffOn ℝ u)
    (h : ContDiffOn ℝ n f s)
    (h₀ : ContDiffOn ℝ (↑(n+1) : WithTop ℕ∞) f u)
    (b₀ : ∀ z ∈ u, ‖iteratedFDerivWithin ℝ (n+1) f u z‖ ≤ C) :
    ∀ x ∈ s, ∀ y ∈ s,
      ‖iteratedFDerivWithin ℝ n f s y-iteratedFDerivWithin ℝ n f s x‖ ≤ C*‖y-x‖ := by
  refine dense_lipschitz sub dense (h.continuousOn_iteratedFDerivWithin le_rfl hu) ?_
  intro x hx y hy
  rw [← iteratedFDerivWithin_subset sub diff hu h hx,
      ← iteratedFDerivWithin_subset sub diff hu h hy]
  refine cv.norm_image_sub_le_of_norm_fderivWithin_le
    (h₀.differentiableOn_iteratedFDerivWithin (m := n) (by exact_mod_cast Nat.lt_succ_self n) diff) ?_ hx hy
  exact fun z hz => (norm_fderivWithin_iteratedFDerivWithin (𝕜 := ℝ)).trans_le (b₀ z hz)

theorem moving_limit {g : ℕ → X → E} {x : X} {y : ℕ → X} {v : E}
    (fixed : Tendsto (fun j => g j x) along (𝓝 v)) (moving : Tendsto y along (𝓝 x))
    (cost : ∀ᶠ j in along, ‖g j (y j)-g j x‖ ≤ C*‖y j-x‖) :
    Tendsto (fun j => g j (y j)) along (𝓝 v) := by
  have small : Tendsto (fun j => C*‖y j-x‖) along (𝓝 0) := by
    simpa only [sub_self,norm_zero,mul_zero] using ((moving.sub_const x).norm.const_mul C)
  have negligible : Tendsto (fun j => g j (y j)-g j x) along (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) cost small)
  simpa only [sub_add_cancel,zero_add] using negligible.add fixed

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ E]

theorem dense_diagonal (n : ℕ) (f : ℕ → X → E)
    (hs : Convex ℝ s) (hu : UniqueDiffOn ℝ s)
    (sub : u ⊆ s) (dense : s ⊆ closure u) (hu₀ : Convex ℝ u)
    (diff : UniqueDiffOn ℝ u) (hc : 0 ≤ C)
    (h : ∀ i, ContDiffOn ℝ (↑n : WithTop ℕ∞) (f i) s)
    (b : ∀ i z, z ∈ s → ∀ j, j ≤ n → ‖iteratedFDerivWithin ℝ j (f i) s z‖ ≤ C)
    (h₀ : ∀ i, ContDiffOn ℝ (↑(n+1) : WithTop ℕ∞) (f i) u)
    (b₀ : ∀ i z, z ∈ u → ∀ j, j ≤ n+1 → ‖iteratedFDerivWithin ℝ j (f i) u z‖ ≤ C) :
    ContDiffOn ℝ (↑n : WithTop ℕ∞) (value f) s ∧
    ∀ z ∈ s, ∀ y : ℕ → X, Tendsto y along (𝓝[s] z) →
      Tendsto (fun i => f i (y i)) along (𝓝 (value f z)) ∧
      ∀ j, j ≤ n → Tendsto (fun i => iteratedFDerivWithin ℝ j (f i) s (y i))
        along (𝓝 (iteratedFDerivWithin ℝ j (value f) s z)) := by
  obtain ⟨reg,paid⟩ := within_limit_dense n f hs hu sub dense hu₀ diff hc h b h₀ b₀
  refine ⟨reg,?_⟩
  intro z hz y hy
  have stay := hy.eventually eventually_mem_nhdsWithin
  have t := hy.mono_right nhdsWithin_le_nhds
  constructor
  · have conv : Tendsto (fun i => f i z) along (𝓝 (value f z)) :=
      bounded f z (C := C) (Eventually.of_forall fun i => by
        simpa only [norm_iteratedFDerivWithin_zero] using b i z hz 0 (by omega))
    refine moving_limit (g := f) conv t (C := C) ?_
    filter_upwards [stay] with i hi
    exact dense_lipschitz sub dense (h i).continuousOn (C := C) (fun _ hx _ hv =>
      within_lipschitz hu₀ diff (f := f i) (C := C) ((h₀ i).of_le (by simp))
        (fun v hv => b₀ i v hv 1 (by omega)) hx hv) z hz _ hi
  intro j hj
  refine moving_limit (g := fun i => iteratedFDerivWithin ℝ j (f i) s)
    (paid z hz j hj) t (C := C) ?_
  filter_upwards [stay] with i hi
  have le : (j : WithTop ℕ∞) ≤ n := by exact_mod_cast hj
  have suc : ((↑(j+1)) : WithTop ℕ∞) ≤ ↑(n+1) := by exact_mod_cast Nat.succ_le_succ hj
  exact dense_degree (C := C) hu sub dense hu₀ diff ((h i).of_le le)
    ((h₀ i).of_le suc) (fun v hv => b₀ i v hv (j+1) (by omega)) z hz _ hi

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.dense_diagonal
