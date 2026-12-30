import MHDFourCusp.TiltedRestart27Limit

/-!
# Compactness through the last face on a fixed convex domain

All derivatives, including mixed derivatives at a one-sided boundary,
are identified as the Fréchet derivatives within the common domain.
The uniqueness condition here is the standard one-sided tangent
condition. No open extension of the limiting fields at the last face
is assumed.
-/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 7600
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
open Set Filter Topology
open scoped ContDiff
variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set X} {C : ℝ}

theorem within_lipschitz {f : X → E}
    (hs : Convex ℝ s) (hu : UniqueDiffOn ℝ s) (h : ContDiffOn ℝ 1 f s)
    (b : ∀ z ∈ s, ‖iteratedFDerivWithin ℝ 1 f s z‖ ≤ C)
    {x : X} (hx : x ∈ s) {y : X} (hy : y ∈ s) :
    ‖f y - f x‖ ≤ C * ‖y-x‖ := by
  apply hs.norm_image_sub_le_of_norm_fderivWithin_le (h.differentiableOn le_rfl) _ hx hy
  intro z hz
  rw [← norm_iteratedFDerivWithin_zero (𝕜 := ℝ) (s := s),
    norm_iteratedFDerivWithin_fderivWithin hu hz]
  exact b z hz

theorem within_zero (f : ℕ → X → E) {x : X}
    (lim : Tendsto (fun i => f i x) along (𝓝 (value f x)))
    (A : Set X) :
    Tendsto (fun i => iteratedFDerivWithin ℝ 0 (f i) A x) along
      (𝓝 (iteratedFDerivWithin ℝ 0 (value f) A x)) :=
  ((continuousMultilinearCurryFin0 ℝ X E).symm.continuous.tendsto _).comp lim

theorem dense_lipschitz {u : Set X} {f : X → E} (sub : u ⊆ s)
    (dense : s ⊆ closure u) (reg : ContinuousOn f s)
    (cost : ∀ x ∈ u, ∀ y ∈ u, ‖f y-f x‖ ≤ C*‖y-x‖) :
    ∀ x ∈ s, ∀ y ∈ s, ‖f y-f x‖ ≤ C*‖y-x‖ := by
  intro x hx y hy
  haveI : NeBot (𝓝[u] x) := mem_closure_iff_nhdsWithin_neBot.mp (dense hx)
  haveI : NeBot (𝓝[u] y) := mem_closure_iff_nhdsWithin_neBot.mp (dense hy)
  have fx : Tendsto f (𝓝[u] x) (𝓝 (f x)) := (reg x hx).mono sub
  have fy : Tendsto f (𝓝[u] y) (𝓝 (f y)) := (reg y hy).mono sub
  have lx : Tendsto (fun z => z) (𝓝[u] x) (𝓝 x) := nhdsWithin_le_nhds
  have ly : Tendsto (fun z => z) (𝓝[u] y) (𝓝 y) := nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto (fx.const_sub (f y)).norm
    ((lx.const_sub y).norm.const_mul C) ?_
  filter_upwards [eventually_mem_nhdsWithin] with z hz
  exact le_of_tendsto_of_tendsto (fy.sub_const (f z)).norm ((ly.sub_const z).norm.const_mul C)
    (eventually_mem_nhdsWithin.mono (cost z hz))

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ E]

theorem within_limit_dense (n : ℕ) (f : ℕ → X → E)
    (hs : Convex ℝ s) (hu : UniqueDiffOn ℝ s) {u : Set X}
    (sub : u ⊆ s) (dense : s ⊆ closure u) (hu₀ : Convex ℝ u)
    (diff : UniqueDiffOn ℝ u) (hc : 0 ≤ C)
    (h : ∀ i, ContDiffOn ℝ (↑n : WithTop ℕ∞) (f i) s)
    (b : ∀ i z, z ∈ s → ∀ j, j ≤ n → ‖iteratedFDerivWithin ℝ j (f i) s z‖ ≤ C)
    (h₀ : ∀ i, ContDiffOn ℝ (↑(n+1) : WithTop ℕ∞) (f i) u)
    (b₀ : ∀ i z, z ∈ u → ∀ j, j ≤ n+1 → ‖iteratedFDerivWithin ℝ j (f i) u z‖ ≤ C) :
    ContDiffOn ℝ (↑n : WithTop ℕ∞) (value f) s ∧
    ∀ z ∈ s, ∀ j, j ≤ n →
      Tendsto (fun i => iteratedFDerivWithin ℝ j (f i) s z)
        along (𝓝 (iteratedFDerivWithin ℝ j (value f) s z)) := by
  induction n generalizing E with
  | zero =>
    have ht (x) (hx : x ∈ s) := bounded f x (C := C) (Eventually.of_forall fun i => by
      simpa only [norm_iteratedFDerivWithin_zero] using b i x hx 0 (by decide))
    constructor
    · rw [Nat.cast_zero,contDiffOn_zero]
      exact (lipschitz f (s := s) (C := C) ht (Eventually.of_forall fun i =>
        dense_lipschitz sub dense (h i).continuousOn (fun _ hx _ hy =>
          within_lipschitz hu₀ diff (f := f i) (C := C) (by simpa using h₀ i)
            (fun z hz => b₀ i z hz 1 le_rfl) hx hy))).1
    intro z hz j hj
    obtain rfl := Nat.eq_zero_of_le_zero hj
    exact within_zero f (ht z hz) s
  | succ n ih =>
    let D := fun i => fderivWithin ℝ (f i) s
    have smooth (i) : ContDiffOn ℝ (↑n : WithTop ℕ∞) (D i) s :=
      (h i).fderivWithin hu (by simp [Nat.cast_add])
    have fee (i z) (hz : z ∈ s) (j) (hj : j ≤ n) :
        ‖iteratedFDerivWithin ℝ j (D i) s z‖ ≤ C := by
      rw [show D i = fderivWithin ℝ (f i) s from rfl,
        norm_iteratedFDerivWithin_fderivWithin hu hz]
      exact b i z hz (j+1) (by omega)
    have bound (i z) (hz : z ∈ s) : ‖f i z‖ ≤ C ∧ ‖D i z‖ ≤ C :=
      ⟨by simpa only [norm_iteratedFDerivWithin_zero] using b i z hz 0 (by omega),
       by simpa only [norm_iteratedFDerivWithin_zero] using fee i z hz 0 (by omega)⟩
    have der (i x) (hx : x ∈ s) : HasFDerivWithinAt (f i) (D i x) s x :=
      ((h i).differentiableOn (by simp) x hx).hasFDerivWithinAt
    have eq₀ (i) : EqOn (D i) (fderivWithin ℝ (f i) u) u :=
      fun z hz => (fderivWithin_subset sub (diff z hz) (der i z (sub hz)).differentiableWithinAt).symm
    have inner (i) : ContDiffOn ℝ (↑(n+1) : WithTop ℕ∞) (D i) u :=
      ((h₀ i).fderivWithin diff (m := ↑(n+1)) (by simp [Nat.cast_add])).congr (eq₀ i)
    have innerFee (i z) (hz : z ∈ u) (j) (hj : j ≤ n+1) :
        ‖iteratedFDerivWithin ℝ j (D i) u z‖ ≤ C := by
      rw [iteratedFDerivWithin_congr (eq₀ i) hz j,
        norm_iteratedFDerivWithin_fderivWithin diff hz]
      exact b₀ i z hz (j+1) (by omega)
    have lip (i) := dense_lipschitz sub dense (smooth i).continuousOn (C := C)
      (fun _ hx _ hy => within_lipschitz hu₀ diff (f := D i) (C := C)
        ((inner i).of_le (by simp)) (fun z hz => innerFee i z hz 1 (by omega)) hx hy)
    obtain ⟨_,limit⟩ := first f D hc hs (Eventually.of_forall der)
      (Eventually.of_forall bound) (Eventually.of_forall lip)
    have eq : EqOn (fderivWithin ℝ (value f) s) (value D) s :=
      fun x hx => (limit x hx).1.fderivWithin (hu x hx)
    obtain ⟨hd,paid⟩ := ih D smooth fee inner innerFee
    constructor
    · rw [Nat.cast_succ,contDiffOn_succ_iff_fderivWithin hu]
      exact ⟨fun x hx => (limit x hx).1.differentiableWithinAt,by simp,hd.congr eq⟩
    intro z hz j hj
    cases j with
    | zero => exact within_zero f (limit z hz).2.1 s
    | succ j =>
      have conv := ((continuousMultilinearCurryRightEquiv' ℝ j X E).symm.continuous.tendsto _).comp
        (paid z hz j (by omega))
      rw [iteratedFDerivWithin_succ_eq_comp_right hu hz,Function.comp_apply,
        iteratedFDerivWithin_congr eq hz j]
      exact conv.congr' (Eventually.of_forall fun i =>
        (iteratedFDerivWithin_succ_eq_comp_right (f := f i) hu hz).symm)

theorem within_limit (n : ℕ) (f : ℕ → X → E)
    (hs : Convex ℝ s) (hu : UniqueDiffOn ℝ s) (hc : 0 ≤ C)
    (h : ∀ i, ContDiffOn ℝ (↑(n+1) : WithTop ℕ∞) (f i) s)
    (b : ∀ i z, z ∈ s → ∀ j, j ≤ n+1 → ‖iteratedFDerivWithin ℝ j (f i) s z‖ ≤ C) :
    ContDiffOn ℝ (↑n : WithTop ℕ∞) (value f) s ∧
    ∀ z ∈ s, ∀ j, j ≤ n →
      Tendsto (fun i => iteratedFDerivWithin ℝ j (f i) s z)
        along (𝓝 (iteratedFDerivWithin ℝ j (value f) s z)) := by
  exact within_limit_dense n f hs hu (Subset.refl s) subset_closure hs hu hc
    (fun i => (h i).of_le (by simp)) (fun i z hz j hj => b i z hz j (by omega)) h b

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.within_limit

#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.within_limit_dense
