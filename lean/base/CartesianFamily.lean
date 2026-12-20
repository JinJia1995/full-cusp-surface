import CartesianScale
import Embedding

/-!
# Initial energy of a differentiable family of perturbations

For each spatial word, differentiating at a fixed parameter amounts to
applying the joint derivative to a vector with zero parameter component.
Collect the words in a finite product. On a compact cell, the first
derivative of this product is uniformly bounded for all sufficiently
small parameters. The mean value estimate then controls each summand
of the initial energy by a constant times the squared parameter.
-/
namespace Cusp.Cartesian
open Set Filter Chain Strip SimpleWave MeasureTheory Entry
open scoped ContDiff Topology
noncomputable section

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem mixed_family (F : ℝ → Space n → E) (x : Space n)
    (smooth : ContDiffAt ℝ ∞ (Function.uncurry F) (0,x)) (α : List (Index n)) :
    ContDiffAt ℝ ∞ (fun z : ℝ × Space n => mixed e α (F z.1) z.2) (0,x) := by
  induction α using List.reverseRecOn with
  | nil => exact smooth
  | append_singleton α i ih =>
    let H := fun z : ℝ × Space n => mixed e α (F z.1) z.2
    have reg : ContDiffAt ℝ 1 H (0,x) := ih.of_le (by simp)
    have dH : ContDiffAt ℝ ∞ (fun z => fderiv ℝ H z (0,e i)) (0,x) :=
      (ih.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    apply dH.congr_of_eventuallyEq
    filter_upwards [reg.eventually (by simp)] with z hz
    have fixed := (hasFDerivAt_const (𝕜 := ℝ) z.1 z.2).prodMk (hasFDerivAt_id z.2)
    have deriv := (hz.differentiableAt le_rfl).hasFDerivAt.comp z.2 fixed
    rw [Embedding.mixed_append]
    exact DFunLike.congr_fun deriv.fderiv (e i)

/-- The neighborhood used in the mean value estimate need only have
one continuous derivative. Its parameter radius is uniform on K. -/
theorem compact_family_bound (H : ℝ × Space n → E) (K : Set (Space n)) (hK : IsCompact K)
    (smooth : ∀ x ∈ K, ContDiffAt ℝ 1 H (0,x)) :
    ∃ L r₀ : ℝ, 0 < L ∧ 0 < r₀ ∧ ∀ r : ℝ, |r| ≤ r₀ → ∀ x ∈ K,
      ContinuousAt H (r,x) ∧ ‖H (r,x)-H (0,x)‖ ≤ L*|r| := by
  let W := {z | ContDiffAt ℝ 1 H z}
  have ho : IsOpen W := isOpen_iff_mem_nhds.mpr fun _ h =>
    (show ContDiffAt ℝ 1 H _ from h).eventually (by simp)
  have sub : {(0 : ℝ)} ×ˢ K ⊆ W := by
    rintro ⟨r,x⟩ ⟨hr,hx⟩
    change r = 0 at hr
    subst r
    exact smooth x hx
  obtain ⟨u,v,hu,_,zero,cover,tube⟩ := generalized_tube_lemma isCompact_singleton hK ho sub
  obtain ⟨r₀,hr₀,ball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hu.mem_nhds (zero (mem_singleton (0 : ℝ))))
  let I := Metric.closedBall (0 : ℝ) r₀
  have reg (z) (hz : z ∈ I ×ˢ K) : ContDiffAt ℝ 1 H z :=
    tube ⟨ball hz.1,cover hz.2⟩
  have cont : ContinuousOn (fderiv ℝ H) (I ×ˢ K) := fun z hz =>
    ((reg z hz).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨B,hB⟩ := ((isCompact_closedBall (0 : ℝ) r₀).prod hK).exists_bound_of_continuousOn cont
  refine ⟨max 1 B,r₀,zero_lt_one.trans_le (le_max_left _ _),hr₀,?_⟩
  intro r hr x hx
  have mem : r ∈ I := by simpa only [I,Metric.mem_closedBall,Real.dist_eq,sub_zero] using hr
  refine ⟨(reg _ ⟨mem,hx⟩).continuousAt,?_⟩
  have incl : I ×ˢ {x} ⊆ I ×ˢ K := Set.prod_mono Subset.rfl (singleton_subset_iff.mpr hx)
  have bound := ((convex_closedBall (0 : ℝ) r₀).prod (convex_singleton x)).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (reg z (incl hz)).differentiableAt le_rfl)
    (fun z hz => (hB z (incl hz)).trans (le_max_right 1 B))
    (x := (0,x)) (y := (r,x)) ⟨Metric.mem_closedBall_self hr₀.le,rfl⟩ ⟨mem,rfl⟩
  simpa only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_zero,sub_self,norm_zero,
    Real.norm_eq_abs,max_eq_left (abs_nonneg r)] using bound

theorem family_mass (N : ℕ) (a b : Point n) (F : ℝ → Space n → E)
    (smooth : ∀ x : Space n, ContDiffAt ℝ ∞ (Function.uncurry F) (0,x)) :
    ∃ L r₀ : ℝ, 0 < L ∧ 0 < r₀ ∧ ∀ r : ℝ, |r| ≤ r₀ →
      Reg.mass e none N a b (Axes.origin e none) (spatial n) (F r) (F 0) 0 ≤ (L*|r|)^2 := by
  let S := Cell.spatialWords (none : Index n) (N+1)
  let H := fun (z : ℝ × Space n) (α : S) => mixed e α.val (F z.1) z.2
  let X := Reg.liftCell a b (Axes.origin e none) (spatial n) 0
  have chart : Continuous X := continuous_const.add ((spatial n).continuous.comp continuous_subtype_val)
  have regular (x : Space n) (_ : x ∈ range X) : ContDiffAt ℝ 1 H (0,x) :=
    contDiffAt_pi.mpr fun α => (mixed_family F x (smooth x) α.val).of_le (by simp)
  obtain ⟨B,r₀,_,hr₀,estimate⟩ := compact_family_bound H _ (isCompact_range chart) regular
  have cont (s : ℝ) (hs : |s| ≤ r₀) : Continuous (fun z => H (s,X z)) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact (estimate s hs _ (mem_range_self z)).1.comp (x := z)
      (continuous_const.prodMk chart).continuousAt
  let μ := Cell.cellVolume a b
  let A := μ.real univ * (S.card : ℝ) * B^2
  let L := max 1 (Real.sqrt A)
  have scale : A ≤ L^2 := (Real.sqrt_le_iff.mp (le_max_right 1 (Real.sqrt A))).2
  refine ⟨L,r₀,zero_lt_one.trans_le (le_max_left _ _),hr₀,?_⟩
  intro r hr
  let d := fun z => spatialDensity e none N (F r) (F 0) (X z)
  have continuous : Continuous d := by
    unfold d spatialDensity
    apply continuous_finset_sum
    intro α hα
    let i : S := ⟨α,hα⟩
    have diff := (cont r hr).sub (cont 0 (by simpa using hr₀.le))
    exact ((continuous_apply i).comp diff).norm.pow 2
  have integ : Integrable d μ :=
    continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace d)
  have bound (z : Icc a b) : d z ≤ (S.card : ℝ)*(B*|r|)^2 := by
    rw [← nsmul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro α hα
    have diff := (estimate r hr _ (mem_range_self z)).2
    have le := (norm_le_pi_norm (H (r,X z)-H (0,X z)) (⟨α,hα⟩ : S)).trans diff
    exact pow_le_pow_left₀ (norm_nonneg _) le 2
  calc
    _ ≤ ∫ _z, (S.card : ℝ)*(B*|r|)^2 ∂μ := integral_mono integ (integrable_const _) bound
    _ = A*|r|^2 := by rw [integral_const,smul_eq_mul,mul_pow]; unfold A; ring
    _ ≤ L^2*|r|^2 := mul_le_mul_of_nonneg_right scale (sq_nonneg _)
    _ = (L*|r|)^2 := (mul_pow _ _ 2).symm

end
end Cusp.Cartesian
