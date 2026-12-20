import AxialDilation
import AxialIntegral
import AxialCompact

/-!
# Strong convergence after a longitudinal dilation

Fix a compact set K. All its dilates lie in a single compact set H.
We first replace the varying field by one fixed continuous approximant
which is close to the limit on both sets. The change of variables bounds
the cost of this replacement by the error on H. Only the fixed continuous
approximant needs to be compared with its own dilation on K.
-/
namespace Cusp.Cartesian
open Strip Set Filter MeasureTheory
open scoped Topology

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E]

theorem axial_pair {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a b c : X → E} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) (hc : MemLp c 2 μ) :
    (∫ x, ‖a x - c x‖^2 ∂μ) ≤
      2 * (∫ x, ‖a x - b x‖^2 ∂μ) + 2 * (∫ x, ‖b x - c x‖^2 ∂μ) := by
  have finite {p q : X → E} (hp : MemLp p 2 μ) (hq : MemLp q 2 μ) :
      Integrable (fun x => ‖p x - q x‖^2) μ :=
    (hp.sub hq).integrable_norm_pow (by decide : (2:ℕ) ≠ 0)
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_add ((finite ha hb).const_mul 2) ((finite hb hc).const_mul 2)]
  refine integral_mono (finite ha hc)
    (((finite ha hb).const_mul 2).add ((finite hb hc).const_mul 2)) ?_
  intro x
  have tri : ‖a x - c x‖ ≤ ‖a x - b x‖ + ‖b x - c x‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (a x - b x) (b x - c x)
  change ‖a x - c x‖^2 ≤ 2 * ‖a x - b x‖^2 + 2 * ‖b x - c x‖^2
  linarith only [pow_le_pow_left₀ (norm_nonneg _) tri 2,
    sq_nonneg (‖a x - b x‖ - ‖b x - c x‖)]

theorem axial_limit (P : ℝ) (c : ℕ → ℝ) (hc : ∀ i, 1 ≤ c i) (lim : Tendsto c atTop (𝓝 1))
    (u : ℕ → Point n → E) (smooth : ∀ i, Continuous (u i)) (g : Point n → E)
    (hg : ∀ K : Set (Point n), IsCompact K → MemLp g 2 (volume.restrict K))
    (conv : ∀ K : Set (Point n), IsCompact K →
      Tendsto (fun i => ∫ x in K, ‖u i x - g x‖^2) atTop (𝓝 0))
    (K : Set (Point n)) (hK : IsCompact K) :
    Tendsto (fun i => ∫ x in K, ‖u i (axial P (c i) x) - g x‖^2) atTop (𝓝 0) := by
  obtain ⟨H,hH,_,sub⟩ := axial_compact_all P c lim K hK
  have finite {S : Set (Point n)} (hs : IsCompact S) {v : Point n → E}
      (hv : Continuous v) : MemLp v 2 (volume.restrict S) := by
    letI : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hs.measure_ne_top
    obtain ⟨B,hB⟩ := hs.exists_bound_of_continuousOn hv.continuousOn
    exact MemLp.of_bound hv.aestronglyMeasurable B
      ((ae_restrict_mem hs.measurableSet).mono hB)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have pos : 0 < ε/16 := by positivity
  have outer := (conv H hH).eventually_lt_const pos
  obtain ⟨j,far,near⟩ := (outer.and ((conv K hK).eventually_lt_const pos)).exists
  have fixed := (axial_fixed P c lim (u j) (smooth j) K hK).eventually_lt_const pos
  filter_upwards [outer,fixed] with i hi middle
  have moved (k) : MemLp (fun x => u k (axial P (c i) x)) 2 (volume.restrict K) :=
    finite hK ((smooth k).comp (axial_smooth n P (c i)).continuous)
  have first := axial_pair (moved i) (moved j) (hg K hK)
  have second := axial_pair (moved j) (finite hK (smooth j)) (hg K hK)
  have change := axial_integral P (c i) (hc i) K H hK hH (sub i)
    (fun x => ‖u i x - u j x‖^2) (((smooth i).sub (smooth j)).norm.pow 2)
    (fun _ => sq_nonneg _)
  have last := axial_pair (finite hH (smooth i)) (hg H hH) (finite hH (smooth j))
  simp only [fun x => norm_sub_rev (g x) (u j x)] at last
  have nonneg : 0 ≤ ∫ x in K, ‖u i (axial P (c i) x) - g x‖^2 :=
    integral_nonneg fun _ => sq_nonneg _
  rw [Real.dist_eq,sub_zero,abs_of_nonneg nonneg]
  linarith only [first,second,change,last,near,far,hi,middle]

end Cusp.Cartesian
