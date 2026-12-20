import InitialUniform
import SliceTrace
import JetLimit
import CylinderMass

/-!
# Completion of the initial data on the cylinder

The initial cell controls all spatial words needed for the lower-order
slice norm, including the empty word. Their differences vanish outside
a fixed compact cylinder. Its measure is finite, so a uniform bound on
the words gives a bound on the integral. The estimate for the empty
word also gives convergence at every point of the initial slice.
-/
namespace Cusp.Reg
open Set Filter Chain Normal SimpleWave Strip StripNorm Entry Weights MeasureTheory
open scoped ContDiff Topology

variable {D : Type*} {ι κ E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [Fintype ι] [Fintype κ] [DecidableEq κ]
  {n k N : ℕ} {e : κ → D} {t a : κ} {L : ℝ} {y : ι → κ}
  {θ l : D →L[ℝ] ℝ} {lo up : Point n} {R : ℝ}
  {b : Symbols ι E} {A : E → E →L[ℝ] E}
  {ax : Axes e t a y θ l lo up R}
  {pre : Region e t (Axes.origin e t) ax.L E k N L}
  {ν P D₀ : ℝ} {fᵢ : ℕ → D → E} {g : D → E}

theorem Geometry.initial_completion (geo : Geometry ax pre b A ν)
    (widths : ∀ i, i ≠ ax.k → pre.up i - pre.lo i = up i - lo i)
    (left : pre.lo ax.k < P-D₀) (right : P+D₀ < pre.up ax.k)
    (hN : 2*sob (n+1)+1 + sob (n+1) ≤ N)
    (m : Measure (ℝ × Icc lo up)) [IsLocallyFiniteMeasure m]
    (smooth : ∀ i, ContDiff ℝ ∞ (fᵢ i))
    (periodic : ∀ i j, Function.Periodic (fᵢ i) (ax.period j))
    (outside : ∀ i x, θ x = 0 → D₀ ≤ |l x-P| → fᵢ i x = g x)
    (initial : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ i ≥ k, ∀ j ≥ k,
      mass e t N pre.lo pre.up (Axes.origin e t) ax.L (fᵢ i) (fᵢ j) 0 ≤ ε) :
    SliceCauchy ax m fᵢ 0 ∧
    ∀ x, θ x = 0 → Tendsto (fun i => fᵢ i x) atTop (𝓝 (limitField fᵢ x)) := by
  obtain ⟨C,hC,estimate⟩ := geo.initial_uniform widths left right hN
  let W := Cell.spatialWords t (2*sob (n+1)+2)
  have same (i j : ℕ) (x : D) (hx : θ x = 0) (far : D₀ ≤ |l x-P|) :
      fᵢ i x = fᵢ j x := (outside i x hx far).trans (outside j x hx far).symm
  have tail (δ : ℝ) (hδ : 0 < δ) : ∃ k : ℕ, ∀ i ≥ k, ∀ j ≥ k, ∀ x, θ x = 0 →
      ∀ α ∈ W, ‖mixed e α (fᵢ i) x - mixed e α (fᵢ j) x‖ ≤ δ := by
    have pos : 0 < C+1 := by positivity
    obtain ⟨k,small⟩ := initial ((δ/(C+1))^2) (by positivity)
    refine ⟨k,?_⟩
    intro i hi j hj x hx α hα
    refine (estimate _ _ (smooth i) (smooth j) (periodic i) (periodic j)
      (same i j) x hx α hα).trans ?_
    have root := Real.sqrt_le_sqrt (small i hi j hj)
    rw [Real.sqrt_sq (by positivity : 0 ≤ δ/(C+1))] at root
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (Real.sqrt_nonneg _)).trans ((le_div_iff₀' pos).mp root)
  constructor
  · intro ε hε
    let S := Metric.closedBall P D₀ ×ˢ (univ : Set (Icc lo up))
    have compact : IsCompact S := (isCompact_closedBall _ _).prod isCompact_univ
    have meas := compact.measurableSet
    let A := m.real S * (W.card : ℝ)
    have hA : 0 ≤ A := mul_nonneg measureReal_nonneg (Nat.cast_nonneg _)
    have pos : 0 < A+1 := by positivity
    let δ := Real.sqrt (ε/(A+1))
    have hδ : 0 < δ := Real.sqrt_pos.mpr (div_pos hε pos)
    have small : A * δ^2 ≤ ε := by
      rw [show δ^2 = ε/(A+1) from Real.sq_sqrt (div_pos hε pos).le,
        ← mul_div_assoc]
      exact (div_le_iff₀ pos).mpr (by nlinarith)
    obtain ⟨k,close⟩ := tail δ hδ
    refine ⟨k,?_⟩
    intro i hi j hj
    let B := (W.card : ℝ) * δ^2
    let F := fun z => spatialDensity e t (2*sob (n+1)+1) (fᵢ i) (fᵢ j) (ax.cylinder 0 z)
    have control : Integrable (S.indicator (fun _ => B)) m :=
      (integrable_indicator_iff meas).mpr (integrableOn_const.mpr (Or.inr compact.measure_lt_top))
    have major (z : ℝ × Icc lo up) : F z ≤ S.indicator (fun _ => B) z := by
      obtain ⟨time,posn⟩ := ax.cylinder_coord 0 z
      by_cases hz : z ∈ S
      · rw [indicator_of_mem hz, show B = ∑ _α ∈ W, δ^2 by rw [Finset.sum_const,nsmul_eq_mul]]
        exact Finset.sum_le_sum fun α hα => pow_le_pow_left₀ (norm_nonneg _)
          (close i hi j hj _ time α hα) 2
      · have far : D₀ < |l (ax.cylinder 0 z)-P| := by
          rw [posn,← Real.dist_eq]
          exact lt_of_not_ge fun h => hz ⟨Metric.mem_closedBall.mpr h,mem_univ _⟩
        rw [indicator_of_not_mem hz]
        refine (Finset.sum_eq_zero ?_).le
        intro α hα
        have eq := initial_exterior ax (smooth i) (smooth j) (same i j) α
          (Cell.mem_spatialWords.mp hα).2 _ time far
        simp [eq]
    have cont : Continuous F :=
      (density_continuous _ _ _ _ _ (smooth i) (smooth j)).comp
        (ax.cylinder_continuous.comp (continuous_const.prodMk continuous_id))
    have finite : Integrable F m := by
      refine control.mono' cont.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
      rw [Real.norm_of_nonneg (show 0 ≤ F z from spatialDensity_nonneg _ _ _ _ _ _)]
      exact major z
    refine ⟨finite,(integral_mono finite control major).trans ?_⟩
    rw [integral_indicator meas,setIntegral_const,smul_eq_mul,← mul_assoc]
    exact small
  · intro x hx
    have seq : CauchySeq (fun i => fᵢ i x) := by
      refine Metric.cauchySeq_iff.mpr ?_
      intro ε hε
      obtain ⟨k,close⟩ := tail (ε/2) (half_pos hε)
      refine ⟨k,?_⟩
      intro i hi j hj
      rw [dist_eq_norm]
      exact (close i hi j hj x hx [] (Cell.mem_spatialWords.mpr ⟨Nat.zero_le _,by simp⟩)).trans_lt
        (half_lt_self hε)
    obtain ⟨u,hu⟩ := cauchySeq_tendsto_of_complete seq
    rwa [limitField,hu.limUnder_eq]

end Cusp.Reg
