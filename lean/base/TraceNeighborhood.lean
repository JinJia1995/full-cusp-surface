import InitialCompletion
import EarlyBackground

/-!
# A uniform neighborhood for data on any time slice

Two traces agree off a fixed longitudinal interval. All their spatial
derivatives agree there as well, since a short spatial line segment
stays in the exterior. Inside the interval, periodicity reduces the
pointwise estimate to the finite cell. The number of spatial words and
the measure of the compact cylinder determine how small to make this
estimate so that the integral of the density is at most one. None of
these constants depends on the time or on the particular traces.
-/
namespace Cusp.Reg
open Set Filter Chain Normal SimpleWave Strip StripNorm Entry FromGraph Weights MeasureTheory
open scoped ContDiff Topology

variable {D : Type*} {ι κ E : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n k N : ℕ} {e : κ → D} {t a : κ} {L : ℝ} {y : ι → κ}
  {θ l : D →L[ℝ] ℝ} {lo up : Point n} {R : ℝ}

theorem trace_exterior (ax : Axes e t a y θ l lo up R)
    {g V : D → E} {s u v : ℝ} (sg : ContDiff ℝ ∞ g) (sv : ContDiff ℝ ∞ V)
    (same : ∀ x, θ x = s → l x ∉ Icc u v → g x = V x)
    (α : List κ) (ht : t ∉ α) (x : D) (hx : θ x = s) (far : l x ∉ Icc u v) :
    mixed e α g x = mixed e α V x := by
  induction α generalizing g V with
  | nil => exact same x hx far
  | cons i α ih =>
    have hi : i ≠ t := fun eq => ht (List.mem_cons.mpr (Or.inl eq.symm))
    have tail : t ∉ α := fun h => ht (List.mem_cons.mpr (Or.inr h))
    have horizontal : θ (e i) = 0 := by
      rcases ax.dirs i hi with rfl | ⟨j,rfl⟩
      · exact ax.frame.1
      · exact ax.frame.2.2.1 j
    rw [mixed_cons,mixed_cons]
    refine ih (contDiff_iff_contDiffAt.mpr fun _ => dir_smooth e i sg.contDiffAt)
      (contDiff_iff_contDiffAt.mpr fun _ => dir_smooth e i sv.contDiffAt) ?_ tail
    intro z hz outside
    have eq : g ∘ line z (e i) =ᶠ[𝓝 0] V ∘ line z (e i) := by
      have cont : ContinuousAt (fun r => l (line z (e i) r)) 0 :=
        l.continuous.continuousAt.comp (line_deriv z (e i)).continuousAt
      have out : l (line z (e i) 0) ∈ (Icc u v)ᶜ := by rw [line_zero]; exact outside
      filter_upwards [cont.eventually (isClosed_Icc.isOpen_compl.mem_nhds out)] with r hr
      exact same _ (by simp [line,map_smul,horizontal,hz]) hr
    have dg := along e i (sg.contDiffAt (x := z) |>.differentiableAt (by simp))
    have dv := along e i (sv.contDiffAt (x := z) |>.differentiableAt (by simp))
    exact (dg.congr_of_eventuallyEq eq.symm).unique dv

variable [Fintype ι] [Fintype κ] [DecidableEq κ] [CompleteSpace E]
  {ax : Axes e t a y θ l lo up R}
  {pre : Region e t (Axes.origin e t) ax.L E k N L}
  {b : Symbols ι E} {A : E → E →L[ℝ] E} {ν δ : ℝ}

theorem Geometry.trace_neighborhood (geo : Geometry ax pre b A ν)
    (widths : ∀ i, i ≠ ax.k → pre.up i - pre.lo i = up i - lo i)
    (hN : 2*sob (n+1)+1 + sob (n+1) ≤ N)
    (m : Measure (ℝ × Icc lo up)) [IsLocallyFiniteMeasure m] (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ (s : ℝ) (g V : D → E),
      ContDiff ℝ ∞ g → ContDiff ℝ ∞ V →
      (∀ i, Function.Periodic g (ax.period i)) → (∀ i, Function.Periodic V (ax.period i)) →
      (∀ x, θ x = s → l x ∉ Icc (pre.lo ax.k) (pre.up ax.k) → g x = V x) →
      mass e t N pre.lo pre.up (Axes.origin e t) ax.L g V s ≤ η^2 →
      (∀ x, θ x = s → ‖g x - V x‖ ≤ δ) ∧
      Integrable (fun z => spatialDensity e t (2*sob (n+1)+1) g V (ax.cylinder s z)) m ∧
      (∫ z, spatialDensity e t (2*sob (n+1)+1) g V (ax.cylinder s z) ∂m) ≤ 1 := by
  obtain ⟨C,hC,embed⟩ := low_uniform (E := E) pre.chart.widths ax.L e t pre.dir
    pre.sys.spatial pre.chart.normal hN
  let S := Icc (pre.lo ax.k) (pre.up ax.k) ×ˢ (univ : Set (Icc lo up))
  have compact : IsCompact S := isCompact_Icc.prod isCompact_univ
  let W := Cell.spatialWords t (2*sob (n+1)+2)
  let K := m.real S * (W.card : ℝ)
  have hK : 0 ≤ K := mul_nonneg measureReal_nonneg (Nat.cast_nonneg _)
  have pos : 0 < K+1 := by positivity
  let r := Real.sqrt (1/(K+1))
  have hr : 0 < r := Real.sqrt_pos.mpr (div_pos zero_lt_one pos)
  have small : K * r^2 ≤ 1 := by
    rw [show r^2 = 1/(K+1) from Real.sq_sqrt (div_pos zero_lt_one pos).le,
      ← mul_div_assoc]
    exact (div_le_iff₀ pos).mpr (by linarith)
  let η := min δ r / (C+1)
  have hη : 0 < η := div_pos (lt_min hδ hr) (by positivity)
  have budget : C * η ≤ min δ r := by
    refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hη.le).trans ?_
    exact (le_div_iff₀' (by positivity : 0 < C+1)).mp le_rfl
  refine ⟨η,hη,?_⟩
  intro s g V sg sv pg pv same close
  have root := (Real.sqrt_le_sqrt close).trans_eq (Real.sqrt_sq hη.le)
  have words (x : D) (hx : θ x = s) (α : List κ) (hα : α ∈ W) :
      ‖mixed e α g x - mixed e α V x‖ ≤ min δ r := by
    obtain ⟨len,space⟩ := Cell.mem_spatialWords.mp hα
    by_cases inside : l x ∈ Icc (pre.lo ax.k) (pre.up ax.k)
    · obtain ⟨z,Δ,eq,perg,perV⟩ := geo.periodic_cell widths pg pv x inside
      rw [hx] at eq
      rw [eq,level_periodic_word perg,level_periodic_word perV]
      exact (embed (Axes.origin e t s) g V sg sv α len space z).trans
        ((mul_le_mul_of_nonneg_left root hC).trans budget)
    · rw [trace_exterior ax sg sv same α space x hx inside,sub_self,norm_zero]
      exact (lt_min hδ hr).le
  refine ⟨fun x hx => (words x hx [] (Cell.mem_spatialWords.mpr
    ⟨Nat.zero_le _,by simp⟩)).trans (min_le_left _ _),?_⟩
  let B := (W.card : ℝ) * r^2
  let F := fun z => spatialDensity e t (2*sob (n+1)+1) g V (ax.cylinder s z)
  have meas := compact.measurableSet
  have control : Integrable (S.indicator (fun _ => B)) m :=
    (integrable_indicator_iff meas).mpr (integrableOn_const.mpr (Or.inr compact.measure_lt_top))
  have major (z : ℝ × Icc lo up) : F z ≤ S.indicator (fun _ => B) z := by
    obtain ⟨time,posn⟩ := ax.cylinder_coord s z
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz, show B = ∑ _α ∈ W, r^2 by rw [Finset.sum_const,nsmul_eq_mul]]
      exact Finset.sum_le_sum fun α hα => pow_le_pow_left₀ (norm_nonneg _)
        ((words _ time α hα).trans (min_le_right _ _)) 2
    · have far : l (ax.cylinder s z) ∉ Icc (pre.lo ax.k) (pre.up ax.k) := by
        rw [posn]
        exact fun h => hz ⟨h,mem_univ _⟩
      rw [indicator_of_not_mem hz]
      refine (Finset.sum_eq_zero ?_).le
      intro α hα
      have eq := trace_exterior ax sg sv same α (Cell.mem_spatialWords.mp hα).2 _ time far
      simp [eq]
  have cont : Continuous F :=
    (density_continuous _ _ _ _ _ sg sv).comp
      (ax.cylinder_continuous.comp (continuous_const.prodMk continuous_id))
  have finite : Integrable F m := by
    refine control.mono' cont.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ F z from spatialDensity_nonneg _ _ _ _ _ _)]
    exact major z
  refine ⟨finite,(integral_mono finite control major).trans ?_⟩
  rw [integral_indicator meas,setIntegral_const,smul_eq_mul,← mul_assoc]
  exact small

end Cusp.Reg
