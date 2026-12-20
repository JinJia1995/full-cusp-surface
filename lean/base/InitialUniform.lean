import EarlyJets
import SliceTrace

/-!
# From the initial cell to the full time slice

Along each spatial coordinate line, an exterior point has a neighborhood
which stays outside the support of the initial perturbation. We can thus
differentiate equality of the traces along the line. At the remaining
points we translate both fields to the regular cell before applying the
spatial embedding. The resulting constant is independent of the fields.
-/
namespace Cusp.Reg
open Set Filter Chain Normal SimpleWave Strip StripNorm Weights Entry FromGraph
open scoped Topology ContDiff

variable {D : Type*} {ι κ E : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n k N : ℕ} {e : κ → D} {t a : κ} {L : ℝ} {y : ι → κ}
  {θ l : D →L[ℝ] ℝ} {lo up : Point n} {R P D₀ : ℝ}

theorem initial_exterior (ax : Axes e t a y θ l lo up R)
    {U V : D → E} (su : ContDiff ℝ ∞ U) (sv : ContDiff ℝ ∞ V)
    (same : ∀ x, θ x = 0 → D₀ ≤ |l x-P| → U x = V x)
    (α : List κ) (ht : t ∉ α) (x : D) (hx : θ x = 0) (far : D₀ < |l x-P|) :
    mixed e α U x = mixed e α V x := by
  replace same : ∀ z, θ z = 0 → D₀ < |l z-P| → U z = V z :=
    fun z hz gap => same z hz gap.le
  induction α generalizing U V with
  | nil => exact same x hx far
  | cons i α ih =>
    have hi : i ≠ t := fun eq => ht (List.mem_cons.mpr (Or.inl eq.symm))
    have tail : t ∉ α := fun h => ht (List.mem_cons.mpr (Or.inr h))
    have horizontal : θ (e i) = 0 := by
      rcases ax.dirs i hi with rfl | ⟨j,rfl⟩
      · exact ax.frame.1
      · exact ax.frame.2.2.1 j
    rw [mixed_cons,mixed_cons]
    refine ih (contDiff_iff_contDiffAt.mpr fun _ => dir_smooth e i su.contDiffAt)
      (contDiff_iff_contDiffAt.mpr fun _ => dir_smooth e i sv.contDiffAt) tail ?_
    intro z hz gap
    have local_eq : U ∘ line z (e i) =ᶠ[𝓝 0] V ∘ line z (e i) := by
      have c : ContinuousAt (fun r => |l (line z (e i) r) - P|) 0 :=
        (l.continuous.continuousAt.comp (line_deriv z (e i)).continuousAt).sub_const P |>.abs
      have h : D₀ < |l (line z (e i) 0) - P| := by simpa only [line_zero] using gap
      filter_upwards [c.eventually (lt_mem_nhds h)] with r hr
      exact same _ (by simp [line,map_smul,horizontal,hz]) hr
    have du := along e i (su.contDiffAt (x := z) |>.differentiableAt (by simp))
    have dv := along e i (sv.contDiffAt (x := z) |>.differentiableAt (by simp))
    exact (du.congr_of_eventuallyEq local_eq.symm).unique dv

variable [Fintype ι] [DecidableEq κ] [Fintype κ]
  {ax : Axes e t a y θ l lo up R}
  {pre : Region e t (Axes.origin e t) ax.L E k N L}
  {b : Symbols ι E} {A : E → E →L[ℝ] E} {ν : ℝ}

theorem Geometry.initial_uniform [CompleteSpace E] (geo : Geometry ax pre b A ν)
    (widths : ∀ i, i ≠ ax.k → pre.up i - pre.lo i = up i - lo i)
    (left : pre.lo ax.k < P-D₀) (right : P+D₀ < pre.up ax.k)
    (hN : 2*sob (n+1)+1 + sob (n+1) ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U V : D → E, ContDiff ℝ ∞ U → ContDiff ℝ ∞ V →
      (∀ i, Function.Periodic U (ax.period i)) → (∀ i, Function.Periodic V (ax.period i)) →
      (∀ x, θ x = 0 → D₀ ≤ |l x-P| → U x = V x) → ∀ x, θ x = 0 →
      ∀ α ∈ Cell.spatialWords t (2*sob (n+1)+2), ‖mixed e α U x - mixed e α V x‖ ≤
        C * Real.sqrt (mass e t N pre.lo pre.up (Axes.origin e t) ax.L U V 0) := by
  obtain ⟨C,hC,embed⟩ := low_uniform (E := E) pre.chart.widths ax.L e t pre.dir
    pre.sys.spatial pre.chart.normal hN
  refine ⟨C,hC,?_⟩
  intro U V su sv pu pv same x hx α hα
  obtain ⟨len,space⟩ := Cell.mem_spatialWords.mp hα
  rcases lt_or_ge D₀ |l x-P| with far | near
  · rw [initial_exterior ax su sv same α space x hx far,sub_self,norm_zero]
    exact mul_nonneg hC (Real.sqrt_nonneg _)
  have loc : l x ∈ Icc (pre.lo ax.k) (pre.up ax.k) := by
    obtain ⟨hl,hr⟩ := abs_le.mp near
    constructor <;> linarith only [hl,hr,left,right]
  obtain ⟨u,Δ,eq,perU,perV⟩ := geo.periodic_cell widths pu pv x loc
  rw [hx] at eq
  rw [eq,level_periodic_word perU,level_periodic_word perV]
  exact embed (Axes.origin e t 0) U V su sv α len space u

end Cusp.Reg
