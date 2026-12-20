import GlobalTube
import AuxiliarySolve
import EarlyFaces

/-!
# Local restart on the longitudinal cylinder

The initial mass and the pointwise margin are tested on the finite
comparison cell. Beyond its longitudinal interval the data agree with
the modified reference. The local solution is defined on a slightly
larger time interval and on the full cylinder. Restriction to the cell
gives the Cauchy solution needed for the comparison estimates.
-/
namespace Cusp.Reg
open Set SimpleWave Strip Entry Weights MeasureTheory
open scoped ContDiff

variable {D : Type*} {ι κ E : Type} [DecidableEq κ] [Fintype κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n k N : ℕ} {e : κ → D} {t a : κ} {L : ℝ} {y : ι → κ}
  {θ l : D →L[ℝ] ℝ} {lo up : Point n} {R : ℝ}

/-- The radius and the bound on the cylindrical mass are fixed before
the perturbation. The extension in time may depend on the datum. -/
def NeighborSolve (ax : Axes e t a y θ l lo up R)
    (aux : Region e t (Axes.origin e t) ax.L E k N L)
    (g : D → E) (outer : Set E) (m : Measure (ℝ × Icc lo up)) (base : D → E) : Prop :=
  ∃ η D₀ : ℝ, 0 < η ∧ ∀ f : D → E, ContDiff ℝ ∞ f →
    (∀ i, Function.Periodic f (ax.period i)) →
    (∀ x, θ x = aux.start → l x ∉ Icc (aux.lo ax.k) (aux.up ax.k) → f x = g x) →
    (∀ z ∈ Icc aux.lo aux.up, f (Axes.origin e t aux.start + ax.L z) ∈
      Metric.closedBall (g (Axes.origin e t aux.start + ax.L z)) (aux.gap/2)) →
    mass e t N aux.lo aux.up (Axes.origin e t) ax.L f g aux.start ≤ η^2 →
    ∃ ε : ℝ, 0 < ε ∧ ∃ Y, Tube ax aux (aux.start-ε) (aux.stop+ε) Y ∧
      (∀ x, θ x = aux.start → Y x = f x) ∧
      (∀ s ∈ Icc aux.start aux.stop, ∀ z, Y (ax.cylinder s z) ∈ outer) ∧
      (∀ s ∈ Icc aux.start aux.stop, Integrable (fun z =>
        spatialDensity e t (2*sob (n+1)+1) Y base (ax.cylinder s z)) m) ∧
      ContinuousOn (fun s => ∫ z, spatialDensity e t (2*sob (n+1)+1) Y base
        (ax.cylinder s z) ∂m) (Icc aux.start aux.stop) ∧
      ∀ q ∈ Icc aux.start aux.stop,
        (∫ z, spatialDensity e t (2*sob (n+1)+1) Y base (ax.cylinder q z) ∂m) ≤ D₀

variable [CompleteSpace E] {ax : Axes e t a y θ l lo up R}
  {pre aux : Region e t (Axes.origin e t) ax.L E k N L} {first : MovingRegion pre ax.k}
  {τ : ℝ} {χ : D → ℝ} {outer : Set E} {m : Measure (ℝ × Icc lo up)} {base : D → E}

set_option maxHeartbeats 1800000 in
theorem prepare_cylinder (join : Handoff pre aux first τ χ)
    (widths : ∀ i, i ≠ ax.k → aux.up i - aux.lo i = up i - lo i)
    (p : E) (V Z : D → E)
    (auxRef : aux.Cauchy (modify χ p V) Z) (room : aux.Reference Z)
    (per : Cone.Transverse aux.lo aux.up (Axes.origin e t) ax.L ax.k aux.start aux.stop Z Z)
    (localSolve : NeighborSolve ax aux (modify χ p V) outer m base) :
    ∃ δ D₀ : ℝ, 0 < δ ∧ ∀ U : D → E, Live pre ax.k U V →
      (∀ i, Function.Periodic (modify χ p U) (ax.period i)) →
      (∀ x, θ x = aux.start → l x ∉ Icc (aux.lo ax.k) (aux.up ax.k) →
        modify χ p U x = modify χ p V x) →
      mass e t N pre.lo pre.up (Axes.origin e t) ax.L U V 0 ≤ δ^2 →
      ∃ ε : ℝ, 0 < ε ∧ ∃ Y, Prepared pre aux ax.k χ p U V Y Z ∧
        Tube ax aux (aux.start-ε) (aux.stop+ε) Y ∧
        (∀ x, θ x = aux.start → Y x = modify χ p U x) ∧
        (∀ s ∈ Icc aux.start aux.stop, ∀ z, Y (ax.cylinder s z) ∈ outer) ∧
        (∀ s ∈ Icc aux.start aux.stop, Integrable (fun z =>
          spatialDensity e t (2*sob (n+1)+1) Y base (ax.cylinder s z)) m) ∧
        ContinuousOn (fun s => ∫ z, spatialDensity e t (2*sob (n+1)+1) Y base
          (ax.cylinder s z) ∂m) (Icc aux.start aux.stop) ∧
        ∀ q ∈ Icc aux.start aux.stop,
          (∫ z, spatialDensity e t (2*sob (n+1)+1) Y base (ax.cylinder q z) ∂m) ≤ D₀ := by
  obtain ⟨η,D₀,hη,solve⟩ := localSolve
  obtain ⟨B,hB,embed⟩ := low_uniform (E := E) aux.chart.widths ax.L e t aux.dir
    aux.sys.spatial aux.chart.normal aux.order
  let ρ := min η ((aux.gap/2)/(1+B))
  have hρ : 0 < ρ := lt_min hη (div_pos (half_pos aux.pos) (by positivity))
  have size : B*ρ ≤ aux.gap/2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 1+B)).mp
      (show ρ ≤ (aux.gap/2)/(1+B) from min_le_right _ _)
    rw [mul_comm B]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hρ.le).trans h
  obtain ⟨δ,hδ,step⟩ := transfer_bounds join hρ
  refine ⟨δ,D₀,hδ,?_⟩
  intro U live hper outside init
  let f := modify χ p U
  let g := modify χ p V
  have hf : ContDiff ℝ ∞ f := modify_smooth p join.smooth live.regular.hu
  have hg : ContDiff ℝ ∞ g := modify_smooth p join.smooth live.regular.hv
  have small := (step 1 zero_le_one le_rfl U V f g live hf hg
    (fun z _ => modify_sub χ p U V _) (by rwa [one_mul])).2
  rw [one_mul] at small
  have rt : Real.sqrt (mass e t N aux.lo aux.up (Axes.origin e t) ax.L f g aux.start) ≤ ρ :=
    (Real.sqrt_le_sqrt small).trans_eq (Real.sqrt_sq hρ.le)
  have state (z) (hz : z ∈ Icc aux.lo aux.up) :
      f (Axes.origin e t aux.start + ax.L z) ∈
        Metric.closedBall (g (Axes.origin e t aux.start + ax.L z)) (aux.gap/2) := by
    rw [Metric.mem_closedBall,dist_eq_norm]
    have val := embed (Axes.origin e t aux.start) f g hf hg [] (by simp) (by simp) ⟨z,hz⟩
    exact val.trans ((mul_le_mul_of_nonneg_left rt hB).trans size)
  obtain ⟨ε,hε,Y,tube,trace,range,finite,cont,bound⟩ := solve f hf hper outside state
    (small.trans (pow_le_pow_left₀ hρ.le (min_le_left _ _) 2))
  have sol : aux.Cauchy f Y := by
    refine ⟨tube.smooth,?_,?_⟩
    · intro s hs z
      apply (tube.phys _ ?_).2
      have clock : θ (liftCell aux.lo aux.up (Axes.origin e t) ax.L s z) = s := by
        simp [liftCell,Axes.origin,ax.time,ax.horizontal]
      rw [clock]
      exact ⟨(sub_le_self _ hε.le).trans hs.1,hs.2.trans (le_add_of_nonneg_right hε.le)⟩
    · intro z _
      exact trace _ (by simp [Axes.origin,ax.time,ax.horizontal])
  have sides := transverse_of_period ax aux.lo aux.up aux.start aux.stop widths tube.per tube.per
  refine ⟨ε,hε,Y,⟨live,⟨sol,auxRef,room⟩,?_⟩,tube,trace,range,finite,cont,bound⟩
  intro s hs i hi z w hw
  exact ⟨(sides s hs i hi z w hw).1,(per s hs i hi z w hw).1⟩

end Cusp.Reg
