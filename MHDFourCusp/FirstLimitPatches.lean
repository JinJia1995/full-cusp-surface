import MHDFourCusp.FirstLimitCore

/-!
# Passing the horizontal time uniformly away from first contact

The closed state ball and six derivatives are controlled on a physical
neighborhood, for a tail of the very same sequence. The ledge height is
chosen before the point. The neighborhood and the tail may depend on it.
-/
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 9900
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Development Greatest)
open FullCover (Angles)
open FullAtlas (event event_coordinates)
open PressureRows (Chart label)
open CartesianEnergy (perturbedProblem Ball)
open CartesianEnergy.ReferenceComparison (uniform_restart)
open Cartesian (time spaceProj)
open Cauchy.FirstLimit (gap reach reach_pos ledge)
open Collar (fixedEigen)
open scoped ContDiff

theorem Budget.core_patches (w : Budget) (i : Family) {k : ℝ} (hk : 0 < k) (M : ℝ)
    {c₀ : ℝ} (ball : Ball c₀) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {ξ : ℕ → PressureEnergy.Space → State}
        {d : ∀ j, Development (perturbedProblem ε (ξ j))}
        {t₀ x₀ t : ℝ} {T X : Angles → ℝ}
        {S : ℕ → Angles → ℝ} {Y : ℕ → Angles → Point} {f : Filter ℕ},
      let R := coreWidth i k w.Δ*ε^6
      0 < t₀ → t₀ < t → (∀ j, Greatest (d j)) → (∀ y, t ≤ T y) → (∀ y, |X y-x₀| ≤ R/4) →
      (∀ j, ∃ (q₀ : Chart) (l b : Strip.Point 2) (r κ c A : ℝ),
        0 < r ∧ l 0 = -r ∧ b 0 = r ∧
        (∀ z : Fin 2, l z.succ = 0) ∧ (∀ z : Fin 2, b z.succ = 2*Real.pi) ∧
        Source (d j) q₀ t₀ ε c k A l b ∧ q₀.e = (fixedEigen i).scaled ε ∧
        (∀ y : Icc l b, dist (q₀.args (atLabel t₀ y)) (MHD.rest,0) ≤ M*ε) ∧
        Nonempty (CenteredPencil (d j) q₀ t₀ i ε κ w l b (S j) (Y j)) ∧
        (∀ y z, |label (Y j y)-label (Y j z)| ≤ ‖y-z‖) ∧
        (∀ y z, |S j y-S j z| ≤ ‖y-z‖)) →
      (∀ y, Tendsto (fun j => t₀+S j y) f (𝓝 (T y))) →
      (∀ y, Tendsto (fun j => label (Y j y)) f (𝓝 (X y))) →
      ∀ δ > (0:ℝ), ∃ a > (0:ℝ), a < ε^50 ∧ ∀ p : Point,
        |Cartesian.longitudinal 2 p-x₀| < R/4 →
        t₀ < time 2 p →
        time 2 p < ledge T X t δ a (Cartesian.longitudinal 2 p) (FullAtlas.transverse p) →
        ∃ ρ > (0:ℝ), ∃ H ≥ (0:ℝ), ∀ᶠ j in f, ∀ z ∈ Metric.ball p ρ,
          z ∈ (d j).dom ∧ ContDiffAt ℝ ∞ (d j).sol z ∧
          (d j).sol z ∈ Metric.closedBall MHD.rest c₀ ∧
          ∀ α : Word, α.length ≤ 6 → ‖jet α (d j).sol z‖ ≤ H := by
  have room : ∀ᶠ ε in 𝓝 (0:ℝ), (1+|M|)*ε < c₀ :=
    (show ContinuousAt (fun e : ℝ => (1+|M|)*e) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using ball.pos)
  filter_upwards [w.core_disks i hk M ball,uniform_restart (show 0 < 1+|M| by positivity) ball,
    room.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with
    ε disks solve small he ξ d t₀ x₀ t T X S Y f R start ht great first close pencils times positions δ hδ
  change 0 < ε at he
  have hR : 0 < R := mul_pos (coreWidth_pos i hk w.hΔ) (pow_pos he 6)
  have all := disks start first close pencils times positions
  obtain ⟨H,hH,old⟩ := all δ hδ
  let r := min (reach R δ) (min (t-t₀) (ε^50))
  have hr : 0 < r := lt_min (reach_pos hR hδ) (lt_min (sub_pos.mpr ht) (pow_pos he 50))
  obtain ⟨a,σ,A,ha,ar,hσ,hA,restart⟩ := solve H hH r hr
  obtain ⟨_,atime,cut⟩ := show a < reach R δ ∧ a < t-t₀ ∧ a < ε^50 by
    simpa only [r,lt_min_iff] using ar
  refine ⟨a,ha,cut,?_⟩
  intro p core lower upper
  let x := spaceProj 2 p
  have nb (s u r : ℝ) (hs : s < time 2 p) (hu : time 2 p < u) (hr : 0 < r) :
      ∃ ρ > (0:ℝ), ∀ z ∈ Metric.ball p ρ,
        time 2 z ∈ Ioo s u ∧ ‖spaceProj 2 z-x‖ < r := by
    have near : ∀ᶠ z in 𝓝 p, time 2 z ∈ Ioo s u ∧ ‖spaceProj 2 z-x‖ < r :=
      ((time 2).continuous.continuousAt.eventually (Ioo_mem_nhds hs hu)).and
        (((spaceProj 2).continuous.continuousAt.sub continuousAt_const).norm.eventually
          (gt_mem_nhds (show ‖spaceProj 2 p-x‖ < r by simpa only [x,sub_self,norm_zero] using hr)))
    obtain ⟨ρ,hρ,near⟩ := Metric.mem_nhds_iff.mp near
    exact ⟨ρ,hρ,fun _ hz => near hz⟩
  rcases lt_or_ge (time 2 p) t with before|late
  · let D := (t-time 2 p)/4
    have hD : 0 < D := div_pos (sub_pos.mpr before) (by norm_num)
    obtain ⟨B,hB,bound⟩ := all D hD
    have sep : D ≤ gap T X (t-D) (Cartesian.longitudinal 2 p) (FullAtlas.transverse p) := by
      unfold gap
      exact le_add_of_le_of_nonneg (by linarith only [first (FullAtlas.transverse p)]) (abs_nonneg _)
    have earlier := bound (t-D) (sub_le_self _ hD.le) D hD p core sep
    have high : time 2 p < t-D-D := by dsimp [D]; linarith only [before]
    obtain ⟨ρ,hρ,near⟩ := nb _ _ _ lower high (reach_pos hR hD)
    refine ⟨ρ,hρ,B,hB,?_⟩
    filter_upwards [earlier] with j reg z hz
    obtain ⟨⟨lo,up⟩,hx⟩ := near z hz
    obtain ⟨mem,smooth,val,jets⟩ := reg z lo up.le hx.le
    exact ⟨mem,smooth,Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact val.trans small.le),
      fun α n => jets α (by omega)⟩
  obtain ⟨sep,high⟩ := Cauchy.FirstLimit.away late upper
  have low : t₀ < t-a := by linarith only [atime]
  obtain ⟨ρ,hρ,near⟩ := nb _ _ _ ((sub_lt_self t ha).trans_le late) high hσ
  refine ⟨ρ,hρ,A,hA,?_⟩
  filter_upwards [old t le_rfl a ha p core sep.le] with j bottom
  have disk := restart (d j) (great j) t (by linarith only [low,start]) x (by
    intro y hy
    have h := Collar.instant (t-a) y
    refine bottom _ (low.trans_eq h.symm) h.le ?_
    rw [Collar.projected]
    exact hy.trans (min_le_left _ _))
  intro z hz
  obtain ⟨⟨lo,up⟩,hx⟩ := near z hz
  exact disk z lo up hx

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Budget.core_patches
