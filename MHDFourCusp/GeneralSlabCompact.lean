import MHDFourCusp.TiltedRestart27WordLimit
import MHDFourCusp.TiltedRestart27Development
import MHDFourCusp.GeneralBackground

/-!
# Passing a uniform slab to a classical limit

The initial face is treated by density and a one-sided derivative.
On the open slab all Cartesian words through order m converge along
the same fixed ultrafilter. One extra uniform order suffices.
-/
set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 8800
noncomputable section
namespace MHDFourCusp.MHD.General.Slab
open Cusp FullBoundary Set Filter Topology
open PressureEnergy (Point Space)
open Divergence (Field)
open CartesianEnergy (clock)
open CartesianEnergy.FiniteLimit
open scoped ContDiff

variable {U : ℕ → Field} {g : ℕ → Cauchy.Datum} {g₀ : Cauchy.Datum}
  {b r T σ C : ℝ} {m : ℕ}

def Fees (m : ℕ) (σ C : ℝ) (u : Field) (z : Point) : Prop :=
  ∀ α : PressureWord.Word, 1 ≤ α.length → α.length ≤ m →
    ‖PressureWord.jet α u z‖ ≤ (σ⁻¹)^α.length*C

/-- A value bound and all the word bounds, including the empty word.
The bound on the empty word only enters local compactness. -/
theorem costs (hr : 0 < r) (hC : 0 ≤ C) (hσ : 1 ≤ σ)
    {u : Field} {z : Point} (safe : u z ∈ Metric.ball (background b) r)
    (h : Fees m σ C u z) :
    ∀ α : PressureWord.Word, α.length ≤ m →
      ‖PressureWord.jet α u z‖ ≤ ‖background b‖+r+C := by
  intro α ha
  cases α with
  | nil =>
    change ‖u z‖ ≤ _
    have h₀ := dist_triangle (u z) (background b) 0
    rw [dist_zero_right,dist_zero_right,dist_eq_norm] at h₀
    have h₁ := Metric.mem_ball.mp safe
    rw [dist_eq_norm] at h₁
    linarith only [h₀,h₁,hC]
  | cons i α =>
    have inv := (inv_le_one_of_one_le₀ hσ)
    have pos := zero_lt_one.trans_le hσ
    have low := pow_le_one₀ (inv_pos.mpr pos).le inv (n := (i::α).length)
    refine (h (i::α) (by simp) ha).trans ((mul_le_of_le_one_left hC low).trans ?_)
    exact le_add_of_nonneg_left (by positivity)

theorem compact (hm : 1 ≤ m) (hr : 0 < r) (hT : 0 < T) (hC : 0 ≤ C) (hσ : 1 ≤ σ)
    (safe : Metric.ball (background b) r ⊆ Ω)
    (init : ∀ x y, Tendsto (fun j => g j x y) atTop (𝓝 (g₀ x y)))
    (regular : ∀ j, Cauchy.Regular (Metric.ball (background b) (r/2)) (g j) (fun _ _ => T) (U j))
    (smooth : ∀ j, ∀ z ∈ Cauchy.under (fun _ _ => T), 0 < clock z →
      ContDiffAt ℝ ∞ (U j) z ∧ Fees (m+1) σ C (U j) z) :
    let u := value U
    Cauchy.Regular (Metric.ball (background b) r) g₀ (fun _ _ => T) u ∧
    ∀ z ∈ Cauchy.under (fun _ _ => T),
      u z ∈ Metric.closedBall (background b) (r/2) ∧
      Tendsto (fun i => U i z) along (𝓝 (u z)) ∧ (0 < clock z →
        ContDiffAt ℝ m u z ∧ Fees m σ C u z ∧
        Tendsto (fun i => fderiv ℝ (U i) z) along (𝓝 (fderiv ℝ u z)) ∧
        ∀ α : PressureWord.Word, α.length ≤ m →
          Tendsto (fun i => PressureWord.jet α (U i) z) along (𝓝 (PressureWord.jet α u z))) := by
  intro u
  let O := {z : Point | clock z < T}
  let A := Cauchy.under (fun _ _ => T)
  let H := ‖background b‖+r/2+C
  have hH : 0 ≤ H := by unfold H; positivity
  have op : IsOpen O := isOpen_lt clock.continuous continuous_const
  have cv : Convex ℝ O := convex_halfSpace_lt clock.isLinear T
  have sub : future ∩ O ⊆ A := fun z hz => ⟨(show 0 < clock z from hz.1).le,hz.2⟩
  have high (j : ℕ) (z : Point) (hz : z ∈ future ∩ O) :
      ContDiffAt ℝ ∞ (U j) z ∧
      ∀ α : PressureWord.Word, α.length ≤ m+1 → ‖PressureWord.jet α (U j) z‖ ≤ H :=
    ⟨(smooth j z (sub hz) hz.1).1,costs (half_pos hr) hC hσ ((regular j).safe (sub hz))
      (smooth j z (sub hz) hz.1).2⟩
  have hb (j : ℕ) (z : Point) (hz : z ∈ future ∩ O) :
      ‖U j z‖ ≤ 16*H ∧ ‖fderiv ℝ (U j) z‖ ≤ 16*H ∧
        ‖fderiv ℝ (fderiv ℝ (U j)) z‖ ≤ 16*H := by
    obtain ⟨sm,fee⟩ := high j z hz
    exact ⟨(show ‖U j z‖ ≤ H from fee [] (by simp)).trans (by linarith only [hH]),
      (one_bound hH sm (fun α ha => fee α (by omega))).trans (by linarith only [hH]),
      two_bound hH sm (fun α ha => fee α (by omega))⟩
  obtain ⟨reg,lim,der⟩ := trace_box (f := U) op cv
    (fun j z hz => ((regular j).smooth z hz).mono inter_subset_left)
    (fun j z hz => (high j z hz).1) (by positivity : 0 ≤ 16*H) hb
  have range (z : Point) (hz : z ∈ A) : u z ∈ Metric.closedBall (background b) (r/2) :=
    Metric.isClosed_closedBall.mem_of_tendsto (lim z hz)
      (Eventually.of_forall fun j => Metric.ball_subset_closedBall ((regular j).safe hz))
  have inside : Metric.closedBall (background b) (r/2) ⊆ Metric.ball (background b) r :=
    Metric.closedBall_subset_ball (half_lt_self hr)
  refine ⟨⟨fun z hz => inside (range z hz),?_,?_,?_,?_⟩,?_⟩
  · intro x y
    have pin : FullAtlas.event 0 x y ∈ A := by
      change 0 ≤ Cartesian.time 2 _ ∧ Cartesian.time 2 _ < T
      simp only [FullAtlas.time_event,le_refl,true_and]
      exact hT
    exact tendsto_nhds_unique (lim _ pin) ((init x y).mono_left finer |>.congr'
      (Eventually.of_forall fun j => ((regular j).trace x y).symm))
  · intro i z hz
    exact congrArg (limUnder along) (funext fun j => (regular j).periodic i z hz)
  · intro z hz
    exact (contDiffWithinAt_inter (op.mem_nhds (show z ∈ O from hz.2))).mp (reg z hz)
  · intro z hz ht
    have press := safe (inside (range z hz))
    refine (equations_iff press _ _).mp (CartesianEnergy.FiniteLimit.equation (f := U) (u := u) press (lim z hz) (der z ⟨ht,hz.2⟩) ?_)
    intro j
    have hj := safe (inside (Metric.ball_subset_closedBall ((regular j).safe hz)))
    exact (equations_iff hj _ _).mpr ((regular j).physical _ hz ht)
  intro z hz
  refine ⟨range z hz,lim z hz,?_⟩
  intro ht
  have hzo : z ∈ future ∩ O := ⟨ht,hz.2⟩
  have nb := (future_open.inter op).mem_nhds hzo
  obtain ⟨diff,words⟩ := words_regular (f := U) (n := m) hH (future_convex.inter cv)
    (Eventually.of_forall high)
  have all := words z (mem_interior_iff_mem_nhds.mpr nb)
  refine ⟨diff.contDiffAt nb,?_,der z hzo,all⟩
  intro α ha hk
  exact le_of_tendsto (all α hk).norm
    (Eventually.of_forall fun j => (smooth j z hz ht).2 α ha (by omega))

end MHDFourCusp.MHD.General.Slab
end
#print axioms MHDFourCusp.MHD.General.Slab.compact
