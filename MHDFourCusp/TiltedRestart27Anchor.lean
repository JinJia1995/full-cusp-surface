import MHDFourCusp.TiltedMovingContactTime
import MHDFourCusp.TiltedRestart27Bracket

/-!
# Drift of the selected contact ray up to its own terminal time

The estimate is made in the original physical x coordinate. The
supporting time profile is one at every label of this same angle.
-/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7400
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Development Problem)
open FullCover (Angles)
open PressureRows (Chart D label)
open Divergence (dt)
open Collar (fixedEigen)
open scoped ContDiff

variable {P : Problem 2 State} {u : Development P} {q₀ : Chart}
  {a b : Strip.Point 2} {t₀ C ε s t : ℝ} {w : Budget} {i : Family} {g : Icc a b → ℝ}

theorem Trial.anchor_lip (d : Trial u q₀ t₀ i ε g w) {y : Icc a b} (unit : g y = 1)
    (speed : ∀ v ∈ Ico 0 d.T, |D dt d.q.Φ (d.F (atLabel v y))| ≤ C)
    (hs : s ∈ Ico 0 d.T) (ht : t ∈ Ico 0 d.T) :
    |d.q.Φ (d.F (atLabel s y)) - d.q.Φ (d.F (atLabel t y))| ≤ C*|s-t| := by
  let f := fun v => d.q.Φ (atLabel (t₀+v) y)
  have stamp (v : ℝ) : d.F (atLabel v y) = atLabel (t₀+v) y := by
    rw [d.clock,unit,mul_one]
  have direction (v : ℝ) (hv : v ∈ Ico 0 d.T) :
      HasDerivAt f (D dt d.q.Φ (atLabel (t₀+v) y)) v := by
    have sm := (d.data v hv y).1
    rw [stamp] at sm
    have hd : HasDerivAt (fun r => atLabel (t₀+r) y) dt v := by
      simpa only [one_smul] using
        (((hasDerivAt_id' v).const_add t₀).smul_const dt).add_const (Cartesian.spatial 2 y)
    exact (sm.graph.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt v hd
  have bound (v : ℝ) (hv : v ∈ Ico 0 d.T) : ‖deriv f v‖ ≤ C := by
    rw [(direction v hv).deriv,Real.norm_eq_abs,← stamp]
    exact speed v hv
  have drift := (convex_Ico (𝕜 := ℝ) (0:ℝ) d.T).norm_image_sub_le_of_norm_deriv_le
    (fun v hv => (direction v hv).differentiableAt) bound ht hs
  rw [stamp,stamp]
  simpa only [f,Real.norm_eq_abs] using drift

theorem Budget.anchor_lipschitz (w : Budget) (i : Family) (M : ℝ) :
    ∃ C > (0:ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {P : Problem 2 State} {u : Development P}
      {q₀ : Chart} {a b : Strip.Point 2} {t₀ κ c k A : ℝ} {T : Angles → ℝ} {Y : Angles → Point}
      (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y),
      Source u q₀ t₀ ε c k A a b → q₀.e = (fixedEigen i).scaled ε →
      (∀ y : Icc a b, dist (q₀.args (atLabel t₀ y)) (MHD.rest,0) ≤ M*ε) →
      ∀ z, let d := h.trial z
      let y := h.center z
      let X := fun t => d.q.Φ (d.F (atLabel t y))
      ∀ s ∈ Ico 0 d.T, |X s - label (Y z)| ≤ C*(d.T-s) ∧
        ∀ t ∈ Ico 0 d.T, |X s-X t| ≤ C*|s-t| := by
  obtain ⟨C,hC,rate⟩ := w.line_speed i M
  refine ⟨C,hC,?_⟩
  filter_upwards [rate] with ε speed
  intro P u q₀ a b t₀ κ c k A T Y h src row init z d y X s hs
  have move (t : ℝ) (ht : t ∈ Ico 0 d.T) : |X s-X t| ≤ C*|s-t| :=
    d.anchor_lip (center_speed (h.phase z) y (fun _ => rfl))
      (speed d src row init (h.trial_last z) y (h.zero z)) hs ht
  refine ⟨?_,move⟩
  have ht : Tendsto (fun t => t) (𝓝[<] d.T) (𝓝 d.T) := nhdsWithin_le_nhds
  have hx : Tendsto X (𝓝[<] d.T) (𝓝 (label (Y z))) := h.position_limit z
  have e := le_of_tendsto_of_tendsto ((tendsto_const_nhds (x := X s)).sub hx).abs
    ((ht.const_sub s).abs.const_mul C) (eventually_of_mem (Ico_mem_nhdsLT d.pos) move)
  rwa [abs_sub_comm s d.T,abs_of_pos (sub_pos.mpr hs.2)] at e

theorem Budget.core_motion (w : Budget) (i : Family) {k : ℝ} (hk : 0 < k) (M : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {P : Problem 2 State} {u : Development P}
      {q₀ : Chart} {a b : Strip.Point 2} {t₀ κ c A : ℝ} {T : Angles → ℝ} {Y : Angles → Point}
      (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y),
      Source u q₀ t₀ ε c k A a b → q₀.e = (fixedEigen i).scaled ε →
      (∀ y : Icc a b, dist (q₀.args (atLabel t₀ y)) (MHD.rest,0) ≤ M*ε) →
      ∀ z, let d := h.trial z
      let y := h.center z
      ∀ s ∈ Ico 0 d.T, |d.q.Φ (d.F (atLabel s y)) - label (Y z)| < coreWidth i k w.Δ*ε^6 := by
  obtain ⟨C,hC,price⟩ := w.anchor_lipschitz i M
  have small : ∀ᶠ ε in 𝓝 (0:ℝ), C*2*ε^44 < coreWidth i k w.Δ :=
    (show ContinuousAt (fun e : ℝ => C*2*e^44) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using coreWidth_pos i hk w.hΔ)
  filter_upwards [price,self_mem_nhdsWithin,small.filter_mono nhdsWithin_le_nhds] with ε motion he fee
  intro P u q₀ a b t₀ κ c A T Y h src row init z d y s hs
  have duration : d.T ≤ 2*ε^50 := (h.trial_time z).trans_le (h.duration z).2
  have upper := mul_le_mul_of_nonneg_left ((sub_le_self d.T hs.1).trans duration) hC.le
  refine (motion h src row init z s hs).1.trans_lt ?_
  change 0 < ε at he
  linarith only [upper,mul_lt_mul_of_pos_right fee (pow_pos he 6)]

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Budget.anchor_lipschitz
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Budget.core_motion
