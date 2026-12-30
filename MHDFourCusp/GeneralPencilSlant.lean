import MHDFourCusp.GeneralPencilTilt
import MHDFourCusp.TiltedMovingSlant

/-!
# Propagation of small tilt from actual transverse words
-/
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Development)
open FullCover (Angles)
open FullSine (X)
open PressureRows (Chart Axis dy)
open CartesianEnergy (perturbedProblem)
open Roof (Base below slab)
open Lifted (tilt readTilt)
open scoped ContDiff

theorem Budget.slant_of_words (w : Budget) (i : Family) :
    ∃ C ≥ (0:ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ξ : PressureEnergy.Space → State}
      {u : Development (perturbedProblem ε ξ)} {q₀ : Chart}
      {a b : Strip.Point 2} {t₀ κ r c k A : ℝ} {T : Angles → ℝ} {Y : Angles → Point}
      (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y),
      0 < t₀ → 0 < r → a 0 = -r → b 0 = r →
      (∀ j : Fin 2, a j.succ = 0) → (∀ j : Fin 2, b j.succ = 2*Real.pi) →
      Source u q₀ t₀ ε c k A a b →
      (∀ y : Icc a b, ∀ α : Word, α.length ≤ 11 →
         ‖jet α (tilt q₀) (atLabel t₀ y)‖ ≤ ε^110) →
      ∀ v ∈ below T (a 0) (b 0), ∀ j : ℕ, j ≤ 11 →
        ‖iteratedFDeriv ℝ j h.slant v‖ ≤ C*ε^50 := by
  obtain ⟨B,hB,price⟩ := w.field_bounds i
  have hP := Lifted.tiltPrice_nonneg
  have hD : 0 ≤ ‖readTilt‖*B := by positivity
  refine ⟨‖readTilt‖*B*2+Lifted.tiltPrice,by positivity,?_⟩
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,price,w.time_c1 i] with ε he cost reg
  intro ξ u q₀ a b t₀ κ r c k A T Y h started hr left right lo up src compare v hv j hj
  have full := cost h started hr left right lo up
  have sm (x) (hx : x ∈ below T (a 0) (b 0)) : ContDiffAt ℝ ∞ h.slant x :=
    readTilt.contDiff.contDiffAt.comp (f := h.field) _ (full _ hx).1
  have bound (x) (hx : x ∈ below T (a 0) (b 0)) :
      ‖iteratedFDeriv ℝ (j+1) h.slant x‖ ≤ ‖readTilt‖*B :=
    (Roof.linear_price readTilt (j+1)
      ((full x hx).1.of_le (WithTop.coe_le_coe.mpr (le_top (a := ((j+1 : ℕ) : ℕ∞)))))).trans
      (mul_le_mul_of_nonneg_left ((full _ hx).2 _ (Nat.succ_le_succ hj)) (norm_nonneg _))
  obtain ⟨y,lab,phase⟩ := angle_label_at lo up
    (show v.2.2 ∈ Icc (a 0) (b 0) from Ioo_subset_Icc_self hv.2.2) v.2.1
  have entry := h.slant_entry lo up (reg h lo up).1.continuous src j hv.2.2 lab phase
  have change := Roof.intermediate j hD hv sm bound entry
  let z : X := (0,Lifted.side y.val,y.val 0)
  have atZ : Lifted.point t₀ z = atLabel t₀ y := by unfold z; rw [Lifted.direct,add_zero]
  have base : ContDiffAt ℝ ∞ q₀.Φ (Lifted.point t₀ z) := by rw [atZ]; exact (src.smooth y).graph
  have small := Lifted.tilt_entry_of_words t₀ z base
    (fun α hα => by rw [atZ]; exact compare y α hα) j hj
  have time : v.1 ≤ 2*ε^50 := hv.2.1.le.trans (h.duration _).2
  have sh : ε^110 ≤ ε^50 := pow_le_pow_of_le_one he.1.le he.2.le (by decide)
  rw [add_mul,mul_assoc (‖readTilt‖*B)]
  apply sub_le_iff_le_add.mp
  exact ((sub_le_sub_left (small.trans (mul_le_mul_of_nonneg_left sh hP)) _).trans
    (norm_sub_norm_le _ _)).trans (change.trans (mul_le_mul_of_nonneg_left time hD))

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Budget.slant_of_words
