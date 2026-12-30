import MHDFourCusp.GeneralPencilAngular
import MHDFourCusp.GeneralPencilTransport
import MHDFourCusp.GeneralPencilMotion
import MHDFourCusp.TiltedContactMatch
import MHDFourCusp.TiltedRestart27Shifted
import MHDFourCusp.TiltedMovingMeasured

/-!
# Eleven uniform angular derivatives in physical time and longitude
-/
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Problem Development)
open FullCover (Angles)
open PressureRows (Chart Eigen Axis db dy)
open CartesianEnergy (perturbedProblem asDatum)
open scoped ContDiff
variable {S : Set State} {g : Cauchy.Datum} {u : Development (Cauchy.problem S g)}
    {ε t₀ κ r c k A : ℝ} {a b : Strip.Point 2} {q q₀ : Chart} {i : Family} {w : Budget}
    {T : Angles → ℝ} {Y : Angles → Point}
open MHDFourCusp.Terminal.EntranceCell (Spectral)
open PressureRows (Args)
variable {U : State} {e : Eigen} {H L : ℝ}

open MHDFourCusp.Terminal.EntranceCell (pressure_graph_comparison)
open CartesianEnergy.FiniteLimit (positive_order_shift)
open PressureRows (label)

structure Coordinates (ε τ x : ℝ) (T : Angles → ℝ) (Y : Angles → Point) : Prop where
  position : ∀ z, |label (Y z)-x| ≤ ε^24
  periodic : ∀ j z, label (Y (Terminal.turn j z)) = label (Y z)
  time : ContDiff ℝ 11 (fun z => τ-ε^50+T z)
  place : ContDiff ℝ 11 (fun z => label (Y z))
  measured : ∀ z j, j ≤ 11 →
    ‖iteratedFDeriv ℝ j (fun y => τ-ε^50+T y-τ) z‖ ≤ ε^16 ∧
    ‖iteratedFDeriv ℝ j (fun y => label (Y y)-x) z‖ ≤ ε^16

theorem Budget.coordinates_at (w : Budget) (i : Family) (hk : 0 < k)
    (base : BranchBounds e U r H) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {S : Set State} {g : Cauchy.Datum}
      {u : Development (Cauchy.problem S g)} {q₀ : Chart} {a b : Strip.Point 2}
      {τ x κ l c A lo hi : ℝ} {T : Angles → ℝ} {Y : Angles → Point}
      (_h : CenteredPencil u q₀ (τ-ε^50) i ε κ w a b T Y),
      S ⊆ Ω → 0 < τ-ε^50 → 0 < l → a 0 = -l → b 0 = l →
      (∀ j : Axis, a j.succ = 0) → (∀ j : Axis, b j.succ = 2*Real.pi) →
      Source u q₀ (τ-ε^50) ε c k A a b →
      ∀ {f : Eigen}, BranchBounds f U r (2*H) → q₀.e = f.scaled ε → q₀.e.speed = e.speed →
      (∀ y : Icc a b, dist (q₀.args (atLabel (τ-ε^50) y)) (U,0) ≤ r/2) →
      (∀ y : Icc a b, ∀ α : Word, α.length ≤ 11 →
         ‖jet α (Lifted.tilt q₀) (atLabel (τ-ε^50) y)‖ ≤ ε^110) →
      (∀ y : Icc a b, |y.val 0| ≤ ε^25 → |q₀.Φ (atLabel (τ-ε^50) y)-x| + ε^49 ≤ ε^24) →
      0 < lo → hi ≤ 2*ε^50 → ContactGraph u q₀ (τ-ε^50) κ lo hi T Y →
      Coordinates ε τ x T Y := by
  have live := fun z hz => (base.spectral z hz).speed
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,w.angular_at i hk U r base.radius e live,
    w.anchor_at i base.radius (mul_pos two_pos base.cost),w.periodic_coordinates i hk]
    with ε he angle anchor periodic
  intro S g u q₀ a b τ x κ l c A lo hi T Y h sub start width left right down up src f spec
    row speed range tilt close pos cap graph
  have near (z : Angles) : |label (Y z)-x| ≤ ε^24 := by
    obtain ⟨small,move⟩ := anchor h spec src row range z
    refine (abs_sub_le _ _ _).trans ((add_le_add move le_rfl).trans ?_)
    rw [add_comm]
    exact close (h.center z) small
  obtain ⟨sm,_,place,high,low⟩ := angle (h.ambient_pencil sub) start width left right down up
    (src.ambient_source sub) speed range tilt
  have per := periodic h width left right src (fun j z => graph.periodic j z)
  refine ⟨near,fun j z => (per j z).2,contDiff_const.add sm,place,?_⟩
  intro z j hj
  by_cases hn : j ≤ 10
  · exact pressure_graph_comparison (S := T) (P := fun z => label (Y z)) he
      (fun z => ⟨pos.trans_le (graph.bounds z).1,(graph.bounds z).2.trans cap⟩) near
      (fun z j h₁ h₂ => ⟨(low z j h₁ h₂).1,(low z j h₁ h₂).2.2⟩) z j hn
  obtain rfl : j = 11 := by omega
  constructor
  · rw [positive_order_shift T (τ-ε^50) τ 10]
    exact (high z).1
  · let loc := fun z => label (Y z)
    have eq : (fun z => label (Y z)-x) = fun z => 0+loc z-x := by simp [loc]
    rw [eq,positive_order_shift loc 0 x 10]
    exact (high z).2

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Budget.coordinates_at
