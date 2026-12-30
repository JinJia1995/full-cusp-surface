import MHDFourCusp.FirstLocal
import MHDFourCusp.FirstCoreWords

/-!
# The complete regular part of the first section inside the core

There is no temporal gap at a minimizing angle. At such angles a
nonzero longitudinal displacement gives a positive spacing reserve in
a full neighborhood below the first time. Restart a disk strictly
inside that neighborhood. The proof uses no existence at the endpoint.
-/
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 10200
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Development Greatest)
open FullCover (Angles)
open FullAtlas (event continuous_transverse event_coordinates)
open PressureRows (Chart label)
open CartesianEnergy (perturbedProblem exists_ball)
open CartesianEnergy.ReferenceComparison (restart_regular)
open Cartesian (time)
open Collar (fixedEigen)
open scoped ContDiff

theorem Budget.through_core (w : Budget) (i : Family) {k : ℝ} (hk : 0 < k) (M : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ξ : PressureEnergy.Space → State}
      {u : Development (perturbedProblem ε ξ)} {q₀ : Chart}
      {a b : Strip.Point 2} {t₀ κ r c A : ℝ} {T : Angles → ℝ} {Y : Angles → Point}
      (_h : CenteredPencil u q₀ t₀ i ε κ w a b T Y),
      Greatest u → 0 < t₀ → 0 < r → a 0 = -r → b 0 = r →
      (∀ j : Fin 2, a j.succ = 0) → (∀ j : Fin 2, b j.succ = 2*Real.pi) →
      Source u q₀ t₀ ε c k A a b → q₀.e = (fixedEigen i).scaled ε →
      (∀ y : Icc a b, dist (q₀.args (atLabel t₀ y)) (MHD.rest,0) ≤ M*ε) →
      Continuous (fun z => t₀+T z) → Continuous (fun z => label (Y z)) →
      ∀ p : Point, t₀ < time 2 p → (∀ z, time 2 p ≤ t₀+T z) →
        |Cartesian.longitudinal 2 p-label (Y (FullAtlas.transverse p))| < coreWidth i k w.Δ*ε^6 →
        (time 2 p = t₀+T (FullAtlas.transverse p) → Cartesian.longitudinal 2 p ≠ label (Y (FullAtlas.transverse p))) →
        p ∈ u.dom ∧ ContDiffAt ℝ ∞ u.sol p := by
  obtain ⟨c₀,ball⟩ := exists_ball
  filter_upwards [w.words_off_contact i hk M ball,
    restart_regular (show 0 < 1+|M| by positivity),self_mem_nhdsWithin]
    with ε words restart he ξ u q₀ a b t₀ κ r c A T Y h hu started hr left right lo up
      src row init timeC posC p hp first hx miss
  change 0 < ε at he
  let X := fun z : Point => |Cartesian.longitudinal 2 z-label (Y (FullAtlas.transverse z))|
  let D := fun z : Point => t₀+T (FullAtlas.transverse z)-time 2 z+X z
  have pos : 0 < D p := by
    rcases (first (FullAtlas.transverse p)).eq_or_lt with eq|lt
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr eq.le)
        (abs_pos.mpr (sub_ne_zero.mpr (miss eq)))
    exact add_pos_of_pos_of_nonneg (sub_pos.mpr lt) (abs_nonneg _)
  have hX : Continuous X :=
    ((Cartesian.longitudinal 2).continuous.sub (posC.comp continuous_transverse)).abs
  have hD : Continuous D :=
    ((timeC.comp continuous_transverse).sub (time 2).continuous).add hX
  obtain ⟨H,hH,bound⟩ := words (D p/2) (half_pos pos)
  apply restart H hH u hu p (started.trans hp)
  change ∀ᶠ z in 𝓝 p, time 2 z < time 2 p → _
  filter_upwards [((time 2).continuous.continuousAt (x := p)).eventually
    (lt_mem_nhds hp), (hX.continuousAt (x := p)).eventually (gt_mem_nhds hx),
    (hD.continuousAt (x := p)).eventually (lt_mem_nhds (half_lt_self pos))] with z ht wide safe before
  have get := bound h started hr left right lo up src row init (FullAtlas.transverse z) (time 2 z)
    (Cartesian.longitudinal 2 z) ht (before.trans_le (first _)) safe.le wide
  dsimp only at get
  rw [event_coordinates] at get
  exact ⟨get.1,get.2.1,get.2.2.1.trans (mul_le_mul_of_nonneg_right
    (add_le_add_left (le_abs_self M) 1) he.le),fun α hα => get.2.2.2 α (by omega)⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Budget.through_core
