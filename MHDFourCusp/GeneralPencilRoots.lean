import MHDFourCusp.GeneralPencilAnchor
import MHDFourCusp.TiltedRestart27Roots

/-!
# A physical core on every incoming contact ray
-/
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Development Problem)
open FullCover (Angles)
open FullAtlas (event)
open PressureRows (Chart D db label)
open Divergence (dt)
open CartesianEnergy (perturbedProblem)
open History (speed)
open scoped ContDiff

theorem Budget.core_root_at (w : Budget) (i : Family) {k : ℝ} (hk : 0 < k) {R₀ H₀ : ℝ} (hR₀ : 0 < R₀) (hH₀ : 0 < H₀) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {P : Problem 2 State} {u : Development P}
      {q₀ : Chart} {a b : Strip.Point 2} {t₀ κ r c A : ℝ} {T : Angles → ℝ} {Y : Angles → Point}
      (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y),
      0 < r → a 0 = -r → b 0 = r →
      ∀ {e₀ : PressureRows.Eigen} {U₀ : State}, BranchBounds e₀ U₀ R₀ H₀ →
      Source u q₀ t₀ ε c k A a b → q₀.e = e₀.scaled ε →
      (∀ y : Icc a b, dist (q₀.args (atLabel t₀ y)) (U₀,0) ≤ R₀/2) →
      ∀ z, let d := h.trial z
      let y := h.center z
      ∀ s ∈ Ico 0 d.T, ∀ x, |x-label (Y z)| < coreWidth i k w.Δ*ε^6 →
      ∃ v ∈ Tube.Labels r, normalPosition d.q d.F y s v = x ∧
        tubeLow i k*(ε*(d.T-s)) ≤ normalSpacing d.q d.F y s v ∧
        tubeLow i k/3*|v-y.val 0|^3 ≤ |x-d.q.Φ (d.F (atLabel s y))| := by
  filter_upwards [w.normal_slices i hk,w.core_motion_at i hk hR₀ hH₀,self_mem_nhdsWithin] with ε slice move he
  intro P u q₀ a b t₀ κ r c A T Y h hr left right e₀ U₀ branch src row init z d y s hs x hx
  change 0 < ε at he
  have J := (slice d hr left right src (h.trial_last z) y (h.zero z)).1 s hs
  have dx (v) (hv : v ∈ Tube.Labels r) :
      HasDerivAt (normalPosition d.q d.F y s) (normalSpacing d.q d.F y s v) v :=
    d.normalPosition_deriv y hs (by rw [left,right]; exact hv)
  have support : normalPosition d.q d.F y s (y.val 0) = d.q.Φ (d.F (atLabel s y)) := by
    rw [normalPosition,normalLabel_self]
  have hz := move h branch src row init z s hs
  have near : |x-normalPosition d.q d.F y s (y.val 0)| < tubeLow i k/3*(r/2)^3 := by
    rw [support]
    refine lt_of_lt_of_le ?_ (coreWidth_scale hk w.hΔ (d.right.trans_eq right))
    have add := abs_sub_le x (label (Y z)) (d.q.Φ (d.F (atLabel s y)))
    rw [abs_sub_comm (label (Y z))] at add
    linarith only [hx,hz,add]
  have root := J.root_support (mul_pos he (sub_pos.mpr hs.2)) dx near
  rwa [support] at root

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Budget.core_root_at
