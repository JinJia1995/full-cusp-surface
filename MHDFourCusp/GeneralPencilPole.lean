import MHDFourCusp.GeneralPencilRoots
import MHDFourCusp.TiltedRestart27Pole

/-!
# Lower bound for the signed projection on a physical column
-/
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Development)
open FullCover (Angles)
open FullAtlas (event)
open PressureRows (Chart label D db)
open CartesianEnergy (perturbedProblem)
open scoped ContDiff

theorem Budget.core_pole_at (w : Budget) (i : Family) {k : ℝ} (hk : 0 < k) {R₀ H₀ : ℝ} (hR₀ : 0 < R₀) (hH₀ : 0 < H₀) :
    ∃ L > (0:ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ξ : PressureEnergy.Space → State}
      {u : Development (perturbedProblem ε ξ)} {q₀ : Chart}
      {a b : Strip.Point 2} {t₀ κ r c A : ℝ} {T : Angles → ℝ} {Y : Angles → Point}
      (_h : CenteredPencil u q₀ t₀ i ε κ w a b T Y),
      0 < t₀ → 0 < r → a 0 = -r → b 0 = r →
      ∀ {e₀ : PressureRows.Eigen} {U₀ : State}, BranchBounds e₀ U₀ R₀ H₀ →
      Source u q₀ t₀ ε c k A a b → q₀.e = e₀.scaled ε →
      (∀ y : Icc a b, dist (q₀.args (atLabel t₀ y)) (U₀,0) ≤ R₀/2) →
      ∀ z, ∀ t ∈ Ico t₀ (t₀+T z), ∀ x, |x-label (Y z)| < coreWidth i k w.Δ*ε^6 →
        1 ≤ poleCost (tubeLow i k) (tubeHigh i w) L ε (t₀+T z-t) (x-label (Y z)) *
          (e₀.scaled ε).ℓ (D db u.sol (event t x z)) := by
  obtain ⟨L,hL,anchor⟩ := w.anchor_lipschitz_at i hR₀ hH₀
  refine ⟨L,hL,?_⟩
  filter_upwards [anchor,w.core_root_at i hk hR₀ hH₀,w.normal_slices i hk] with ε drift root tube
  intro ξ u q₀ a b t₀ κ r c A T Y h start hr left right e₀ U₀ branch src row init z t ht x near
  let d := h.trial z
  let y := h.center z
  let s := t-t₀
  have hs : s ∈ Ico 0 d.T := by
    refine ⟨sub_nonneg.mpr ht.1,?_⟩
    change t-t₀ < (h.trial z).T
    rw [h.trial_time]
    linarith only [ht.2]
  obtain ⟨v,hv,eq,_,distance⟩ := root h hr left right branch src row init z s hs x near
  have mem : v ∈ Icc (a 0) (b 0) := by rw [left,right]; exact hv
  let z' : Icc a b := ⟨_,normalLabel_mem y mem⟩
  let P := d.F (atLabel s z')
  have interval := (tube d hr left right src (h.trial_last z) y (h.zero z)).1 s hs
  have rate := (drift h branch src row init z s hs).1
  have upper : d.q.J P ≤ poleCost (tubeLow i k) (tubeHigh i w) L ε
      (d.T-s) (x-label (Y z)) :=
    spacing_le_cost (tubeLow_pos i hk) (tubeHigh_pos i w) (interval.bounds v hv).2 distance rate
  have sm : Smooth d.q P := (d.data s hs z').1
  have read := h.normal_read start z mem hs
  dsimp only at read
  rw [show t₀+s=t by unfold s; ring,eq] at read
  have grad : D db u.sol (event t x z) = D db d.q.u (d.q.graph P) :=
    read.2.2 [some 0]
  have duration : t₀+T z-t = d.T-s := by
    change t₀+T z-t = (h.trial z).T-(t-t₀)
    rw [h.trial_time]
    ring
  rw [duration,grad,← row,← d.row,(cartesian_gradient sm).2]
  exact (mul_inv_cancel₀ sm.valid.positive.ne').symm.trans_le
    (mul_le_mul_of_nonneg_right upper (inv_pos.mpr sm.valid.positive).le)

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Budget.core_pole_at
