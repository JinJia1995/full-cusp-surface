import MHDFourCusp.FormationPosition
import MHDFourCusp.TiltedRestart27Layer

/-!
# From unshifted derivative bounds to higher regularity at contact

The constants can depend on the fixed amplitude. Only the low angular
orders of the approximating times enter. The higher derivatives of
the limiting time are produced by the critical point equation and
are then used at the next stage.
-/
set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 1400
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
open Cusp Set Filter Topology FullBoundary
open FullCover (Angles)
open FullSine (X)
open PressureWord (Q)
open PressureWord.Top.Joint.Fiber (Budget)
open PressureWord.Top.Joint.Fiber.Roof (closedStrip below attach)
open scoped ContDiff

variable {P₀ : Problem 2 State} {u : Development P₀} {i : Family} {b : Budget}
    {k M ε A H K l H' V t₀ τ B : ℝ} {T Y L : Angles → ℝ} {n : ℕ}
    {Φ : X → ℝ} {F : X → Q} {G : X → X →L[ℝ] Q}
    {S : ℕ → Angles → ℝ} {f : ℕ → X → Q}

theorem IncomingAt.layers
    (h : IncomingAt u i b k M ε A H K l H' V t₀ T Y Φ F G L)
    (hn : 1 ≤ n) (he : ε ∈ Ioo 0 1) (hk : 0 < k) (rowOK : RegularRow i M ε)
    (ct : ContDiff ℝ 1 T) (hp : 0 ≤ B)
    (ha : ∀ j, ContDiff ℝ 11 (S j))
    (pa : ∀ j z m, m ≤ 11 → ‖iteratedFDeriv ℝ m (fun v => t₀+S j v-τ) z‖ ≤ ε^16)
    (speed : ∀ z, Tendsto (fun j => fderiv ℝ (S j) z) along (𝓝 (fderiv ℝ T z)))
    (rep : G = value (fun j => attach (S j) (fderiv ℝ (f j))))
    (pay : ∀ᶠ j in along, (∀ z, ε^50/16 < S j z) ∧
      (∀ v ∈ below (S j) (-(ε^8)) (ε^8), ContDiffAt ℝ ∞ (f j) v) ∧
      ∀ v ∈ below (S j) (-(ε^8)) (ε^8), ∀ m ≤ n+4, ‖iteratedFDeriv ℝ m (f j) v‖ ≤ B) :
    Improved n ε T Y L Φ F ∧ ContDiffOn ℝ n G (closedStrip (-(ε^8)) (ε^8) (ε^50/16)) := by
  have hd : 0 < ε^50/16 := div_pos (pow_pos he.1 _) (by norm_num)
  have cost (m : ℕ) (le : m ≤ n) (st : ContDiff ℝ m T) :
      ContDiffOn ℝ m G (closedStrip (-(ε^8)) (ε^8) (ε^50/16)) := by
    rw [rep]
    refine lift_layers m he hd hp ha pa speed ct st ?_
    filter_upwards [pay] with j hj
    refine ⟨hj.1,fun v hv => (hj.2.1 v hv).fderiv_right (by simp),?_⟩
    intro v hv a ha
    rw [norm_iteratedFDeriv_fderiv]
    exact hj.2.2 _ hv _ (by omega)
  have stages (m : ℕ) (le : m ≤ n) : ContDiff ℝ (m+1 : ℕ) T := by
    induction m with
    | zero => simpa using ct
    | succ m ih =>
      have prev := ih (Nat.le_of_succ_le le)
      exact (h.gain he.1 hk (Nat.succ_pos _) prev (cost _ le prev)).2
  have high : ContDiff ℝ n T := (stages n le_rfl).of_le (by simp)
  have sg := cost n le_rfl high
  exact ⟨h.improve he.1 hk rowOK hn high sg,sg⟩

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.IncomingAt.layers
