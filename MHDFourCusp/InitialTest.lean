import MHDFourCusp.Projection

/-!
# Initial test of Theorem 1.1

All entries of the test are functions of the background and one
longitudinal perturbation. No plane evolution is an input here.
-/

set_option autoImplicit false
namespace MHDFourCusp.MHD
open scoped ContDiff
noncomputable section

def compression (u : State) (φ : ℝ → State) (i : Family) (x : ℝ) : ℝ :=
  fderiv ℝ (eigenvalue i) u (column i u) *
    deriv (fun a : ℝ => magnetosonicRow i u (φ a)) x

/-- The datum is supported on the four coplanar variables. -/
def PlaneProfile (φ : ℝ → State) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
    ∀ x, φ x (mag 0) = 0 ∧ φ x (mag 2) = 0 ∧ φ x (v 2) = 0 ∧ φ x S = 0

/-- The witnesses are the minimizing labels and the leading times.
The equality involving the reciprocal is imposed after the sign condition. -/
structure InitialTest (u : State) (φ : ℝ → State) (a τ : Family → ℝ) : Prop where
  domain : u ∈ oblique
  profile : PlaneProfile φ
  negative : ∀ i, compression u φ i (a i) < 0
  strict : ∀ i x, x ≠ a i → compression u φ i (a i) < compression u φ i x
  critical : ∀ i, deriv (compression u φ i) (a i) = 0
  curvature : ∀ i, 0 < deriv (deriv (compression u φ i)) (a i)
  time : ∀ i, τ i = 1 / (-compression u φ i (a i))
  margin : ∀ i j, i ≠ j →
    2 * |τ i - τ j| < |eigenvalue i u * τ i - eigenvalue j u * τ j|

theorem InitialTest.time_pos {u : State} {φ : ℝ → State} {a τ : Family → ℝ}
    (h : InitialTest u φ a τ) (i : Family) : 0 < τ i := by
  rw [h.time i]
  exact one_div_pos.mpr (neg_pos.mpr (h.negative i))

theorem InitialTest.unique {u : State} {φ : ℝ → State} {a τ b σ : Family → ℝ}
    (h : InitialTest u φ a τ) (k : InitialTest u φ b σ) :
    a = b ∧ τ = σ := by
  have e : a = b := by
    ext i
    by_contra hn
    exact (h.strict i _ (Ne.symm hn)).asymm (k.strict i _ hn)
  refine ⟨e, ?_⟩
  ext i
  rw [h.time, k.time, e]

def firstLabel (i : Family) : ℝ := i.sign * Bump.q

theorem initial_compression (i : Family) :
    compression rest profile i = fun x => i.sign * i.A * deriv Bump.ψ x := by
  ext x
  change genuine i rest * deriv (projected i) x = _
  rw [genuine_rest, projected_deriv, ← i.factor]
  ring

theorem compression_minimum (i : Family) :
    compression rest profile i (firstLabel i) = -i.k ∧
    (∀ x, x ≠ firstLabel i →
      compression rest profile i (firstLabel i) < compression rest profile i x) ∧
    deriv (compression rest profile i) (firstLabel i) = 0 ∧
    0 < deriv (deriv (compression rest profile i)) (firstLabel i) := by
  rw [initial_compression]
  exact Bump.compression i.A_pos i.sign_cases

/-- The explicit physical datum verifies all four tests at once. -/
theorem initial_test : InitialTest rest profile firstLabel Family.τ where
  domain := rest_oblique
  profile := by
    refine ⟨profile_smooth, profile_compact, fun x => ?_⟩
    simp [profile, seed, PiLp.smul_apply, show (2:Fin 3) ≠ 0 by decide]
  negative i := (compression_minimum i).1.trans_lt (neg_lt_zero.mpr i.k_pos)
  strict i := (compression_minimum i).2.1
  critical i := (compression_minimum i).2.2.1
  curvature i := (compression_minimum i).2.2.2
  time i := by rw [(compression_minimum i).1, neg_neg]; rfl
  margin i j h := by rw [eigenvalue_rest, eigenvalue_rest]; exact Family.separated h

end
end MHDFourCusp.MHD
