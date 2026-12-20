import EulerEquations
import EulerPressure

/-!
# The mass and momentum equations in physical variables

Set ρ = ρ(q), p = p(q) and c = κq. The two chain rules give
Dρ = (ρ/c) Dq and Dp = cρ Dq. Thus the scalar equation multiplied
by ρ/c gives conservation of mass, and the velocity equations
multiplied by ρ give the momentum equations in material form.
-/
namespace Cusp.Euler
open Cartesian

variable {n : ℕ}

noncomputable def material (u : State n) (d : Index n → ℝ) : ℝ :=
  d none + u (some 0) * d (some 0) +
    ∑ i : Fin n, u (some i.succ) * d (some i.succ)

theorem material_scale (u : State n) (d : Index n → ℝ) (c : ℝ) :
    material u (fun i => c * d i) = c * material u d := by
  simp only [material,mul_add,Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun i _ => by ring

/-- The material form of the isentropic Euler equations. -/
def Fluid (κ : ℝ) (U : Space n → State n) (x : Space n) : Prop :=
  let ρ := fun y => density κ (U y none)
  let p := fun y => pressure κ (U y none)
  let D := fun i : Index n => fderiv ℝ U x (e i)
  let divV := D (some 0) (some 0) + ∑ i : Fin n, D (some i.succ) (some i.succ)
  material (U x) (fun i => fderiv ℝ ρ x (e i)) + ρ x * divV = 0 ∧
    ∀ j : Fin (n+1), ρ x * material (U x) (fun i => D i (some j)) +
      fderiv ℝ p x (e (some j)) = 0

theorem scalar_chain {U : Space n → State n} {x : Space n}
    (diff : DifferentiableAt ℝ U x) {g : ℝ → ℝ} {c : ℝ}
    (dg : HasDerivAt g c (U x none)) (i : Index n) :
    fderiv ℝ (fun y => g (U y none)) x (e i) = c * fderiv ℝ U x (e i) none := by
  have coord := (proj (n := n) none).hasFDerivAt.comp x diff.hasFDerivAt
  have chain := dg.comp_hasFDerivAt x coord
  exact DFunLike.congr_fun chain.fderiv (e i)

theorem fluid {κ : ℝ} (hk : 0 < κ) {U : Space n → State n} {x : Space n}
    (pos : 0 < U x none) (diff : DifferentiableAt ℝ U x) (eq : Equations κ U x) :
    Fluid κ U x := by
  let c := κ * U x none
  let r := density κ (U x none)
  let D := fun i : Index n => fderiv ℝ U x (e i)
  let divV := D (some 0) (some 0) + ∑ i : Fin n, D (some i.succ) (some i.succ)
  let M := fun j : Index n => material (U x) (fun i => D i j)
  have scalar : M none + c * divV = 0 := eq.1
  have velocity (j : Fin (n+1)) : M (some j) + c * D (some j) none = 0 := eq.2 j
  constructor
  · have dr := scalar_chain diff (density_deriv hk pos)
    simp only [dr,material_scale]
    change r / c * M none + r * divV = 0
    calc
      _ = r / c * (M none + c * divV) := by
        have hc : 0 < c := mul_pos hk pos
        rw [mul_add (r / c),← mul_assoc,div_mul_cancel₀ r hc.ne']
      _ = 0 := by rw [scalar,mul_zero]
  · intro j
    rw [scalar_chain diff (pressure_deriv hk pos)]
    change r * M (some j) + c * r * D (some j) none = 0
    rw [mul_comm c r,mul_assoc,← mul_add,velocity,mul_zero]

end Cusp.Euler
