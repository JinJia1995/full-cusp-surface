import MHDFourCusp.TiltedMovingWave

/-!
# Cartesian formula for the rotated pressure-normalized column

Expand all eight rows of the actual MHD symbol. The magnetic and
velocity equations are eliminated without choosing a transverse
frame, so no smooth choice of rotations is required.
-/
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 7600
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Wave
open Cusp Set Filter Topology
open FullCover (Angles)
open PressureRows (Eigen Args)
open Collar (fixedEigen)
open scoped ContDiff

def velocity (n : Vector) (u : State) := ∑ j, n j * u (v j)
def magnetic (n : Vector) (u : State) := ∑ j, n j * u (mag j)
def alfvenSq (n : Vector) (u : State) := (magnetic n u)^2 / rho u
def relative (e : Eigen) (x : Args) :=
  homogeneous e x.1 (unit x.2) - velocity (unit x.2) x.1

variable {u r : State} {n : Vector} {Λ w : ℝ}

theorem rows (eig : symbol u n r = Λ • r) (wdef : w = Λ - velocity n u)
    (j : Slot) :
    w * r j = ∑ i, n i * coupling i u r j := by
  have eq := congrArg (coord j) eig
  simp only [symbol,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    map_sum,map_smul,smul_eq_mul,coord_apply,MHD.symbol_apply,mul_add,Finset.sum_add_distrib] at eq
  rw [wdef,sub_mul,velocity,Finset.sum_mul]
  simp_rw [mul_assoc]
  linarith only [eq]

theorem primitive_rows (hu : u ∈ Ω) (eig : symbol u n r = Λ • r)
    (wdef : w = Λ - velocity n u) (norm : r p = gamma * u p) :
    velocity n r = w ∧ w * r S = 0 ∧
    (∀ j, rho u * w * r (v j) = n j * MHD.total u r - magnetic n u * r (mag j)) ∧
    (∀ j, w * r (mag j) = u (mag j) * w - magnetic n u * r (v j)) := by
  have nr := (rho_pos hu).ne'
  have vel : velocity n r = w := by
    apply mul_left_cancel₀ (mul_pos gamma_pos hu).ne'
    calc
      _ = ∑ i, n i * coupling i u r p := by
        rw [velocity,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [coupling_pressure]
        ring
      _ = _ := by rw [← rows eig wdef p,norm,mul_comm]
  refine ⟨vel,by simp [rows eig wdef S,coupling_entropy],?_,?_⟩
  · intro j
    rw [mul_assoc,rows eig wdef,Finset.mul_sum]
    calc
      _ = ∑ i : Fin 3, ((if j = i then n i * MHD.total u r else 0) -
            n i * u (mag i) * r (mag j)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [coupling_velocity]
        split_ifs <;> field_simp <;> ring
      _ = _ := by rw [Finset.sum_sub_distrib,← Finset.sum_mul]; simp [magnetic]
  · intro j
    rw [rows eig wdef]
    calc
      _ = ∑ i, (u (mag j) * (n i * r (v i)) - n i * u (mag i) * r (v j)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [coupling_magnetic]
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul]
        change u (mag j) * velocity n r - magnetic n u * r (v j) = _
        rw [vel]

theorem normal_rows (hu : u ∈ Ω) (hn : ∑ j, (n j)^2 = 1)
    (eig : symbol u n r = Λ • r) (wdef : w = Λ - velocity n u)
    (hw : w ≠ 0) (norm : r p = gamma * u p) :
    velocity n r = w ∧ magnetic n r = 0 ∧ r S = 0 ∧ MHD.total u r = rho u * w^2 := by
  obtain ⟨vel,ent,force,induct⟩ := primitive_rows hu eig wdef norm
  have bz : magnetic n r = 0 := by
    apply mul_left_cancel₀ hw
    calc
      w * magnetic n r = ∑ j, (n j * u (mag j) * w - magnetic n u * (n j * r (v j))) := by
        rw [magnetic,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [mul_left_comm,induct]
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum]
        change magnetic n u * w - magnetic n u * velocity n r = _
        rw [vel,sub_self,mul_zero]
  have bal : rho u * w * velocity n r =
      (∑ j, (n j)^2) * MHD.total u r - magnetic n u * magnetic n r := by
    unfold velocity magnetic
    rw [Finset.mul_sum,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_left_comm,force]
    unfold magnetic
    ring
  rw [vel,hn,bz,mul_zero,sub_zero,one_mul] at bal
  exact ⟨vel,bz,(mul_eq_zero.mp ent).resolve_left hw,bal.symm.trans (by ring)⟩

private theorem solve_transverse {ρ b B a x y : ℝ}
    (hρ : ρ ≠ 0) (gap : w^2-b^2/ρ ≠ 0)
    (v : ρ*w*x = a*(ρ*w^2)-b*y) (m : w*y = B*w-b*x) :
    y = w^2/(w^2-b^2/ρ)*(B-b*a) ∧
    x = w*a + (-(b*w))/(ρ*(w^2-b^2/ρ))*(B-b*a) := by
  have cost : ρ*(w^2-b^2/ρ) = ρ*w^2-b^2 := by field_simp; ring
  have ne : ρ*w^2-b^2 ≠ 0 := by rw [← cost]; exact mul_ne_zero hρ gap
  constructor
  · have eq : w^2/(w^2-b^2/ρ) = ρ*w^2/(ρ*w^2-b^2) := by
      rw [← cost,mul_div_mul_left _ _ hρ]
    rw [eq,div_mul_eq_mul_div,eq_div_iff ne]
    linear_combination (ρ*w)*m - b*v
  · rw [cost,div_mul_eq_mul_div,← sub_eq_iff_eq_add',eq_div_iff ne]
    linear_combination w*v - b*m

/-- The two last rows are written using B minus its normal component.
They give the formula in any orthonormal frame with first axis n. -/
theorem rotated_column (hu : u ∈ Ω) (hn : ∑ j, (n j)^2 = 1)
    (eig : symbol u n r = Λ • r) (wdef : w = Λ - velocity n u)
    (hw : w ≠ 0) (gap : w^2 - alfvenSq n u ≠ 0) (norm : r p = gamma * u p) :
    r p = gamma * u p ∧ velocity n r = w ∧ magnetic n r = 0 ∧ r S = 0 ∧
    ∀ j, r (mag j) = w^2/(w^2-alfvenSq n u) * (u (mag j) - magnetic n u * n j) ∧
      r (v j) = w * n j + (-(magnetic n u*w))/(rho u*(w^2-alfvenSq n u)) *
        (u (mag j) - magnetic n u * n j) := by
  obtain ⟨vel,bz,ent,t⟩ := normal_rows hu hn eig wdef hw norm
  obtain ⟨_,_,force,induct⟩ := primitive_rows hu eig wdef norm
  refine ⟨norm,vel,bz,ent,fun j => ?_⟩
  have f := force j
  rw [t] at f
  exact solve_transverse (rho_pos hu).ne' gap f (induct j)

#print axioms rotated_column
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Wave
end
