import EulerNormal
import EulerComponents

/-!
# Simplicity of the two acoustic eigenvalues

After checking the acoustic polarization in every row, subtract a
multiple of it from any kernel vector to make the scalar component zero.
The velocity rows then give a diagonal system with nonzero diagonal.
The argument applies at every slope and on either acoustic branch.
-/
namespace Cusp.Euler

variable {n : ℕ} {κ s : ℝ}

theorem acoustic (hk : 0 < κ) (hs : s^2 = 1) (p : State n × (Fin n → ℝ))
    (hp : 0 < p.1 none) : matrix κ s p (pol s p) = 0 := by
  have sound := (mul_pos hk hp).ne'
  have norm := (len_pos p.2).ne'
  apply PiLp.ext
  intro j
  rw [PiLp.zero_apply]
  cases j with
  | none =>
    have total : (∑ i, p.2 i * pol s p (some i.succ)) =
        (len p.2)⁻¹ * ∑ i, (p.2 i)^2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [pol_succ]
      ring
    rw [matrix_none,mul_eq_zero_iff_left sound,pol_zero,total,pol_none]
    calc
      _ = -(len p.2)⁻¹ * (1 + ∑ i, (p.2 i)^2) + s^2 * len p.2 := by ring
      _ = 0 := by
        rw [← len_sq,hs]
        field_simp
        ring
  | some j =>
    cases j using Fin.cases with
    | zero =>
      rw [matrix_zero,mul_eq_zero_iff_left sound,pol_none,pol_zero]
      field_simp
    | succ i =>
      rw [matrix_succ,mul_eq_zero_iff_left sound,pol_none,pol_succ]
      field_simp
      ring

theorem simple (hk : 0 < κ) (hs : s^2 = 1) (p : State n × (Fin n → ℝ))
    (hp : 0 < p.1 none) (v : State n) (hv : matrix κ s p v = 0) :
    ∃ q : ℝ, v = q • pol s p := by
  let q := -s * v none
  let u := v - q • pol s p
  have scalar : u none = 0 := by
    unfold u
    rw [PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,pol_none]
    unfold q
    calc
      _ = v none - s^2 * v none := by ring
      _ = 0 := by rw [hs,one_mul,sub_self]
  have null : matrix κ s p u = 0 := by
    unfold u
    rw [map_sub,map_smul,hv,acoustic hk hs p hp,smul_zero,sub_zero]
  have sound := (mul_pos hk hp).ne'
  have sign : s ≠ 0 := (pow_ne_zero_iff (by decide : 2 ≠ 0)).mp (hs.trans_ne one_ne_zero)
  have axis := mul_ne_zero sign (len_pos p.2).ne'
  refine ⟨q,sub_eq_zero.mp ?_⟩
  change u = 0
  apply PiLp.ext
  intro j
  rw [PiLp.zero_apply]
  cases j with
  | none => exact scalar
  | some j =>
    have row := congrArg (fun z : State n => z (some j)) null
    change matrix κ s p u (some j) = 0 at row
    cases j using Fin.cases with
    | zero =>
      rwa [matrix_zero,mul_eq_zero_iff_left sound,scalar,zero_sub,neg_eq_zero,
        mul_eq_zero_iff_left axis] at row
    | succ i =>
      rwa [matrix_succ,mul_eq_zero_iff_left sound,scalar,mul_zero,zero_sub,neg_eq_zero,
        mul_eq_zero_iff_left axis] at row

theorem kernel_eq (hk : 0 < κ) (hs : s^2 = 1) (p : State n × (Fin n → ℝ))
    (hp : 0 < p.1 none) :
    LinearMap.ker (matrix κ s p).toLinearMap = Submodule.span ℝ ({pol s p} : Set (State n)) := by
  apply Submodule.ext
  intro v
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  change matrix κ s p v = 0 ↔ ∃ q : ℝ, q • pol s p = v
  constructor
  · intro hv
    obtain ⟨q,eq⟩ := simple hk hs p hp v hv
    exact ⟨q,eq.symm⟩
  · rintro ⟨q,rfl⟩
    rw [map_smul,acoustic hk hs p hp,smul_zero]

end Cusp.Euler
