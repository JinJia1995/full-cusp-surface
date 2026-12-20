import EulerComponents

/-!
# Multiplicity of the transport speed in isentropic Euler

At the transport speed the velocity rows force the scalar variation
to vanish. The scalar row states that the velocity variation is
tangent to the wave front. Its transverse components can thus be
prescribed freely, and they determine the longitudinal component.
-/
namespace Cusp.Euler
open Cartesian
noncomputable section

variable {n : ℕ} {κ : ℝ}

theorem transport_kernel (hk : 0 < κ) (p : State n × (Fin n → ℝ)) (hp : 0 < p.1 none)
    (v : State n) :
    v ∈ LinearMap.ker (matrix κ 0 p).toLinearMap ↔
      v none = 0 ∧ v (some 0) = ∑ i, p.2 i * v (some i.succ) := by
  have sound := (mul_pos hk hp).ne'
  rw [LinearMap.mem_ker]
  change matrix κ 0 p v = 0 ↔ _
  constructor
  · intro h
    have rows := PiLp.ext_iff.mp h
    have scalar := rows none
    have axis := rows (some 0)
    rw [matrix_none,PiLp.zero_apply,mul_eq_zero_iff_left sound,
      zero_mul,zero_mul,sub_zero,sub_eq_zero] at scalar
    rw [matrix_zero,PiLp.zero_apply,mul_eq_zero_iff_left sound,zero_mul,zero_mul,sub_zero] at axis
    exact ⟨axis,scalar⟩
  · rintro ⟨scalar,tangent⟩
    apply PiLp.ext
    intro i
    rw [matrix_component,scalar,tangent,sub_self,PiLp.zero_apply]
    simp

/-- Recover the missing velocity component from tangency to the graph. -/
def transportMode (k w : Fin n → ℝ) : State n :=
  (EuclideanSpace.equiv (Index n) ℝ).symm
    (Option.elim' 0 (Fin.cases (∑ i, k i * w i) w))

def transportEquiv (hk : 0 < κ) (p : State n × (Fin n → ℝ)) (hp : 0 < p.1 none) :
    LinearMap.ker (matrix κ 0 p).toLinearMap ≃ₗ[ℝ] (Fin n → ℝ) where
  toFun v i := v.val (some i.succ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w := ⟨transportMode p.2 w,(transport_kernel hk p hp _).mpr ⟨rfl,rfl⟩⟩
  left_inv v := by
    obtain ⟨scalar,tangent⟩ := (transport_kernel hk p hp _).mp v.property
    apply Subtype.ext
    apply PiLp.ext
    intro i
    cases i with
    | none => exact scalar.symm
    | some i =>
      cases i using Fin.cases with
      | zero => exact tangent.symm
      | succ j => rfl
  right_inv _ := rfl

theorem transport_finrank (hk : 0 < κ) (p : State n × (Fin n → ℝ)) (hp : 0 < p.1 none) :
    Module.finrank ℝ (LinearMap.ker (matrix κ 0 p).toLinearMap) = n := by
  rw [(transportEquiv hk p hp).finrank_eq,Module.finrank_pi,Fintype.card_fin]

end
end Cusp.Euler
