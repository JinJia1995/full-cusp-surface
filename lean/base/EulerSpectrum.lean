import EulerKernel

/-!
# The extremal acoustic speeds of isentropic Euler

Subtract the transport speed and measure the difference in units of sound
speed times the length of the normal. The resulting number `s` vanishes
on the transport branch. If it is nonzero, the velocity rows express every
velocity component in terms of the scalar component. The scalar row then
gives `s² = 1`.
-/

namespace Cusp.Euler

noncomputable section

variable {n : ℕ} {κ s : ℝ}

def drift (p : State n × (Fin n → ℝ)) : ℝ :=
  p.1 (some 0) - ∑ i, p.2 i * p.1 (some i.succ)

def principal (κ : ℝ) (p : State n × (Fin n → ℝ)) : State n →L[ℝ] State n :=
  C κ 0 p.1 - ∑ i, p.2 i • C κ i.succ p.1

def Eigenvalue (κ : ℝ) (p : State n × (Fin n → ℝ)) (μ : ℝ) : Prop :=
  ∃ v : State n, v ≠ 0 ∧ principal κ p v = μ • v

theorem eigenvalue_speed_iff (κ s : ℝ) (p : State n × (Fin n → ℝ)) :
    Eigenvalue κ p (speed κ s p) ↔ ∃ v : State n, v ≠ 0 ∧ matrix κ s p v = 0 := by
  unfold Eigenvalue
  refine exists_congr fun v => and_congr_right fun _ => ?_
  change principal κ p v = speed κ s p • v ↔ principal κ p v - speed κ s p • v = 0
  exact sub_eq_zero.symm

theorem spectral_order (hk : 0 < κ) (p : State n × (Fin n → ℝ)) (hp : 0 < p.1 none) :
    speed κ (-1) p < drift p ∧ drift p < speed κ 1 p := by
  have pos := mul_pos (mul_pos hk hp) (len_pos p.2)
  unfold speed drift
  constructor <;> linarith only [pos]

theorem acoustic_eigenvalue (hk : 0 < κ) (hs : s^2 = 1)
    (p : State n × (Fin n → ℝ)) (hp : 0 < p.1 none) : Eigenvalue κ p (speed κ s p) := by
  refine (eigenvalue_speed_iff κ s p).mpr ⟨pol s p, ?_, acoustic hk hs p hp⟩
  intro h
  have hz : pol s p none = 0 := by rw [h, PiLp.zero_apply]
  rw [pol_none, neg_eq_zero] at hz
  simp [hz] at hs

/-- The velocity rows determine the polarization when the normalized
speed is nonzero. In that case the scalar component cannot vanish. -/
theorem normalized_speed_sq (hk : 0 < κ) (hs : s ≠ 0) (p : State n × (Fin n → ℝ))
    (hp : 0 < p.1 none) (v : State n) (hv : v ≠ 0) (null : matrix κ s p v = 0) :
    s ^ 2 = 1 := by
  have sound := (mul_pos hk hp).ne'
  have axis := mul_ne_zero hs (len_pos p.2).ne'
  have row (i : Cartesian.Index n) : matrix κ s p v i = 0 := by rw [null, PiLp.zero_apply]
  have axial := row (some 0)
  rw [matrix_zero, mul_eq_zero_iff_left sound, sub_eq_zero] at axial
  have side (i : Fin n) : -p.2 i * v none = s * len p.2 * v (some i.succ) := by
    have h := row (some i.succ)
    rwa [matrix_succ, mul_eq_zero_iff_left sound, sub_eq_zero] at h
  have scalar : v none ≠ 0 := by
    intro hz
    apply hv
    apply PiLp.ext
    intro j
    rw [PiLp.zero_apply]
    cases j with
    | none => exact hz
    | some j =>
      apply (mul_eq_zero_iff_left axis).mp
      cases j using Fin.cases with
      | zero => exact axial.symm.trans hz
      | succ i => rw [← side i, hz, mul_zero]
  have total :
      s * len p.2 * (∑ i, p.2 i * v (some i.succ)) = -(∑ i, (p.2 i)^2) * v none := by
    rw [Finset.mul_sum, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm, ← side i]
    ring
  have first := row none
  rw [matrix_none, mul_eq_zero_iff_left sound, sub_eq_zero] at first
  apply mul_right_cancel₀ (pow_ne_zero 2 (len_pos p.2).ne')
  apply mul_right_cancel₀ scalar
  calc
    _ = s * len p.2 * (s * len p.2 * v none) := by ring
    _ = s * len p.2 * (v (some 0) - ∑ i, p.2 i * v (some i.succ)) := by rw [first]
    _ = _ := by rw [mul_sub, ← axial, total, len_sq]; ring

theorem spectral_cases (hk : 0 < κ) (p : State n × (Fin n → ℝ)) (hp : 0 < p.1 none)
    {μ : ℝ} (hμ : Eigenvalue κ p μ) :
    μ = speed κ (-1) p ∨ μ = drift p ∨ μ = speed κ 1 p := by
  let s := (μ - drift p) / (κ * p.1 none * len p.2)
  have pos := mul_pos (mul_pos hk hp) (len_pos p.2)
  have repr : μ = speed κ s p := by
    change μ = drift p + s * (κ * p.1 none) * len p.2
    rw [mul_assoc s, show s * (κ * p.1 none * len p.2) = μ - drift p from
      div_mul_cancel₀ _ pos.ne', add_sub_cancel]
  by_cases hs : s = 0
  · right
    left
    simpa only [hs, speed, zero_mul, add_zero, drift] using repr
  rw [repr] at hμ
  obtain ⟨v, hv, null⟩ := (eigenvalue_speed_iff κ s p).mp hμ
  rcases sq_eq_one_iff.mp (normalized_speed_sq hk hs p hp v hv null) with h | h
  · exact Or.inr (Or.inr (h ▸ repr))
  · exact Or.inl (h ▸ repr)

theorem acoustic_extrema (hk : 0 < κ) (p : State n × (Fin n → ℝ)) (hp : 0 < p.1 none) :
    IsLeast {μ | Eigenvalue κ p μ} (speed κ (-1) p) ∧
    IsGreatest {μ | Eigenvalue κ p μ} (speed κ 1 p) := by
  obtain ⟨lo, hi⟩ := spectral_order hk p hp
  have bounds (μ : ℝ) (hμ : Eigenvalue κ p μ) :
      speed κ (-1) p ≤ μ ∧ μ ≤ speed κ 1 p := by
    rcases spectral_cases hk p hp hμ with rfl | rfl | rfl
    · exact ⟨le_rfl, (lo.trans hi).le⟩
    · exact ⟨lo.le, hi.le⟩
    · exact ⟨(lo.trans hi).le, le_rfl⟩
  exact ⟨⟨acoustic_eigenvalue hk (s := -1) (by norm_num) p hp, fun μ h => (bounds μ h).1⟩,
    ⟨acoustic_eigenvalue hk (s := 1) (by norm_num) p hp, fun μ h => (bounds μ h).2⟩⟩

end
end Cusp.Euler
