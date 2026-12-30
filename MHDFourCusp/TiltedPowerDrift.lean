import TimePoint

/-! A power loss in the controlled energy does not impose the same
threshold on raw and spacing-weighted derivative slots. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Set

/-- Use one fixed norming functional for the endpoint increment. The
path need only have right derivatives, and a minimizing label need
not be differentiable. -/
theorem power_drift {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {m : ℝ → ℝ} {f : ℝ → V} {a b c K p : ℝ}
    (clock : Time.Clock m a b c) (hK : 0 ≤ K) (hp : p < 1)
    (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ico a b, ∃ v, HasDerivWithinAt f v (Ici t) t ∧
      ‖v‖ ≤ K * m t ^ (-p)) :
    ‖f b - f a‖ ≤ Time.potential p K c (m a) - Time.potential p K c (m b) := by
  obtain ⟨φ,hφ,he⟩ := exists_dual_vector'' ℝ (f b-f a)
  change φ (f b-f a) = ‖f b-f a‖ at he
  rw [← he,map_sub]
  apply Time.additive clock hp hK (φ.continuous.comp_continuousOn hf)
  intro t ht
  obtain ⟨v,hv,h⟩ := hd t ht
  refine ⟨φ v,φ.hasFDerivAt.comp_hasDerivWithinAt t hv,?_⟩
  calc
    φ v ≤ |φ v| := le_abs_self _
    _ = ‖φ v‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖φ‖ * ‖v‖ := φ.le_opNorm v
    _ ≤ ‖v‖ := mul_le_of_le_one_left (norm_nonneg _) hφ
    _ ≤ _ := h

/-- The energy envelope may grow like `m⁻ᵅ`; the drift exponent is
`β+α/2`, not `α+β`. Use β=0 only for a slot controlled without
spacing loss. The estimate makes no claim that the envelope follows
from the MHD evolution. -/
theorem power_drift_from_envelope {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {m E : ℝ → ℝ} {f : ℝ → V} {a b c C E₀ α β : ℝ}
    (clock : Time.Clock m a b c) (hC : 0 ≤ C) (hE₀ : 0 ≤ E₀)
    (hp : β+α/2 < 1) (hf : ContinuousOn f (Icc a b))
    (hE : ∀ t ∈ Ico a b, E t ≤ E₀ * (m a / m t) ^ α)
    (hd : ∀ t ∈ Ico a b, ∃ v, HasDerivWithinAt f v (Ici t) t ∧
      ‖v‖ ≤ C * m t ^ (-β) * Real.sqrt (E t)) :
    let p := β+α/2
    let K := C * Real.sqrt E₀ * m a ^ (α/2)
    ‖f b-f a‖ ≤ Time.potential p K c (m a) - Time.potential p K c (m b) := by
  have hma := clock.pos a (left_mem_Icc.mpr clock.ordered)
  dsimp only
  apply power_drift clock (by positivity) hp hf
  intro t ht
  obtain ⟨v,hv,h⟩ := hd t ht
  have hm := clock.pos t (Ico_subset_Icc_self ht)
  have hroot : Real.sqrt (E₀*(m a/m t)^α) =
      Real.sqrt E₀ * (m a ^ (α/2) * m t ^ (-(α/2))) := by
    rw [Real.sqrt_mul hE₀, Real.sqrt_eq_rpow ((m a/m t)^α),
      ← Real.rpow_mul (div_nonneg hma.le hm.le), mul_one_div,
      Real.div_rpow hma.le hm.le, Real.rpow_neg hm.le, div_eq_mul_inv]
  refine ⟨v,hv,h.trans ?_⟩
  calc
    _ ≤ C * m t ^ (-β) * (Real.sqrt E₀ * (m a ^ (α/2) * m t ^ (-(α/2)))) := by
      rw [← hroot]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hE t ht)) (by positivity)
    _ = (C * Real.sqrt E₀ * m a ^ (α/2)) * (m t ^ (-β) * m t ^ (-(α/2))) := by ring
    _ = _ := by rw [← Real.rpow_add hm, show -β + -(α/2) = -(β+α/2) by ring]

/-- At a positive-spacing stopping sequence even a power-growth
envelope supplies a single finite restart budget. This cap is not
uniform as the stopping floor tends to zero. -/
theorem energy_cap_at_positive_floor {E E₀ m₀ m mₛ α : ℝ}
    (hE₀ : 0 ≤ E₀) (hm₀ : 0 ≤ m₀) (hmₛ : 0 < mₛ) (hm : mₛ ≤ m)
    (hα : 0 ≤ α) (h : E ≤ E₀*(m₀/m)^α) :
    E ≤ E₀*(m₀/mₛ)^α := by
  have hq := div_le_div_of_nonneg_left hm₀ hmₛ hm
  exact h.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (div_nonneg hm₀ (hmₛ.le.trans hm)) hq hα) hE₀)

end MHDFourCusp.MHD.PressureWord.Top

#print axioms MHDFourCusp.MHD.PressureWord.Top.power_drift_from_envelope


#print axioms MHDFourCusp.MHD.PressureWord.Top.energy_cap_at_positive_floor
