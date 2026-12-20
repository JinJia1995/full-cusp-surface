import CartesianMeasure
import Cylinder

/-!
# Integrals on a longitudinal slab

Split the spatial coordinates at index zero. The transverse factor is exactly
the period cell used to define cylinder volume. Restricting the longitudinal
integral to a closed interval gives the mass in a Cartesian box.
-/
namespace Cusp.Cartesian
open Set MeasureTheory Strip SimpleWave
noncomputable section

variable {n : ℕ} {R : ℝ}

def joinSpace (n : ℕ) : ℝ × (Fin n → ℝ) ≃ᵐ Point n :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm

theorem joinSpace_zero (z : ℝ × (Fin n → ℝ)) : joinSpace n z 0 = z.1 :=
  Fin.insertNth_apply_same (α := fun _ => ℝ) 0 z.1 z.2

theorem joinSpace_succ (z : ℝ × (Fin n → ℝ)) (i : Fin n) :
    joinSpace n z i.succ = z.2 i := by
  rw [← Fin.succAbove_zero_apply i]
  exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) 0 z.1 z.2 i

variable (hr : 0 < R) (period : Fin n → ℝ) (hp : ∀ i, 0 < period i)

theorem joinSpace_cylinder (t x : ℝ) (y : Icc (0 : Fin n → ℝ) period) :
    Axes.origin e none t + spatial n (joinSpace n (x,y.val)) =
      (axes hr period hp).cylinder t (cylinderIndex hr period (x,y)) := by
  rw [Axes.cylinder, Axes.labelLine, Axes.point, axes_L]
  funext j
  cases j with
  | none => simp [e]
  | some i =>
    cases i using Fin.cases with
    | zero => simp [Axes.origin, longitudinal, cylinderIndex, e, joinSpace_zero]
    | succ i => simp [cylinderIndex, e, joinSpace_succ]

/-- Slicing the box along its longitudinal coordinate gives the truncated
iterated integral on the cylinder. -/
theorem box_integral_eq (a b : Point n) (low : ∀ i : Fin n, a i.succ = 0)
    (high : ∀ i : Fin n, b i.succ = period i) (t : ℝ) (F : Space n → ℝ)
    (cont : Continuous F) :
    (∫ z : Icc a b, F (Axes.origin e none t + spatial n z.val) ∂Cell.cellVolume a b) =
      ∫ x in Icc (a 0) (b 0), ∫ y,
        F ((axes hr period hp).cylinder t (cylinderIndex hr period (x,y))) ∂transverseVolume period := by
  let G : Point n → ℝ := fun z => F (Axes.origin e none t + spatial n z)
  have cG : Continuous G := cont.comp (continuous_const.add (spatial n).continuous)
  have pres : MeasurePreserving (joinSpace n) :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm _
  have pre : joinSpace n ⁻¹' Icc a b = Icc (a 0) (b 0) ×ˢ Icc (0 : Fin n → ℝ) period := by
    ext z
    constructor
    · rintro ⟨h₁,h₂⟩
      exact ⟨⟨by simpa only [joinSpace_zero] using h₁ 0,
        by simpa only [joinSpace_zero] using h₂ 0⟩,
        fun i => by simpa only [joinSpace_succ, low] using h₁ i.succ,
        fun i => by simpa only [joinSpace_succ, high] using h₂ i.succ⟩
    · rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩
      constructor
      · intro i
        cases i using Fin.cases with
        | zero => rwa [joinSpace_zero]
        | succ i => rw [low, joinSpace_succ]; exact h₃ i
      · intro i
        cases i using Fin.cases with
        | zero => rwa [joinSpace_zero]
        | succ i => rw [high, joinSpace_succ]; exact h₄ i
  have int := (pres.integrableOn_comp_preimage (joinSpace n).measurableEmbedding).mpr
    (cG.integrableOn_Icc (a := a) (b := b) (μ := volume))
  rw [pre, Measure.volume_eq_prod] at int
  unfold Cell.cellVolume
  rw [integral_subtype_comap measurableSet_Icc G,
    ← pres.setIntegral_preimage_emb (joinSpace n).measurableEmbedding G, pre,
    Measure.volume_eq_prod, setIntegral_prod (fun z => G (joinSpace n z)) int]
  refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
  rw [← integral_subtype_comap measurableSet_Icc (fun y => G (joinSpace n (x,y)))]
  exact integral_congr_ae (ae_of_all _ fun y => congrArg F (joinSpace_cylinder hr period hp t x y))

/-- The integral of a nonnegative density over one box is bounded by
the integral over the whole cylinder, with constant one. -/
theorem box_integral_le (a b : Point n) (low : ∀ i : Fin n, a i.succ = 0)
    (high : ∀ i : Fin n, b i.succ = period i) (t : ℝ) (F : Space n → ℝ)
    (cont : Continuous F) (pos : ∀ x, 0 ≤ F x)
    (integ : Integrable (fun z => F ((axes hr period hp).cylinder t z))
      (cylinderVolume hr period hp)) :
    (∫ z : Icc a b, F (Axes.origin e none t + spatial n z.val) ∂Cell.cellVolume a b) ≤
      ∫ z, F ((axes hr period hp).cylinder t z) ∂cylinderVolume hr period hp := by
  rw [box_integral_eq hr period hp a b low high t F cont, cylinderVolume_integral hr period hp integ]
  unfold cylinderVolume at integ
  have int := (integ.comp_measurable (cylinderIndex_continuous hr period).measurable).integral_prod_left
  exact setIntegral_le_integral int (ae_of_all _ fun _ => integral_nonneg fun _ => pos _)

end
end Cusp.Cartesian
