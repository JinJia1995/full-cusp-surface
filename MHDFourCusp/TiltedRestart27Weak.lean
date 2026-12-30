import MHDFourCusp.RestartSeed
import FriedrichsLocalLift
import FriedrichsScaledOperator
import SobolevData

/-!
# Integer Sobolev data on the physical two-torus

Each spatial word is an L² class on ℝ × (ℝ/2πℤ)². The derivative
identities hold in distributions on the cover, so tests can cross any
period seam. The transverse Haar measure has total mass (2π)². There is
no longitudinal support requirement or regularization hypothesis.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.Sobolev
open Cusp Set Filter Topology MeasureTheory
open PressureEnergy (Space)
open LocalConstruction (Cylinder3 L2Cylinder cover3 coordinates3
  covered_transverse_cell_preserves locallyIntegrable_cover3)
open scoped ContDiff InnerProductSpace

def length : ℝ := 2*Real.pi

theorem length_pos : 0 < length := mul_pos two_pos Real.pi_pos

scoped instance lengthFact : Fact (0 < length) := ⟨length_pos⟩

abbrev TorusCylinder := Cylinder3 length length
abbrev Mode := L2Cylinder length length State
abbrev Jets := List (Fin 3) → Mode

def quotient : Space → TorusCylinder := cover3

def lift (v : Mode) : Space → State := ⇑v ∘ quotient

/-- The test functions in WeakPartial are compactly supported on the
entire cover, with the unconstrained longitudinal coordinate included. -/
def Weak (N : ℕ) (J : Jets) : Prop :=
  ∀ α : List (Fin 3), α.length < N → ∀ j : Fin 3,
    Cartesian.WeakPartial (n := 2) (lift (J α)) (lift (J (α++[j]))) (spatialAxis j)

def Solenoidal (J : Jets) : Prop :=
  ∀ᵐ x : Space ∂volume, ∑ j : Fin 3, lift (J [j]) x (mag j) = 0

def sizeSq (N : ℕ) (J : Jets) : ℝ := ∑ i : Orders N, ‖J (List.ofFn i.2)‖^2

theorem sizeSq_nonneg (N : ℕ) (J : Jets) : 0 ≤ sizeSq N J :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem cover_measure : MeasurePreserving quotient (volume.restrict cylinder) volume := by
  have eq : cylinder = coordinates3 ⁻¹'
      (univ ×ˢ (Icc (0:ℝ) (0+length) ×ˢ Icc (0:ℝ) (0+length))) := by
    ext z
    change (∀ j : Fin 2, z j.succ ∈ Icc 0 length) ↔
      z 0 ∈ (univ : Set ℝ) ∧ z 1 ∈ Icc 0 (0+length) ∧ z 2 ∈ Icc 0 (0+length)
    rw [zero_add]
    constructor
    · intro h
      exact ⟨mem_univ _,h 0,h 1⟩
    · intro h j
      fin_cases j
      · exact h.2.1
      · exact h.2.2
  rw [eq]
  exact covered_transverse_cell_preserves 0 0

theorem lift_locally (v : Mode) : LocallyIntegrable (lift v) volume :=
  locallyIntegrable_cover3 (Lp.memLp v)

theorem lift_square (v : Mode) : MemLp (lift v) 2 (volume.restrict cylinder) :=
  (Lp.memLp v).comp_measurePreserving cover_measure

theorem lift_integral (v : Mode) : (∫ z in cylinder, ‖lift v z‖^2) = ‖v‖^2 := by
  have h := integral_map_of_stronglyMeasurable (μ := volume.restrict cylinder) cover_measure.measurable
    ((Lp.stronglyMeasurable v).measurable.norm.pow_const (2 : ℕ)).stronglyMeasurable
  rw [cover_measure.map_eq] at h
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]
  exact h.symm

theorem lift_periods (v : Mode) : GraphStep.Periods (lift v) := by
  intro j z
  have eq : quotient (z+(2*Real.pi) • (Pi.single j.succ 1 : Space)) = quotient z := by
    change quotient (z+length • (Pi.single j.succ 1 : Space)) = quotient z
    fin_cases j <;> simp [quotient,cover3,Pi.single_apply,AddCircle.coe_add]
  exact congrArg (⇑v) eq

theorem lift_sub (v w : Mode) : lift (v-w) =ᵐ[volume.restrict cylinder] lift v - lift w :=
  cover_measure.quasiMeasurePreserving.ae (Lp.coeFn_sub v w)

theorem lift_unique {v w : Mode} (h : lift v =ᵐ[volume] lift w) : v = w := by
  have zero : lift (v-w) =ᵐ[volume.restrict cylinder] 0 := by
    filter_upwards [lift_sub v w,ae_restrict_of_ae h] with z hz he
    rw [hz,Pi.sub_apply,he,sub_self]; rfl
  have eq : ‖v-w‖^2 = 0 := by
    rw [← lift_integral]
    apply integral_eq_zero_of_ae
    filter_upwards [zero] with z hz
    simp [hz]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp eq))

theorem Weak.unique {N : ℕ} {J K : Jets} (hJ : Weak N J) (hK : Weak N K)
    (base : lift (J []) =ᵐ[volume] lift (K [])) :
    ∀ α : List (Fin 3), α.length ≤ N → J α = K α := by
  intro α hα
  induction α using List.reverseRecOn with
  | nil => exact lift_unique base
  | append_singleton α j ih =>
    have hl : α.length < N := by simp at hα; omega
    exact lift_unique ((hJ α hl j).unique (hK α hl j)
      (EventuallyEq.of_eq (congrArg lift (ih hl.le))) (lift_locally _) (lift_locally _))

theorem size_unique {N : ℕ} {J K : Jets} (hJ : Weak N J) (hK : Weak N K)
    (base : lift (J []) =ᵐ[volume] lift (K [])) : sizeSq N J = sizeSq N K := by
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [hJ.unique hK base (List.ofFn i.2) (by rw [List.length_ofFn]; exact Nat.le_of_lt_succ i.1.isLt)]

end MHDFourCusp.MHD.CartesianEnergy.Sobolev
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.Sobolev.cover_measure
#print axioms MHDFourCusp.MHD.CartesianEnergy.Sobolev.lift_integral
#print axioms MHDFourCusp.MHD.CartesianEnergy.Sobolev.Weak.unique
