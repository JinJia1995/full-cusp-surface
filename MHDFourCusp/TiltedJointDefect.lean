import MHDFourCusp.TiltedJointPrincipal
import MHDFourCusp.TiltedMaterialRegular

/-!
# The metric defect of the actual flux

The derivative in each slot of the matrix curve is taken with the
test vector held fixed. Only a first derivative of the physical
metric is required in addition to the chart bounds.
-/
set_option autoImplicit false
set_option maxRecDepth 6800
set_option maxHeartbeats 2700000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp
open PressureRows (HasD Axis D)
open PressureEnergy (Dir vec partialD partial_eq)
open LowerMaterial (apply_le axis_two MetricDerivative)

variable (k : Cut)

def defectWork (α : Word) (x : Point) :=
  let p := k.F x
  let b := (base k.q).curve (k.W α) p
  let S := (base k.q).S p
  k.g x * (ColumnFlux.defect b S (k.Z α x) + ∑ i, ColumnFlux.defect b S (k.Y α x i))

def derivativeCost (A H P : ℝ) := (H+A) * symbolCost P
def defectCost (L P A B H : ℝ) := 2*L * (B*(12 * derivativeCost A H P))

variable {k} {x : Point} {m ε M L c P A B K C H : ℝ}
namespace Core
variable (h : k.Core x m ε M L c P A B K C)
include h

theorem matrix_partial (hf : MetricDerivative k.G (k.F x) (H*ε))
    (j : Dir) (w : State) :
    |partialD j (matrix k.q j) (k.F x) w w| ≤ derivativeCost A H P * ε * ‖w‖^2 := by
  let p := k.F x
  let U := fun z => ColumnFlux.principal (Top.c k.q z) j w
  obtain ⟨v,hv,hu,hd⟩ := h.principal_derivative j w
  have hm := h.matrix_C1 j
  have ha : DifferentiableAt ℝ (Top.A k.q) p := h.transport.frame.A.differentiableAt le_rfl
  have ha' : HasD p (vec j) (Top.A k.q) (partialD j (Top.A k.q) p) :=
    ⟨ha,(partial_eq ha j).symm⟩
  have hM : HasD p (vec j) (matrix k.q j) (partialD j (matrix k.q j) p) :=
    ⟨hm.differentiableAt le_rfl,(partial_eq (hm.differentiableAt le_rfl) j).symm⟩
  have hw := HasD.const p (vec j) w
  have he := ((hM.apply hw).apply hw).unique ((ha'.apply hw).apply hv)
  simp only [map_zero,add_zero] at he
  rw [he,← Real.norm_eq_abs]
  have hr : ‖partialD j (Top.A k.q) p‖ ≤ H*ε := hf j
  have hb : ‖Top.A k.q p‖ ≤ A := h.transport.metric
  refine (norm_add_le_of_le (apply_le (apply_le hr (le_refl ‖w‖)) hu)
    (apply_le (apply_le hb (le_refl ‖w‖)) hd)).trans_eq ?_
  unfold derivativeCost
  ring

theorem defect_vector (hf : MetricDerivative k.G (k.F x) (H*ε))
    (α : Word) (w : State) :
    let p := k.F x
    |ColumnFlux.defect ((base k.q).curve (k.W α) p) ((base k.q).S p) w| ≤
      4 * derivativeCost A H P * ε * ‖w‖^2 := by
  intro p
  let F := fun j => partialD j (matrix k.q j) p w w
  change |F .t + F .a + ∑ i, F (.y i)| ≤ _
  refine ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (h.matrix_partial hf .t w) (h.matrix_partial hf .a w)))
    ((Finset.abs_sum_le_sum_abs _ _).trans (axis_two fun i => h.matrix_partial hf (.y i) w)))).trans_eq ?_
  ring

theorem defect (hH : 0 ≤ H) (hf : MetricDerivative k.G (k.F x) (H*ε)) (α : Word) :
    |k.defectWork α x| ≤ defectCost L P A B H * ε/m * k.highFlux α .t x := by
  have hP := zero_le_one.trans h.transport.coeff.one
  have hA : 0 ≤ A := (norm_nonneg (Top.A k.q (k.F x))).trans h.transport.metric
  have hB := h.transport.bound.nonneg
  have he := h.transport.positive
  have hC : 0 ≤ derivativeCost A H P := by unfold derivativeCost symbolCost; positivity
  have hb : |k.g x| ≤ B := h.transport.bound.lapse
  let b := (base k.q).curve (k.W α) (k.F x)
  let S := (base k.q).S (k.F x)
  have hc (w : State) (hw : ‖w‖ ≤ k.radius α x) :
      |ColumnFlux.defect b S w| ≤ 4*derivativeCost A H P*ε*(k.radius α x)^2 :=
    (h.defect_vector hf α w).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg w) hw 2) (by positivity))
  have hz := hc (k.Z α x) (norm_fst_le (k.Z α x,k.Y α x))
  have hy (i : Axis) := hc (k.Y α x i)
    ((norm_le_pi_norm (k.Y α x) i).trans (norm_snd_le (k.Z α x,k.Y α x)))
  unfold defectCost
  rw [mul_assoc (2*L)]
  apply h.charge α (by positivity)
  unfold defectWork
  dsimp only
  rw [abs_mul]
  refine (mul_le_mul hb ((abs_add_le _ _).trans (add_le_add hz
    ((Finset.abs_sum_le_sum_abs _ _).trans (axis_two hy)))) (abs_nonneg _) hB).trans_eq ?_
  ring

end Core
end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.Core.defect
