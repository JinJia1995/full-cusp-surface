import MHDFourCusp.TiltedCollarScale
import MHDFourCusp.PressureEigenScale

/-!
# Dividing by the actual pressure derivative in a shrinking collar

Normalize the denominator at each sample by multiplying by the
*constant* J of that sample. It is identically one at the base points.
Its differentiated words, and those of the similarly normalized
numerators, have the required power reserve 17 k ≥ 8(k+1)+1 for k ≥ 1.
Only the first derivatives of the graph at the sample points are needed.
-/
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 7500
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
open Cusp Set Filter Topology
open PressureRows (D Chart Eigen db label)
open Ordinary (Bound SmoothJetBound)
open scoped ContDiff

variable {S : Type} {g : S → Chart} {z : S → Point} {ε : S → ℝ}
  {N : ℕ} {B : ℝ} {e : Eigen}

structure Micro (g : S → Chart) (z : S → Point) (ε : S → ℝ) (e : Eigen) (N : ℕ) (B : ℝ) : Prop where
  size : ∀ p, ε p ∈ Ioc (0:ℝ) 1
  row : ∀ p, (g p).e = e.scaled (ε p)
  regular : ∀ p, Smooth (g p) (z p)
  cost : 0 ≤ B
  first : ∀ p (i : Index), |D (Cartesian.e i) (g p).Φ (z p)| ≤ B
  physical : ∀ p (α : Word), α.length ≤ N+1 →
    ‖jet α (g p).u ((g p).graph (z p))‖ ≤ B/(ε p)^(8*α.length)

def ray (g : S → Chart) (z : S → Point) (ε : S → ℝ) (p : S) :=
  zoom ((g p).graph (z p)) ((ε p)^17)

namespace Micro
variable (h : Micro g z ε e N B)
include h

theorem J_bound : Bound (fun p => (g p).J (z p)) :=
  ⟨B,h.cost,fun p => (Real.norm_eq_abs _).trans_le (h.first p (some 0))⟩

theorem J_const :
    SmoothJetBound (fun _ : S => (0:Point)) N (fun p _ => (g p).J (z p)) :=
  Ordinary.SmoothJetBound.const_family h.J_bound


theorem pressure (i : Index) :
    SmoothJetBound (fun _ : S => (0:Point)) N
      (fun p y => ((g p).J (z p) / ε p) • e.ℓ (step i (g p).u (ray g z ε p y))) := by
  let X := fun p => (g p).graph (z p)
  let F := fun p y => e.ℓ (step i (g p).u y)
  have sm (p : S) : ContDiffAt ℝ ∞ (F p) (X p) :=
    e.ℓ.contDiff.contDiffAt.comp _ (step_smooth (h.regular p).physical i)
  change Scaled X (fun p => (g p).J (z p)/ε p) (fun p => ε p^17) N F
  apply scaled_of_words sm
  intro α ha
  by_cases pos : 0 < α.length
  · have hB := h.cost
    refine ⟨B*(‖e.ℓ‖*B),by positivity,fun p => ?_⟩
    have he := (h.size p).1
    have hj : 0 < (g p).J (z p) := (h.regular p).valid.positive
    have hj' : (g p).J (z p) ≤ B := (le_abs_self _).trans (h.first p (some 0))
    have raw := h.physical p (i::α) (by simpa using ha)
    rw [jet_cons,List.length_cons] at raw
    have norm : ‖jet α (F p) (X p)‖ ≤ ‖e.ℓ‖ * (B/(ε p)^(8*(α.length+1))) := by
      dsimp only [F,X]
      rw [jet_linear (step_smooth (h.regular p).physical i) e.ℓ]
      exact (e.ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left raw (norm_nonneg _))
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),← pow_mul]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one he.le (h.size p).2 (by omega : 8*(α.length+1)+1 ≤ 17*α.length))
      (by positivity)) norm (norm_nonneg _) (by positivity)).trans ?_
    rw [pow_succ]
    calc
      _ = (g p).J (z p)*(‖e.ℓ‖*B) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hj' (by positivity)
  have empty : α = [] := List.length_eq_zero_iff.mp (by omega)
  subst α
  let c := label (Cartesian.e i)
  have hB := h.cost
  refine ⟨B*|c|+(B+|c|),by positivity,fun p => ?_⟩
  change ‖((g p).J (z p)/ε p * (ε p^17)^0) • F p (X p)‖ ≤ _
  rw [pow_zero,mul_one,Real.norm_eq_abs,smul_eq_mul]
  have hj : |(g p).J (z p)| ≤ B := h.first p (some 0)
  have eq := Chart.graphSlope_eq (h.regular p).valid (Cartesian.e i)
  have slope : |(g p).graphSlope (Cartesian.e i) (X p)| ≤ B+|c| := by
    dsimp only [X]
    rw [eq]
    exact (abs_sub _ _).trans (add_le_add (h.first p i) le_rfl)
  have v : (g p).J (z p)/ε p * F p (X p) =
      (g p).J (z p)*c - (g p).graphSlope (Cartesian.e i) (X p) := by
    dsimp only [X]
    rw [Chart.graphSlope,Chart.normalLabel_inv (h.regular p).valid,div_inv_eq_mul,h.row p]
    change _ = _ - (c - (ε p)⁻¹ * F p ((g p).graph (z p))) * _
    rw [div_eq_mul_inv]
    ring
  rw [v]
  exact (abs_sub _ _).trans (add_le_add (by rw [abs_mul]; gcongr) slope)

theorem inverse :
    SmoothJetBound (fun _ : S => (0:Point)) N
      (fun p y => ((g p).J (z p) * (g p).normalLabel (ray g z ε p y))⁻¹) := by
  have hh : SmoothJetBound (fun _ : S => (0:Point)) N
      (fun p y => (g p).J (z p) * (g p).normalLabel (ray g z ε p y)) := by
    apply (h.pressure (some 0)).germ
    intro p
    filter_upwards [] with y
    rw [Chart.normalLabel,h.row p,smul_eq_mul,div_eq_mul_inv,mul_assoc]
    rfl
  apply hh.inv (a := 1) (b := 1) zero_lt_one
  intro p
  simp only [ray,zoom_zero,Chart.normalLabel_inv (h.regular p).valid,
    mul_inv_cancel₀ (h.regular p).valid.positive.ne',Set.mem_Icc,le_refl,and_self]

theorem slopes : Slopes (fun p => (g p).graph (z p)) (fun p => ε p^17) N g := by
  intro i
  let a := Cartesian.e i
  have num := (h.J_const.smul (Ordinary.SmoothJetBound.const (label a))).sub (h.pressure i)
  apply (h.inverse.smul num).germ
  intro p
  filter_upwards [] with y
  let v := ray g z ε p y
  change (g p).graphSlope a v = ((g p).J (z p) * (g p).normalLabel v)⁻¹ •
    ((g p).J (z p) • label a - ((g p).J (z p)/ε p) • e.ℓ (step i (g p).u v))
  rw [Chart.graphSlope]
  have eq : (g p).e.ℓ (D a (g p).u v) = (ε p)⁻¹ * e.ℓ (step i (g p).u v) := by
    rw [h.row p]; rfl
  rw [eq,smul_eq_mul,smul_eq_mul,smul_eq_mul,div_eq_mul_inv,div_eq_mul_inv,mul_inv]
  have hj := (h.regular p).valid.positive.ne'
  rw [mul_assoc ((g p).J (z p)) (ε p)⁻¹,← mul_sub,
    mul_comm ((g p).J (z p))⁻¹, mul_assoc, inv_mul_cancel_left₀ hj,mul_comm]

end Micro
end MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Collar.Micro.slopes
