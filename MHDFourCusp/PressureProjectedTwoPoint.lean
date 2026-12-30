import MHDFourCusp.PressureErrorLinear
import MHDFourCusp.PressureCoreForcingGlobal

/-! Two fixed samples for the actual MHD commutator. The samples use
the same state map and gradient, not graphs at two different amplitudes. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.CoreProjection
open Cusp
open PressureRows (Eigen)
open scoped ContDiff

def poleCoeff (ε : ℝ) := ((ε-1)*(ε-2))/(2*ε)

theorem poleCoeff_bounds {ε : ℝ} (he : 0 < ε) (hε : ε ≤ 1) :
    0 ≤ poleCoeff ε ∧ poleCoeff ε ≤ ε⁻¹ := by
  have h₁ : 0 ≤ 1-ε := by linarith only [hε]
  have h₂ : 0 ≤ 2-ε := by linarith only [hε]
  have hden : 0 < 2*ε := mul_pos zero_lt_two he
  have hh : (1-ε)*(2-ε) ≤ 2 := by
    calc
      _ ≤ (1:ℝ)*2 := mul_le_mul (by linarith only [he]) (by linarith only [he]) h₂ zero_le_one
      _ = _ := one_mul _
  rw [poleCoeff, show (ε-1)*(ε-2) = (1-ε)*(2-ε) by ring]
  refine ⟨div_nonneg (mul_nonneg h₁ h₂) hden.le,(div_le_iff₀ hden).mpr ?_⟩
  calc
    _ ≤ 2 := hh
    _ = ε⁻¹ * (2*ε) := by field_simp [he.ne'] <;> ring

theorem projected_operator_two_point (e : Eigen) {ε : ℝ} (he : ε ≠ 0) :
    projectedOp (e.scaled ε) = fun z =>
      (2-ε) • projectedOp (e.scaled 1) z + (ε-1) • projectedOp (e.scaled 2) z +
        poleCoeff ε • badOp e z := by
  have hd : poleCoeff ε = ε⁻¹ - ((2-ε)+(ε-1)*(1/2)) := by
    unfold poleCoeff
    field_simp [he] <;> ring
  funext z
  rw [hd, projected_decomposition_global he]
  unfold regularOp
  module

theorem projected_forcing_two_point (e : Eigen) {ε : ℝ} (he : ε ≠ 0) :
    projectedForceAt (e.scaled ε) = fun z =>
      (2-ε) • projectedForceAt (e.scaled 1) z + (ε-1) • projectedForceAt (e.scaled 2) z := by
  funext z
  unfold projectedForceAt
  rw [forcing_fixed_global he, forcing_fixed_global (by norm_num : (1:ℝ) ≠ 0),
    forcing_fixed_global (by norm_num : (2:ℝ) ≠ 0)]
  module

/-- The two fixed coefficient samples use one unchanged pressure state. -/
theorem projected_error_two_point {e : Eigen} {S : Point → Q} {x : Point} {ε : ℝ}
    (he : ε ≠ 0) (hS : ContDiffAt ℝ ∞ S x)
    (hr : (symbols e).RegularAt (S x)) (α : Word) :
    error α (projectedOp (e.scaled ε)) (projectedForceAt (e.scaled ε)) S x =
      (2-ε) • error α (projectedOp (e.scaled 1)) (projectedForceAt (e.scaled 1)) S x +
      (ε-1) • error α (projectedOp (e.scaled 2)) (projectedForceAt (e.scaled 2)) S x -
      poleCoeff ε • terms 1 α (badOp e ∘ S) (gradient S) x := by
  let A₁ := projectedOp (e.scaled 1)
  let A₂ := projectedOp (e.scaled 2)
  let f₁ := projectedForceAt (e.scaled 1)
  let f₂ := projectedForceAt (e.scaled 2)
  let d := poleCoeff ε
  let B := badOp e
  let a := 2-ε
  let b := ε-1
  have h₁ : (symbols (e.scaled 1)).RegularAt (S x) := regular_fixed hr 1
  have h₂ : (symbols (e.scaled 2)).RegularAt (S x) := regular_fixed hr 2
  have hA₁ : ContDiffAt ℝ ∞ (A₁ ∘ S) x := (projectedOp_smooth h₁).comp x hS
  have hA₂ : ContDiffAt ℝ ∞ (A₂ ∘ S) x := (projectedOp_smooth h₂).comp x hS
  have hf₁ : ContDiffAt ℝ ∞ (f₁ ∘ S) x := (projectedForceAt_smooth h₁).comp x hS
  have hf₂ : ContDiffAt ℝ ∞ (f₂ ∘ S) x := (projectedForceAt_smooth h₂).comp x hS
  have hB : ContDiffAt ℝ ∞ (B ∘ S) x := (badOp_smooth hr).comp x hS
  have hz : ContDiffAt ℝ ∞ ((fun _ : Q => (0:Out)) ∘ S) x := contDiffAt_const
  rw [projected_operator_two_point e he, projected_forcing_two_point e he]
  change error α (fun z => a • A₁ z + b • A₂ z + d • B z) (fun z => a • f₁ z + b • f₂ z) S x =
    a • error α A₁ f₁ S x + b • error α A₂ f₂ S x -
      d • terms 1 α (B ∘ S) (gradient S) x
  have ht := error_add_operator
    (A := fun z => a • A₁ z + b • A₂ z) (B := fun z => d • B z)
    (f := fun z => a • f₁ z + b • f₂ z) (g := fun _ => (0:Out))
    ((hA₁.const_smul a).add (hA₂.const_smul b)) (hB.const_smul d)
    ((hf₁.const_smul a).add (hf₂.const_smul b)) hz α
  simp only [add_zero] at ht
  have hs := error_add_operator (q := S) (A := fun z => a • A₁ z)
    (B := fun z => b • A₂ z) (f := fun z => a • f₁ z) (g := fun z => b • f₂ z)
    (hA₁.const_smul a) (hA₂.const_smul b) (hf₁.const_smul a) (hf₂.const_smul b) α
  rw [ht, hs, error_smul_operator (q := S) (A := A₁) (f := f₁) hA₁ hf₁ a α,
    error_smul_operator (q := S) (A := A₂) (f := f₂) hA₂ hf₂ b α]
  have hrB := error_smul_operator hB hz d α
  simp only [smul_zero] at hrB
  rw [hrB, error_no_forcing, smul_neg, sub_eq_add_neg]

end MHDFourCusp.MHD.PressureWord.CoreProjection

#print axioms MHDFourCusp.MHD.PressureWord.CoreProjection.projected_error_two_point
#print axioms MHDFourCusp.MHD.PressureWord.CoreProjection.poleCoeff_bounds
