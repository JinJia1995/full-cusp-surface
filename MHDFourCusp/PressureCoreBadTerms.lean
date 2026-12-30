import MHDFourCusp.PressureCoreProjection

/-! In every bad term, the extra derivative is in the normal slot. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.CoreProjection
open Cusp
open PressureRows (Eigen Chart)
open scoped ContDiff

def vSlot : Q →L[ℝ] State :=
  (ContinuousLinearMap.fst ℝ State PressureRows.Bundle).comp
    ((ContinuousLinearMap.snd ℝ (Normal.Geometry (Fin 2)) H).comp
      (ContinuousLinearMap.snd ℝ State ((Normal.Geometry (Fin 2)) × H)))

def badScalar (e : Eigen) (z : Q) : ℝ :=
  let c := (symbols e).coeff z
  c.J * c.σ

def hSlot : Q →L[ℝ] H :=
  (ContinuousLinearMap.snd ℝ (Normal.Geometry (Fin 2)) H).comp
    (ContinuousLinearMap.snd ℝ State ((Normal.Geometry (Fin 2)) × H))

def speedByResidual (e : Eigen) (z : Q) : H →L[ℝ] ℝ :=
  let c := (symbols e).coeff z
  let A := c.M.comp (ContinuousLinearMap.fst ℝ State PressureRows.Bundle)
  let D := ∑ i : Fin 2, (c.D i).comp
    ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ State PressureRows.Bundle))
  (-c.J) • c.ℓ.comp (A+D)

theorem badScalar_at (e : Eigen) (z : Q) :
    badScalar e z = speedByResidual e z (hSlot z) := by
  simp only [badScalar, speedByResidual, hSlot, Normal.Symbols.coeff_σ,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Normal.Symbols.coeff_J]
  ring <;> rfl

theorem badScalar_jet {q : Chart} {x : Point} {e : Eigen} (h : Smooth q x)
    (hs : ContDiffAt ℝ ∞ (speedByResidual e) (state q x)) (β : Word) :
    jet β (badScalar e ∘ state q) x =
      terms 0 β (speedByResidual e ∘ state q) (hSlot ∘ state q) x := by
  rw [show badScalar e ∘ state q = (fun y => speedByResidual e (state q y) (hSlot (state q y)))
    from funext fun y => badScalar_at e (state q y)]
  exact leibniz (hs.comp x h.packed) (hSlot.contDiff.contDiffAt.comp x h.packed) β

theorem normal_input {q : Chart} {x : Point} (h : Smooth q x) (γ : Word) :
    vNormal (jet γ (gradient (state q)) x) = vSlot (jet (normalIndex :: γ) (state q) x) := by
  change vSlot (jet γ (gradient (state q)) x normalIndex) = _
  rw [jet_gradient h.packed, jet_cons]

theorem bad_term {q : Chart} {x : Point} {e : Eigen}
    (h : Smooth q x) (hr : (symbols e).RegularAt (state q x)) (β γ : Word) :
    jet β (badOp e ∘ state q) x (jet γ (gradient (state q)) x) =
      (jet β (badScalar e ∘ state q) x • vSlot (jet (normalIndex :: γ) (state q) x), 0) := by
  let I : ℝ →L[ℝ] (Grad Q →L[ℝ] Out) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (vNormal.prod 0)
  have hs : ContDiffAt ℝ ∞ (badScalar e ∘ state q) x :=
    (hr.smooth.J.mul hr.smooth.σ).comp x h.packed
  change jet β (fun y => I ((badScalar e ∘ state q) y)) x _ = _
  rw [jet_linear hs I β]
  simp only [I, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.zero_apply]
  rw [normal_input h]
  exact Prod.ext rfl (smul_zero _)

end MHDFourCusp.MHD.PressureWord.CoreProjection

#print axioms MHDFourCusp.MHD.PressureWord.CoreProjection.bad_term
#print axioms MHDFourCusp.MHD.PressureWord.CoreProjection.badScalar_jet
