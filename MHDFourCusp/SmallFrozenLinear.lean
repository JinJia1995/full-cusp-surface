import MHDFourCusp.SmallFrozenPrincipal
import MHDFourCusp.SmallFrozenForcing

/-!
# Differentiation with the first derivatives fixed

For a variation a of the normalized state columns the physical
variation is ε a. We differentiate the identities for the original
rows along this variation. The factor ε on the input cancels exactly
one power from each output. No derivative of the first jet appears.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.SmallFrozen
open Cusp
open PressureRows (Eigen HasD)

variable {ε : ℝ} {z : Q} {e : Eigen} {η ξ : Grad Q}

def atColumns (z : Q) (a : H) : Q := (z.1,z.2.1,a)

def fixed (e : Eigen) (z : Q) (ξ : Grad Q) (a : H) : Block :=
  StripNorm.Frozen.residual (symbols e) none normalIndex sideIndex (atColumns z a,ξ)

def outMap (ε : ℝ) : Block →L[ℝ] Block :=
  let X := PressureRows.Bundle × PressureRows.Slopes
  let snd := ContinuousLinearMap.snd ℝ State X
  let compat := (ContinuousLinearMap.fst ℝ PressureRows.Bundle PressureRows.Slopes).comp snd
  let k := (ContinuousLinearMap.snd ℝ PressureRows.Bundle PressureRows.Slopes).comp snd
  ((ε*ε) • ContinuousLinearMap.fst ℝ State X).prod (((ε*ε) • compat).prod (ε • k))

theorem fixed_scale (he : ε ≠ 0) (hr : (symbols e).RegularAt z)
    (h : Match ε (lines η) (lines ξ)) (a : H) :
    fixed (e.scaled ε) (scaleQ ε z) η (ε • a) = outMap ε (fixed e z ξ a) := by
  have hu : (symbols e).RegularAt (atColumns z a) := ⟨hr.R,hr.Λ,hr.M,hr.D⟩
  unfold fixed StripNorm.Frozen.residual
  rw [map_sub]
  rw [show atColumns (scaleQ ε z) (ε • a) = scaleQ ε (atColumns z a) by rfl,
    forcing_scale he hu,principal_scale he hu h]
  rfl

theorem fixed_deriv (hr : (symbols e).RegularAt z) (ξ : Grad Q) (a : H) :
    HasD z.2.2 a (fixed e z ξ)
      (StripNorm.Frozen.linear (symbols e) none normalIndex sideIndex (z,ξ) a) := by
  have ha : HasD z.2.2 a id a := ⟨differentiableAt_id,by rw [PressureRows.D,fderiv_id]; rfl⟩
  have hp : HasD z.2.2 a (fun b => (atColumns z b,ξ)) ((0,0,a),0) :=
    ((HasD.const _ _ z.1).prod ((HasD.const _ _ z.2.1).prod ha)).prod (HasD.const _ _ ξ)
  have hg := StripNorm.Frozen.residual_smooth (w := (z,ξ)) hr none normalIndex sideIndex
  exact (HasD.eval (hg.differentiableAt (by simp)) ((0,0,a),0)).comp
    (f := fun b => (atColumns z b,ξ)) (z := z.2.2) hp

/-- The K coefficient remains bounded in physical units. Its
polarization supplies the small factor in the energy. -/
theorem linear_scale (he : ε ≠ 0) (hr : (symbols e).RegularAt z)
    (h : Match ε (lines η) (lines ξ)) (a : H) :
    let r := StripNorm.Frozen.linear (symbols e) none normalIndex sideIndex (z,ξ) a
    StripNorm.Frozen.linear (symbols (e.scaled ε)) none normalIndex sideIndex (scaleQ ε z,η) a =
      (ε • r.1, ε • r.2.1, r.2.2) := by
  let L := ε • ContinuousLinearMap.id ℝ H
  have ha : HasD z.2.2 a L (ε • a) :=
    ⟨L.differentiableAt,by rw [PressureRows.D,L.fderiv]; rfl⟩
  have h₁ := (fixed_deriv (regular_scale hr ε) η (ε • a)).comp (f := L) (z := z.2.2) ha
  have h₂ := (fixed_deriv hr ξ a).linear (outMap ε)
  have hh := (h₁.congr (g := fun b => outMap ε (fixed e z ξ b))
    (Filter.Eventually.of_forall (fixed_scale he hr h))).unique h₂
  rw [map_smul] at hh
  apply smul_right_injective Block he
  refine hh.trans ?_
  change scaleOut ε (StripNorm.Frozen.linear (symbols e) none normalIndex sideIndex (z,ξ) a) = _
  simp only [scaleOut,Prod.smul_mk,smul_smul]

end MHDFourCusp.MHD.PressureWord.SmallFrozen
end
