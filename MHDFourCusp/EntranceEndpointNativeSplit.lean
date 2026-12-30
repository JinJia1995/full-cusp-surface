import MHDFourCusp.EntranceTimeInterceptAmplitude
import MHDFourCusp.EntranceEndpointNativeUnits
import MHDFourCusp.EntranceInteriorNormalized

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology
open PressureRows (Chart Eigen)
open scoped ContDiff

/-- The native endpoint is tested with the actual pressure coefficient.
After subtracting its physical linear state part, the normalized
geometry and the shorter nonlinear words retain the factor ε². -/
theorem entrance_endpoint_native_remainder_exact
    (q : Chart) (e : Eigen) (F : Point → Point) (x : Point) (α : Word) (ε : ℝ)
    (he : ε ≠ 0) (heq : q.e = e.scaled ε) (hα : α ≠ [])
    (hz : ContDiffAt ℝ ∞ (state q ∘ F) x)
    (hr : ∀ᶠ y in 𝓝 x, (symbols e).RegularAt (LowerMatrix.normalized ε (state q (F y)))) :
    let p := F x
    let z := state q ∘ F
    let zN := LowerMatrix.normalized ε ∘ z
    let ξ := gradient (state q) p
    let ξN := SmallFrozen.normalizedGrad ε ξ
    let cN := (symbols e).coeff (zN x)
    let w := jet α z x
    let wN := jet α zN x
    let Ep := fun y => forcing q.e y - operator q.e y ξ
    let En := fun y => forcing e y - operator e y ξN
    frozenFineTest (Top.c q p) (jet α (Ep ∘ z) x) -
      frozenFineTest (Top.c q p) (leading q.e (z x) ξ (Frame.H (Fin 2) State w)) =
      (ε*ε) • frozenFineTest cN
        (fderiv ℝ En (zN x) (wN - Frame.πH (Fin 2) State wN) + nonlinear α En zN x) := by
  intro p z zN ξ ξN cN w wN Ep En
  have hzN : ContDiffAt ℝ ∞ zN x := (LowerMatrix.normalized_smooth ε).contDiffAt.comp x hz
  have hscale (y : Point) : SmallFrozen.scaleQ ε (zN y) = z y := by
    change SmallFrozen.scaleQ ε (LowerMatrix.normalized ε (z y)) = z y
    rcases z y with ⟨u,v,b⟩
    simp [SmallFrozen.scaleQ,LowerMatrix.normalized,smul_smul,he]
  have hReg : (symbols e).RegularAt (zN x) := hr.self_of_nhds
  have hc : Top.c q p = SmallFrozen.scaleCoeff ε cN := by
    have h := SmallFrozen.coeff_scale he hReg
    change (symbols (e.scaled ε)).coeff (SmallFrozen.scaleQ ε (zN x)) = _ at h
    rw [hscale x,← heq] at h
    exact h
  have hp : Ep ∘ z = (fun y => forcing (e.scaled ε) (SmallFrozen.scaleQ ε (zN y)) -
      operator (e.scaled ε) (SmallFrozen.scaleQ ε (zN y)) ξ) := by
    funext y
    change forcing q.e (z y) - operator q.e (z y) ξ = _
    rw [hscale y,heq]
  have hj : frozenFineTest (Top.c q p) (jet α (Ep ∘ z) x) =
      (ε*ε) • frozenFineTest cN (jet α (En ∘ zN) x) := by
    rw [hc,hp]
    exact endpoint_native_test_jet e zN x α cN ξ ξN ε he hr hzN
      (SmallFrozen.normalized_match he ξ)
  have hw : Frame.H (Fin 2) State wN = ε⁻¹ • Frame.H (Fin 2) State w := by
    have h (y : Point) : Frame.H (Fin 2) State (zN y) = ε⁻¹ • Frame.H (Fin 2) State (z y) := rfl
    let L : Q →L[ℝ] H := ε⁻¹ • Frame.H (Fin 2) State
    calc
      _ = jet α (fun y => Frame.H (Fin 2) State (zN y)) x :=
        (jet_linear hzN (Frame.H (Fin 2) State) α).symm
      _ = jet α (fun y => L (z y)) x := by congr 1
      _ = _ := jet_linear hz L α
  let R := StripNorm.Frozen.linear (symbols e) none normalIndex sideIndex (zN x,ξN)
  let A := Frame.H (Fin 2) State w
  have hphysReg : (symbols q.e).RegularAt (z x) := by
    rw [heq, ← hscale x]
    exact SmallFrozen.regular_scale hReg ε
  have hfine : fine (leading q.e (z x) ξ A) = scaleBlock ε 1 (R A) := by
    rw [leading_frozen hphysReg]
    have hh := SmallFrozen.normalized_linear (z := z x) (e := e) he hReg ξ A
    rw [← heq] at hh
    change _ = (ε • (R A).1, ε • (R A).2.1, (R A).2.2) at hh
    rw [hh]
    simp [scaleBlock]
  have hs : frozenFineTest (Top.c q p) (leading q.e (z x) ξ A) =
      (ε*ε) • frozenFineTest cN (leading e (zN x) ξN (Frame.H (Fin 2) State wN)) := by
    simp only [← frozenFineCLM_apply]
    rw [hc,hfine,intercept_test_scale,leading_frozen hReg,hw]
    change ε • frozenFineCLM cN (R A) = (ε*ε) • frozenFineCLM cN (R (ε⁻¹ • A))
    rw [map_smul,map_smul,smul_smul,mul_assoc,mul_inv_cancel₀ he,mul_one]
  rw [hj,hs,endpoint_fixed_native_linear e zN x ξN α hα hzN hReg]
  simp only [← frozenFineCLM_apply,map_add,smul_add]
  abel

end MHDFourCusp.MHD.PressureWord.Recovery.Product

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.entrance_endpoint_native_remainder_exact
