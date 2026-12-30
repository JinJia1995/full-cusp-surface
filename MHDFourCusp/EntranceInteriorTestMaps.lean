import MHDFourCusp.EntranceInteriorHomogeneous

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology
open PressureRows (Chart Eigen Axis D dy)
open scoped ContDiff

/-- Any frozen row test with the two amplitude covariances acts on
the same normalized interior word. This covers the fine, rough,
and geometric source vectors without changing their tests. -/
theorem entrance_interior_normalized_test
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (q : Chart) (e : Eigen) (out un : Rows →L[ℝ] G)
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point)
    (α : Word) (ε : ℝ) (he : 0 < ε)
    (hGeom : ∀ v, out (scaleRows ε 1 v) = ε • un v)
    (hState : ∀ v, out (scaleRows 1 ε⁻¹ v) = un v)
    (heq : q.e = e.scaled ε)
    (h : PressureWord.Smooth q (affineClock t d₀ g x))
    (hq : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hg : ContDiffAt ℝ ∞ g x) (hgn : g x ≠ 0)
    (ha : ∀ i : Axis, ContDiffAt ℝ ∞ (fun y => t y * D (dy i) g y) x)
    (hr : ∀ᶠ y in 𝓝 x, (symbols e).RegularAt (LowerMatrix.normalized ε (state q (affineClock t d₀ g y)))) :
    let F := affineClock t d₀ g
    let z := state q ∘ F
    let θ : Point → InterceptParam := fun y =>
      (LowerMatrix.normalized ε (z y),g y,fun i => t y * D (dy i) g y)
    let Y := fun y => ε • (θ y).1
    let A := entrancePressureOperator q t d₀ g
    let B := tiltedCoeff e ∘ θ
    out (interior 2 α A (gradient z) x) = un (interior 2 α B (gradient Y) x) := by
  intro F z θ Y A B
  let a := fun y (i : Axis) => t y * D (dy i) g y
  let L := gradientUnits ε
  have hθ : ContDiffAt ℝ ∞ θ x :=
    ((LowerMatrix.normalized_smooth ε).contDiffAt.comp x hq).prodMk
      (hg.prodMk (contDiffAt_pi.mpr ha))
  have hA := entrance_pressure_operator_smooth q t d₀ g x h hq hg hgn ha
  have hB := (tiltedCoeff_smooth e (θ x) hr.self_of_nhds hgn).comp x hθ
  have hε (y : Point) : SmallFrozen.scaleQ ε (θ y).1 = z y := by
    change SmallFrozen.scaleQ ε (LowerMatrix.normalized ε (z y)) = z y
    rcases z y with ⟨v,k,w⟩
    simp [SmallFrozen.scaleQ,LowerMatrix.normalized,smul_smul,he.ne']
  have heq₁ : (fun y => out.comp (A y)) =ᶠ[𝓝 x] (fun y => (un.comp (B y)).comp L) := by
    filter_upwards [hr] with y hy
    apply ContinuousLinearMap.ext
    intro ξ
    change out (operator q.e (z y) (physicalTiltedArrayCLM (g y) (fun i => a y i) ξ)) =
      un (operator e (θ y).1 (physicalTiltedArrayCLM (g y) (fun i => a y i) (L ξ)))
    let χ := physicalTiltedArrayCLM (g y) (fun i => a y i) ξ
    rw [heq, ← hε y]
    change out (operator (e.scaled ε) (SmallFrozen.scaleQ ε (θ y).1) χ) = _
    rw [central_covariance e (θ y).1 ε he.ne' hy, map_add, hGeom, hState,
      ← mask_units, gradientUnits_central]
    simp only [L,χ,centralInput,map_add,map_smul]
  have hY : (inputUnits ε ∘ z) = Y := by
    funext y
    change inputUnits ε (z y) = ε • LowerMatrix.normalized ε (z y)
    rcases z y with ⟨v,k,w⟩
    simp [inputUnits_apply,LowerMatrix.normalized,smul_smul,he.ne']
  have hYs : ContDiffAt ℝ ∞ Y x := by
    rw [← hY]
    exact (inputUnits ε).contDiff.contDiffAt.comp x hq
  have hgrad (γ : Word) : jet γ (L ∘ gradient z) x = jet γ (gradient Y) x := by
    change jet γ (fun y => L (gradient z y)) x = _
    rw [jet_linear (gradient_smooth hq) L γ]
    funext i
    change inputUnits ε (jet γ (gradient z) x i) = jet γ (gradient Y) x i
    rw [jet_gradient hq,jet_gradient hYs, ← jet_cons i γ z, ← jet_cons i γ Y]
    have hj : jet (i :: γ) Y x = inputUnits ε (jet (i :: γ) z x) := by
      rw [← hY]
      exact jet_linear hq (inputUnits ε) _
    exact hj.symm
  have hCov := interior_linear_maps A (fun y => un.comp (B y)) (gradient z) x out L α
    hA (contDiffAt_const.clm_comp hB) (gradient_smooth hq) heq₁
  have hUndo := interior_linear_maps B (fun y => un.comp (B y)) (gradient Y) x un
      (ContinuousLinearMap.id ℝ (Grad Q)) α hB (contDiffAt_const.clm_comp hB) (gradient_smooth hYs)
      (Eventually.of_forall fun _ => (ContinuousLinearMap.comp_id _).symm)
  change out (interior 2 α A (gradient z) x) = un (interior 2 α B (gradient Y) x)
  rw [hCov,hUndo]
  change interior 2 α (fun y => un.comp (B y)) (L ∘ gradient z) x =
    interior 2 α (fun y => un.comp (B y)) (gradient Y) x
  unfold interior
  congr 1
  apply List.map_congr_left
  intro s _
  rw [hgrad s.2]


theorem roughScale_geometry (c : SmallFrozen.Coeff) (ε : ℝ) (r : Rows) :
    frozenRoughCLM (SmallFrozen.scaleCoeff ε c) (scaleRows ε 1 r) =
      ε • frozenRoughCLM c r := by
  simpa only [frozenRoughCLM_apply] using
    row_frozen_rough_scale ε ε 1 (one_mul ε) c r

theorem roughScale_state (c : SmallFrozen.Coeff) (ε : ℝ) (he : ε ≠ 0) (r : Rows) :
    frozenRoughCLM (SmallFrozen.scaleCoeff ε c) (scaleRows 1 ε⁻¹ r) =
      frozenRoughCLM c r := by
  simpa only [frozenRoughCLM_apply,one_smul] using
    row_frozen_rough_scale ε 1 ε⁻¹ (inv_mul_cancel₀ he) c r

end MHDFourCusp.MHD.PressureWord.Recovery.Product

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.entrance_interior_normalized_test
