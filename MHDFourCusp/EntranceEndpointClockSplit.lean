import MHDFourCusp.EntranceEndpointNativeUnits
import MHDFourCusp.TiltedInteriorActualEstimate

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology
open PressureRows (Chart Eigen Axis D dy)
open scoped ContDiff

/-- In the actual endpoint, every non-native contribution contains
a positive clock word. The normalized array is fixed at the original
pulled first gradient, and the two sides use the same frozen test. -/
theorem entrance_endpoint_clock_exact_test
    (q : Chart) (e : Eigen) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) (α : Word) (ε : ℝ) (out E : Rows →L[ℝ] TestBlock)
    (hGeom : ∀ v, out (scaleRows ε 1 v) = ε • E v)
    (hState : ∀ v, out (scaleRows 1 ε⁻¹ v) = E v)
    (he : ε ≠ 0) (heq : q.e = e.scaled ε)
    (hz : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hg : ContDiffAt ℝ ∞ g x) (hn : g x ≠ 0)
    (ha : ∀ j : Axis, ContDiffAt ℝ ∞ (fun y => t y * D (dy j) g y) x)
    (hr : ∀ᶠ y in 𝓝 x, (symbols e).RegularAt (LowerMatrix.normalized ε (state q (affineClock t d₀ g y)))) :
    let F := affineClock t d₀ g
    let p := F x
    let z := state q ∘ F
    let zN := LowerMatrix.normalized ε ∘ z
    let a := fun y (j : Axis) => t y * D (dy j) g y
    let ξ := gradient z x
    let O := operator q.e ∘ z
    let b := fun y => physicalTiltedArrayCLM (g y) (a y) ξ
    let R := fun ν y => E (operator e (zN y) (clockMaskCLM ν (gradientUnits ε ξ)))
    let l := fun ν y => clockWeight (g y) (a y) ν
    out (interior 0 α O b x) =
      ∑ ν : ClockBranch, lowerClock (l ν) α (R ν) x := by
  intro F p z zN a ξ O b R l
  let L := gradientUnits ε
  let ON := operator e ∘ zN
  have hzN : ContDiffAt ℝ ∞ zN x := (LowerMatrix.normalized_smooth ε).contDiffAt.comp x hz
  have hReg : (symbols e).RegularAt (zN x) := hr.self_of_nhds
  have hscale (y : Point) : SmallFrozen.scaleQ ε (zN y) = z y := by
    change SmallFrozen.scaleQ ε (LowerMatrix.normalized ε (z y)) = z y
    rcases z y with ⟨u,v,w⟩
    simp [SmallFrozen.scaleQ,LowerMatrix.normalized,smul_smul,he]
  have hRegP : (symbols q.e).RegularAt (z x) := by
    rw [heq,← hscale x]
    exact SmallFrozen.regular_scale hReg ε
  have hO : ContDiffAt ℝ ∞ O x := (op_smooth hRegP).comp x hz
  have hON : ContDiffAt ℝ ∞ ON x := (op_smooth hReg).comp x hzN
  have hb : ContDiffAt ℝ ∞ b x := by
    have hG : ContDiffAt ℝ ∞ (fun y => physicalTiltedArrayCLM (g y) (a y)) x := by
      unfold physicalTiltedArrayCLM
      exact contDiffAt_const.add ((hg.inv hn).smul (contDiffAt_const.sub
        (ContDiffAt.sum fun j _ => (ha j).smul contDiffAt_const)))
    exact hG.clm_apply contDiffAt_const
  have hrow (Y : Point → Grad Q) :
      (fun y => out (O y (Y y))) =ᶠ[𝓝 x] fun y => E (ON y (L (Y y))) := by
    filter_upwards [hr] with y hy
    change out (operator q.e (z y) (Y y)) =
      E (operator e (zN y) (gradientUnits ε (Y y)))
    rw [heq,← hscale y,central_covariance e (zN y) ε he hy,map_add,hGeom,hState,
      gradientUnits_central]
    simp only [centralInput,map_add,map_smul]
  have hjet (Y : Point → Grad Q) (hY : ContDiffAt ℝ ∞ Y x) :
      out (jet α (fun y => O y (Y y)) x) =
        jet α (fun y => E (ON y (L (Y y)))) x := by
    rw [← jet_linear (hO.clm_apply hY) out α]
    exact (jet_congr (hrow Y) α).self_of_nhds
  have hsplit (y v : Point) :
      E (ON y (L (b v))) = ∑ ν : ClockBranch, l ν v • R ν y := by
    have h := tiltedCoeff_clock_split e ((zN y,g v,a v) : InterceptParam)
    have h1 := DFunLike.congr_fun h (L ξ)
    have h2 := congrArg E h1
    simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
      tiltedCoeff, map_sum,map_smul, L, b,mask_units,ON,l,R] using h2
  have hR (ν : ClockBranch) : ContDiffAt ℝ ∞ (R ν) x :=
    E.contDiff.contDiffAt.comp x (hON.clm_apply contDiffAt_const)
  have hl (ν : ClockBranch) : ContDiffAt ℝ ∞ (l ν) x := clockWeight_smooth g a x hg hn ha ν
  have hWhole : jet α (fun y => E (ON y (L (b y)))) x =
      ∑ ν : ClockBranch, jet α (fun y => l ν y • R ν y) x := by
    simp only [hsplit]
    exact jet_finite_sum Finset.univ (fun ν y => l ν y • R ν y) x α
      (fun ν _ => (hl ν).smul (hR ν))
  have hFrozen : jet α (fun y => E (ON y (L (b x)))) x =
      ∑ ν : ClockBranch, l ν x • jet α (R ν) x := by
    simp only [hsplit]
    rw [jet_finite_sum Finset.univ (fun ν y => l ν x • R ν y) x α
      (fun ν _ => (hR ν).const_smul _)]
    apply Finset.sum_congr rfl
    intro ν _
    exact jet_linear (hR ν) (l ν x • ContinuousLinearMap.id ℝ TestBlock) α
  have hOld : jet α (fun y => O y (b y)) x - (jet α O x) (b x) =
      interior 0 α O b x := by
    rw [leibniz hO hb,endpoint (Nat.zero_le _)]
    abel
  have hconst : (jet α O x) (b x) = jet α (fun y => O y (b x)) x :=
    (jet_linear hO (ContinuousLinearMap.apply ℝ Rows (b x)) α).symm
  change out (interior 0 α O b x) = _
  rw [← hOld,hconst,map_sub,hjet b hb,hjet (fun _ => b x) contDiffAt_const,hWhole,hFrozen,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro ν _
  rw [clockScalar_word (l ν) (R ν) α (hl ν) (hR ν)]
  abel


theorem entrance_endpoint_clock_exact
    (q : Chart) (e : Eigen) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) (α : Word) (ε : ℝ)
    (he : ε ≠ 0) (heq : q.e = e.scaled ε)
    (hz : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hg : ContDiffAt ℝ ∞ g x) (hn : g x ≠ 0)
    (ha : ∀ j : Axis, ContDiffAt ℝ ∞ (fun y => t y * D (dy j) g y) x)
    (hr : ∀ᶠ y in 𝓝 x, (symbols e).RegularAt (LowerMatrix.normalized ε (state q (affineClock t d₀ g y)))) :
    let F := affineClock t d₀ g
    let p := F x
    let z := state q ∘ F
    let zN := LowerMatrix.normalized ε ∘ z
    let a := fun y (j : Axis) => t y * D (dy j) g y
    let ξ := gradient z x
    let O := operator q.e ∘ z
    let b := fun y => physicalTiltedArrayCLM (g y) (a y) ξ
    let cN := (symbols e).coeff (zN x)
    let R := fun ν y => fineTestMap cN (operator e (zN y) (clockMaskCLM ν (gradientUnits ε ξ)))
    let l := fun ν y => clockWeight (g y) (a y) ν
    frozenFineTest (Top.c q p) (interior 0 α O b x) =
      ∑ ν : ClockBranch, lowerClock (l ν) α (R ν) x := by
  intro F p z zN a ξ O b cN R l
  have hh : SmallFrozen.scaleQ ε (zN x) = z x := by
    change SmallFrozen.scaleQ ε (LowerMatrix.normalized ε (z x)) = z x
    rcases z x with ⟨u,v,w⟩
    simp [SmallFrozen.scaleQ,LowerMatrix.normalized,smul_smul,he]
  have hc : Top.c q p = SmallFrozen.scaleCoeff ε cN := by
    have h := SmallFrozen.coeff_scale he hr.self_of_nhds
    change (symbols (e.scaled ε)).coeff (SmallFrozen.scaleQ ε (zN x)) = _ at h
    rw [hh,← heq] at h
    exact h
  change fineTestMap (Top.c q p) (interior 0 α O b x) = _
  exact entrance_endpoint_clock_exact_test q e t d₀ g x α ε
    (fineTestMap (Top.c q p)) (fineTestMap cN)
    (fun v => by
      rw [hc,fineTestMap_apply,fineTestMap_apply]
      exact row_frozen_fine_scale ε ε 1 (one_mul ε) cN v)
    (fun v => by
      rw [hc,fineTestMap_apply,fineTestMap_apply,
        row_frozen_fine_scale ε 1 ε⁻¹ (inv_mul_cancel₀ he),one_smul])
    he heq hz hg hn ha hr

end MHDFourCusp.MHD.PressureWord.Recovery.Product

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.entrance_endpoint_clock_exact
