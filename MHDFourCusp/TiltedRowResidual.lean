import MHDFourCusp.TiltedRowNormalize
import MHDFourCusp.TiltedTimeRawActual
import MHDFourCusp.TiltedCurlPaidTest
import MHDFourCusp.RecoveryProductShift

/-!
# Time inputs of spatial singletons

The purely residual input has zero geometry and no normal component.
The V and compatibility rows for this input are exactly J times
their spacing-one values. This identity holds before differentiation.
It allows the spatial derivative of J to be charged to a weak norm
and leaves the geometric component in a strong norm.
-/
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 150000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
open Cusp Filter Topology
open PressureRows (Chart Axis Eigen D dy HasD)
open Recovery.Product
open scoped ContDiff

def geometrySlot (ε : ℝ) (w : Q) : Grad Q :=
  Pi.single none (ε • w.1, ε • w.2.1, 0)

def residualSlot (w : Q) : Grad Q := Pi.single none (0,0,w.2.2)

def unitTilted (e : Eigen) (p : InterceptParam) : Grad Q →L[ℝ] Rows :=
  tiltedCoeff e (atSpacing p.1 1,p.2)

theorem unitTilted_smooth (e : Eigen) (p : InterceptParam)
    (hr : (symbols e).RegularAt p.1) (hg : p.2.1 ≠ 0) :
    ContDiffAt ℝ ∞ (unitTilted e) p := by
  have hz : ContDiffAt ℝ ∞ (fun y : InterceptParam => atSpacing y.1 1) p :=
    contDiffAt_fst.fst.prodMk
      ((contDiffAt_const.prodMk contDiffAt_fst.snd.fst.snd).prodMk contDiffAt_fst.snd.snd)
  have hr₁ : (symbols e).RegularAt (atSpacing p.1 1) := ⟨hr.R,hr.Λ,hr.M,hr.D⟩
  exact (tiltedCoeff_smooth e (atSpacing p.1 1,p.2) hr₁ hg).comp p (hz.prodMk contDiffAt_snd)

theorem split_time_input (ε : ℝ) (w : Q) :
    gradientUnits ε (Pi.single none w) = geometrySlot ε w + residualSlot w := by
  funext j
  cases j <;> simp [geometrySlot,residualSlot,Pi.single_apply,Prod.mk_add_mk]

theorem row_pre_norm (b : TimeCoeff) (P : ℝ) (hP : 0 ≤ P)
    (hC : ∀ i, ‖b.C i‖ ≤ P) : ‖lowerSpatialPre b‖ ≤ 1+2*P := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro r
  let v := fine r
  have hn : ‖v‖ ≤ ‖r‖ := (norm_fst_le r.2).trans (norm_snd_le r)
  have h (i : Axis) : ‖b.C i (v.2.1 i)‖ ≤ P*‖v‖ :=
    ((b.C i).le_opNorm _).trans (mul_le_mul (hC i)
      ((norm_le_pi_norm v.2.1 i).trans ((norm_fst_le v.2).trans (norm_snd_le v)))
      (norm_nonneg _) hP)
  rw [lowerSpatialPre_apply,Fin.sum_univ_two]
  change ‖v.1 + (b.C 0 (v.2.1 0) + b.C 1 (v.2.1 1))‖ ≤ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 1+2*P))
  exact (norm_add_le _ _).trans ((add_le_add (norm_fst_le v)
    ((norm_add_le _ _).trans (add_le_add (h 0) (h 1)))).trans_eq (by ring))

private theorem residual_row_J (b c : TimeCoeff)
    (X : PressureEnergy.Dir → PressureEnergy.Col)
    (ha : X .a = ⟨0,0,0,0⟩) (hj : ∀ d, (X d).j = 0) (hk : ∀ d, (X d).k = 0) :
    lowerSpatialPre b (assemble (StripNorm.rowError c X)) =
      c.J • lowerSpatialPre b (assemble (StripNorm.rowError {c with J := 1} X)) := by
  rw [lowerSpatialPre_apply,lowerSpatialPre_apply,extract_assemble,extract_assemble]
  have hv : (StripNorm.rowError c X).v =
      c.J • (StripNorm.rowError {c with J := 1} X).v := by
    simp only [StripNorm.rowError,ha,hk,Column.Coeff.s,Column.Coeff.along,Column.Coeff.C,
      Pi.zero_apply,zero_smul,mul_zero,Finset.sum_const_zero,map_zero,zero_sub,neg_zero,sub_zero,
      add_zero,zero_add,one_smul,smul_sub,smul_add]
  have hw (i : Axis) : (StripNorm.rowError c X).compat i =
      c.J • (StripNorm.rowError {c with J := 1} X).compat i := by
    simp only [StripNorm.rowError,ha,hj,hk,Pi.zero_apply,zero_smul,Finset.sum_const_zero,
      zero_sub,sub_zero,one_smul,smul_neg]
  simp only [hv,hw,map_smul,← Finset.smul_sum,smul_add]

theorem residual_time_value (b : TimeCoeff) (e : Eigen) (p : InterceptParam) (w : Q) :
    lowerSpatialPre b (tiltedCoeff e p (residualSlot w)) =
      p.1.2.1.1 • lowerSpatialPre b (unitTilted e p (residualSlot w)) := by
  let ξ := physicalTiltedArrayCLM p.2.1 p.2.2 (residualSlot w)
  let X := fun j => StripNorm.column (ξ (index j))
  have hr : gradientUnits 0 (residualSlot w) = residualSlot w := by
    funext j
    cases j <;> simp [residualSlot,Pi.single_apply]
  have hξ : gradientUnits 0 ξ = ξ := by unfold ξ; rw [mask_units,hr]
  have hgeom (j : Index) : (ξ j).2.1 = 0 := by
    have hh : inputUnits 0 (ξ j) = ξ j := congrFun hξ j
    simpa only [inputUnits_apply,zero_smul] using congrArg (fun v : Q => v.2.1) hh.symm
  have ha : ξ normalIndex = 0 := by
    unfold ξ
    rw [physicalTiltedArrayCLM_apply]
    simp [physicalTiltedArray,spatialMask,timeMask,sideMask,normalIndex,sideIndex,
      residualSlot,Fin.sum_univ_two,Pi.single_apply]
  have hx : X .a = ⟨0,0,0,0⟩ := by
    change StripNorm.column (ξ normalIndex) = _
    rw [ha]
    rfl
  have hj (d) : (X d).j = 0 := congrArg Prod.fst (hgeom (index d))
  have hk (d) : (X d).k = 0 := congrArg Prod.snd (hgeom (index d))
  simp only [unitTilted,tiltedCoeff,ContinuousLinearMap.comp_apply,operator_apply,coeff_atSpacing]
  exact residual_row_J b ((symbols e).coeff p.1) X hx hj hk

theorem residual_time_step (b : TimeCoeff) (q : Chart) (e : Eigen)
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point) (i : Index)
    (w : Q) (ε : ℝ) (he : 0 < ε) (heq : q.e = e.scaled ε)
    (hs : PressureWord.Smooth q (affineClock t d₀ g x))
    (hz : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hg : ContDiffAt ℝ ∞ g x) (hgn : g x ≠ 0)
    (ha : ∀ j : Axis, ContDiffAt ℝ ∞ (fun y => t y * D (dy j) g y) x)
    (hr : ∀ᶠ y in 𝓝 x, (symbols e).RegularAt
      (LowerMatrix.normalized ε (state q (affineClock t d₀ g y)))) :
    let F := affineClock t d₀ g
    let J := q.J ∘ F
    let zN := LowerMatrix.normalized ε ∘ state q ∘ F
    let θ : Point → InterceptParam := fun y => (zN y, g y, lowerClockSlope t g y)
    let A := entrancePressureOperator q t d₀ g
    let B := tiltedCoeff e ∘ θ
    let C := unitTilted e ∘ θ
    let out := lowerSpatialPre b
    out (step i A x (Pi.single none w)) =
      out (step i B x (geometrySlot ε w)) +
        (step i J x • out (C x (residualSlot w)) + J x • out (step i C x (residualSlot w))) := by
  intro F J zN θ A B C out
  have hn : ContDiffAt ℝ ∞ zN x := (LowerMatrix.normalized_smooth ε).contDiffAt.comp x hz
  have hθ : ContDiffAt ℝ ∞ θ x := hn.prodMk (hg.prodMk (contDiffAt_pi.mpr ha))
  have hJ : ContDiffAt ℝ ∞ J x := hn.snd.fst.fst
  have hA := entrance_pressure_operator_smooth q t d₀ g x hs hz hg hgn ha
  have hB := (tiltedCoeff_smooth e (θ x) hr.self_of_nhds hgn).comp x hθ
  have hC := (unitTilted_smooth e (θ x) hr.self_of_nhds hgn).comp x hθ
  let ev := fun ξ : Grad Q => out.comp (ContinuousLinearMap.apply ℝ Rows ξ)
  have left := (HasD.eval (hA.differentiableAt (by simp)) (Cartesian.e i)).linear
    (ev (Pi.single none w))
  have geom := (HasD.eval (hB.differentiableAt (by simp)) (Cartesian.e i)).linear
    (ev (geometrySlot ε w))
  have res := (HasD.eval (hC.differentiableAt (by simp)) (Cartesian.e i)).linear
    (ev (residualSlot w))
  have right := geom.add ((HasD.eval (hJ.differentiableAt (by simp)) (Cartesian.e i)).smul res)
  refine (left.congr ?_).unique right
  filter_upwards [hr] with y hy
  have hu : SmallFrozen.scaleQ ε (zN y) = state q (F y) := by
    change SmallFrozen.scaleQ ε (LowerMatrix.normalized ε (state q (F y))) = _
    rcases state q (F y) with ⟨v,k,u⟩
    simp [SmallFrozen.scaleQ,LowerMatrix.normalized,smul_smul,he.ne']
  have hh := pre_tilted_units b e (θ y) ε he.ne' hy (Pi.single none w)
  change out ((operator (e.scaled ε) (SmallFrozen.scaleQ ε (zN y))).comp
    (physicalTiltedArrayCLM (θ y).2.1 (θ y).2.2) (Pi.single none w)) = _ at hh
  rw [hu,← heq,split_time_input,map_add,map_add,residual_time_value] at hh
  exact hh

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial

#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.residual_time_step
