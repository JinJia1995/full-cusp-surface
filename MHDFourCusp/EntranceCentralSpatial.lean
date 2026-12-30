import MHDFourCusp.EntranceSpatialOffTime
import MHDFourCusp.TiltedSpatialCombine
import MHDFourCusp.TiltedCurlScaled
import MHDFourCusp.TiltedMixedWeight
import MHDFourCusp.TiltedColumnScale
import MHDFourCusp.LowerMatrixUnits
import MHDFourCusp.TiltedCompactOperator

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology
open PressureRows (Chart Eigen)
open scoped ContDiff

/-- The normalized input used by a frozen test of the off-time
column. The amplitude multiplies the geometry contribution before
taking the weak norm. -/
def centralInput (ε : ℝ) (ξ : Grad Q) : Grad Q :=
  ε • geometryInput ξ + residualInput ξ

theorem centralInput_norm (ε : ℝ) (he : 0 ≤ ε) (he₁ : ε ≤ 1) (ξ : Grad Q) (j : Index) :
    ‖centralInput ε ξ j‖ ≤ ‖SmallDensity.scaled ε (ξ j)‖ := by
  simp only [centralInput,geometryInput,residualInput,Pi.add_apply,Pi.smul_apply,Prod.smul_mk,
    Prod.mk_add_mk,add_zero,zero_add,smul_zero]
  change ‖(ε • (ξ j).1, ε • (ξ j).2.1, (ξ j).2.2)‖ ≤
    ‖((ξ j).1, ε • (ξ j).2.1, (ξ j).2.2)‖
  simp only [Prod.norm_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg he]
  exact max_le_max (by simpa using mul_le_mul_of_nonneg_right he₁ (norm_nonneg (ξ j).1)) le_rfl

/-- The central off-time word has the full derivative order but one
fewer time letter. Its normalized weak input gains three tenths. -/
theorem central_input_weak (q : Chart) (F : Point → Point) (x : Point)
    (ε m : ℝ) (N : ℕ) (α : Word)
    (hm : 0 < m) (hmin : m ≤ q.J (F x)) (hJ : q.J (F x) ≤ 1)
    (he : 0 ≤ ε) (he₁ : ε ≤ 1) (hα : none ∈ α) (hp : 1 ≤ power α) (hN : α.length ≤ N)
    (hq : ContDiffAt ℝ ∞ (state q ∘ F) x) :
    let ξ := spatialMask (jet (α.erase none) (gradient (state q ∘ F)) x)
    m ^ (power α - 3/10) * (Real.sqrt (q.J (F x)) * ‖centralInput ε ξ‖) ≤
      pulledScaledSize q F ε N m x := by
  intro ξ
  rw [← mul_assoc]
  refine weighted_pi _ (mul_nonneg (Real.rpow_nonneg hm.le _) (Real.sqrt_nonneg _)) ?_
  intro j
  by_cases hj : j = none
  · subst j
    have hzero : ξ none = 0 := by simp [ξ,spatialMask]
    simp [centralInput,geometryInput,residualInput,hzero,pulledScaledSize,Real.sqrt_nonneg]
  · have hjt : ξ j = pulledStateJet q F (j :: α.erase none) x := by
      simp [ξ,spatialMask,hj,jet_gradient hq,pulledStateJet,jet_cons]
    have hs : (j :: α.erase none).length ≤ N := by
      simp only [List.length_cons, (Recovery.removed hα (rfl : α.length = α.length)).1]
      exact hN
    have hb := (pulled_scaled_geometry_and_state q F ε x hm (hm.le.trans hmin) hJ
      (α := j :: α.erase none) (by simp) hs).2
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (centralInput_norm ε he he₁ ξ j) (Real.sqrt_nonneg _)) (Real.rpow_nonneg hm.le _)).trans ?_
    rw [hjt]
    exact weaken hm (hmin.trans hJ) (time_le hα hj hp)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hb

theorem central_covariance (e : Eigen) (z : Q) (ε : ℝ) (he : ε ≠ 0)
    (hr : (symbols e).RegularAt z) (ξ : Grad Q) :
    operator (e.scaled ε) (SmallFrozen.scaleQ ε z) ξ =
      scaleRows ε 1 (operator e z (geometryInput ξ)) +
      scaleRows 1 ε⁻¹ (operator e z (residualInput ξ)) := by
  have hd : ξ = geometryInput ξ + residualInput ξ := by
    funext i
    rcases h : ξ i with ⟨u,k,v⟩
    simp [geometryInput,residualInput,h]
  conv_lhs => rw [hd, map_add]
  rw [operator_geometry_scale e z ε he hr, operator_residual_scale e z ε he hr]

/-- Applying the frozen physical fine test removes the inverse
amplitude in the scalar output and leaves the amplitude on the
geometry input. No metric or time factor is differentiated here. -/
theorem central_frozen_value (e : Eigen) (c : SmallFrozen.Coeff) (z : Q)
    (ε : ℝ) (he : ε ≠ 0) (hr : (symbols e).RegularAt z) (ξ : Grad Q) :
    frozenFineTest (SmallFrozen.scaleCoeff ε c)
      (operator (e.scaled ε) (SmallFrozen.scaleQ ε z) ξ) =
        frozenFineTest c (operator e z (centralInput ε ξ)) := by
  rw [central_covariance e z ε he hr]
  have h := (actual_tested_split c ε he (operator e z (geometryInput ξ))
    (operator e z (residualInput ξ))).1
  dsimp only at h
  rw [h]
  simp only [centralInput, map_add, map_smul, ← frozenFineCLM_apply]

/-- Differentiate the conjugacy with the input frozen. This is the
central derivative of the spatial columns, not a time-column
replacement. The frozen map is evaluated at the test point. -/
theorem central_frozen_step (e : Eigen) (c : SmallFrozen.Coeff) (z : Point → Q) (x : Point)
    (ε : ℝ) (he : ε ≠ 0) (ξ : Grad Q) (i : Index)
    (hr : ∀ᶠ y in 𝓝 x, (symbols e).RegularAt (z y))
    (hz : ContDiffAt ℝ ∞ z x) :
    frozenFineTest (SmallFrozen.scaleCoeff ε c)
      (step i (operator (e.scaled ε) ∘ SmallFrozen.scaleQ ε ∘ z) x ξ) =
        frozenFineTest c (step i (operator e ∘ z) x (centralInput ε ξ)) := by
  let L := (frozenFineCLM (SmallFrozen.scaleCoeff ε c)).comp
    (fine.comp (ContinuousLinearMap.apply ℝ Rows ξ))
  let R := (frozenFineCLM c).comp
    (fine.comp (ContinuousLinearMap.apply ℝ Rows (centralInput ε ξ)))
  have hnorm := ((op_smooth hr.self_of_nhds).comp x hz).differentiableAt (by simp)
  have hscale : ContDiffAt ℝ ∞ (SmallFrozen.scaleQ ε ∘ z) x :=
    hz.fst.prodMk (hz.snd.fst.prodMk (contDiffAt_const.smul hz.snd.snd))
  have hphys := ((op_smooth (SmallFrozen.regular_scale hr.self_of_nhds ε)).comp x hscale).differentiableAt (by simp)
  have hL := L.hasFDerivAt.comp x hphys.hasFDerivAt
  have hR := R.hasFDerivAt.comp x hnorm.hasFDerivAt
  have heq : (L ∘ operator (e.scaled ε) ∘ SmallFrozen.scaleQ ε ∘ z) =ᶠ[𝓝 x] (R ∘ operator e ∘ z) := by
    filter_upwards [hr] with y hy
    simpa only [L,R,Function.comp_apply,ContinuousLinearMap.comp_apply,frozenFineCLM_apply] using
      central_frozen_value e c (z y) ε he hy ξ
  have hh := DFunLike.congr_fun (hL.unique (hR.congr_of_eventuallyEq heq)) (Cartesian.e i)
  simpa only [L,R,ContinuousLinearMap.comp_apply,frozenFineCLM_apply] using hh

/-- A single constant for the normalized coefficient derivative on
the compact chart. Only the actual derivative of the normalized
state is needed from the prefix. -/
theorem normalized_central_coefficient (e : Eigen) {K : Set Q}
    (hK : IsCompact K) (hr : ∀ z ∈ K, (symbols e).RegularAt z) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (z : Point → Q) (x : Point),
      z x ∈ K → DifferentiableAt ℝ z x →
        ‖step none (operator e ∘ z) x‖ ≤ B * ‖step none z x‖ := by
  obtain ⟨B,hB,hU⟩ := compact_operator_first e hK hr
  refine ⟨B,hB,?_⟩
  intro z x hx hz
  have hO := ((op_smooth (hr _ hx)).differentiableAt (by simp)).hasFDerivAt
  have hd := (hO.comp x hz.hasFDerivAt).fderiv
  change ‖fderiv ℝ (operator e ∘ z) x (Cartesian.e none)‖ ≤ _
  rw [hd, ContinuousLinearMap.comp_apply]
  exact ((fderiv ℝ (operator e) (z x)).le_opNorm (step none z x)).trans
    (mul_le_mul_of_nonneg_right (hU _ hx).2.1 (norm_nonneg _))


/-- The actual central off-time fine pairing has an integrable
seven-tenths spacing loss. The only derivative bound used on the
coefficient is in the normalized physical chart. -/
theorem entrance_central_spatial_fine_paid
    (q : Chart) (e : Eigen) (c : SmallFrozen.Coeff)
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point)
    (α : Word) (N : ℕ) (m ε K G Z U : ℝ)
    (hm : 0 < m) (hmin : m ≤ q.J (affineClock t d₀ g x)) (hJ : q.J (affineClock t d₀ g x) ≤ 1)
    (he : 0 < ε) (he₁ : ε ≤ 1) (hα : none ∈ α) (hp : 1 ≤ power α) (hN : α.length ≤ N)
    (hE : q.e = e.scaled ε)
    (h : PressureWord.Smooth q (affineClock t d₀ g x))
    (hq : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hg : ContDiffAt ℝ ∞ g x) (hgn : g x ≠ 0)
    (ha : ∀ a : PressureRows.Axis, ContDiffAt ℝ ∞ (fun z => t z * PressureRows.D (PressureRows.dy a) g z) x)
    (hr : ∀ᶠ y in 𝓝 x, (symbols e).RegularAt (LowerMatrix.normalized ε (state q (affineClock t d₀ g y))))
    (hK : ‖step none (operator e ∘ LowerMatrix.normalized ε ∘ state q ∘ affineClock t d₀ g) x‖ ≤ K)
    (hG : |g x| ≤ G)
    (hZ : 0 ≤ Z) (hU : 0 ≤ U)
    (hTest : m ^ power α * (Real.sqrt (q.J (affineClock t d₀ g x)) * Z) ≤ U) :
    let F := affineClock t d₀ g
    let P := entrancePressureOperator q t d₀ g
    let z := state q ∘ F
    let ξ := spatialMask (jet (α.erase none) (gradient z) x)
    let err := g x • (α.count none • step none P x ξ)
    let S := pulledScaledSize q F ε N m x
    let C := (α.count none : ℝ) * G * ‖frozenFineCLM c‖ * ‖fine‖ * K
    m ^ (2 * power α) * (Z * ‖frozenFineTest (SmallFrozen.scaleCoeff ε c) err‖) ≤
      m ^ (-(7/10 : ℝ)) * (U * (C * S)) := by
  intro F P z ξ err S C
  let v := LowerMatrix.normalized ε ∘ z
  let J := q.J (F x)
  let ρ := m ^ (power α-3/10)
  have hv := (LowerMatrix.normalized_smooth ε).contDiffAt.comp x hq
  have hh : SmallFrozen.scaleQ ε ∘ v = z := by
    funext y
    rcases hz : z y with ⟨u,k,w⟩
    simp [v,Function.comp_apply,SmallFrozen.scaleQ,LowerMatrix.normalized,smul_smul,he.ne',hz]
  have hξ : ξ none = 0 := by simp [ξ,spatialMask]
  have hstep := entrance_spatial_only_step q t d₀ g x none ξ hξ h hq hg hgn ha
  have hcon := central_frozen_step e c v x ε he.ne' ξ none hr hv
  have ho : operator (e.scaled ε) ∘ SmallFrozen.scaleQ ε ∘ v = operator q.e ∘ z := by
    funext y
    change operator (e.scaled ε) ((SmallFrozen.scaleQ ε ∘ v) y) = operator q.e (z y)
    rw [hh,hE]
  rw [ho] at hcon
  have heq : frozenFineTest (SmallFrozen.scaleCoeff ε c) err =
    g x • (α.count none • frozenFineTest c (step none (operator e ∘ v) x (centralInput ε ξ))) := by
    dsimp only [err,P]
    rw [hstep]
    simp only [← frozenFineCLM_apply,map_smul,map_nsmul]
    rw [frozenFineCLM_apply,hcon,frozenFineCLM_apply]
  have hK0 := (norm_nonneg _).trans hK
  have hG0 := (abs_nonneg _).trans hG
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hnorm : ‖frozenFineTest (SmallFrozen.scaleCoeff ε c) err‖ ≤ C * ‖centralInput ε ξ‖ := by
    have hNn (b : TestBlock) : ‖α.count none • b‖ = (α.count none : ℝ) * ‖b‖ := by
      rw [← Nat.cast_smul_eq_nsmul ℝ,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
    rw [heq,norm_smul,Real.norm_eq_abs,hNn,← frozenFineCLM_apply]
    have hh₁ := (frozenFineCLM c).le_opNorm (fine (step none (operator e ∘ v) x (centralInput ε ξ)))
    have hh₂ := fine.le_opNorm (step none (operator e ∘ v) x (centralInput ε ξ))
    have hh₃ := (step none (operator e ∘ v) x).le_opNorm (centralInput ε ξ)
    have h₃ := hh₃.trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _))
    have h₂ := hh₂.trans (mul_le_mul_of_nonneg_left h₃ (norm_nonneg fine))
    have h₁ := hh₁.trans (mul_le_mul_of_nonneg_left h₂ (norm_nonneg (frozenFineCLM c)))
    calc
      _ ≤ G * ((α.count none : ℝ) *
        (‖frozenFineCLM c‖ * (‖fine‖ * (K * ‖centralInput ε ξ‖)))) :=
        mul_le_mul hG (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _))
          (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) hG0
      _ = _ := by dsimp [C]; ring
  have hin := central_input_weak q F x ε m N α hm hmin hJ he.le he₁ hα hp hN hq
  have hn : ρ * (Real.sqrt J * ‖frozenFineTest (SmallFrozen.scaleCoeff ε c) err‖) ≤ C*S := calc
    _ ≤ ρ * (Real.sqrt J * (C * ‖centralInput ε ξ‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _)) (Real.rpow_nonneg hm.le _)
    _ = C * (ρ * (Real.sqrt J * ‖centralInput ε ξ‖)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hin hC
  simpa only [show (3/10 : ℝ) - 1 = -(7/10 : ℝ) by norm_num] using
    weak_pair_shift hm hmin hZ (norm_nonneg _) hU hTest hn

end MHDFourCusp.MHD.PressureWord.Recovery.Product

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.central_input_weak
#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.central_frozen_value

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.entrance_central_spatial_fine_paid
