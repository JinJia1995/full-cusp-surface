import MHDFourCusp.EntranceInteriorTestMaps

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology
open PressureRows (Chart Eigen Axis D dy)
open scoped ContDiff

def timeColumnOp (e : Eigen) (p : InterceptParam) : Q →L[ℝ] Block :=
  p.2.1⁻¹ • fine.comp ((operator e p.1).comp
    (slotCLM none - ∑ i, p.2.2 i • slotCLM (sideIndex i)))

theorem timeColumnOp_value (e : Eigen) (p : InterceptParam) (w : Q) :
    timeColumnOp e p w = fine (actualTimeRows e p.1 p.2.1 p.2.2 w) := by
  simp only [timeColumnOp,actualTimeRows,tiltedColumn,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.sum_apply,
    slotCLM_apply,map_sub,map_sum,map_smul]

def slopeOp (e : Eigen) (p : InterceptParam) : Q →L[ℝ] Block :=
  timeColumnOp e (atSpacing p.1 1,p.2) - timeColumnOp e (atSpacing p.1 0,p.2)

theorem slopeOp_value (e : Eigen) (p : InterceptParam) (w : Q) :
    slopeOp e p w = fine (actualTimeRowsSlope e p.1 p.2.1 p.2.2 w) := by
  have h₁ := actual_time_rows_affine e (atSpacing p.1 1) p.2.1 p.2.2 w
  have hSlope : actualTimeRowsSlope e (atSpacing p.1 1) p.2.1 p.2.2 w =
      actualTimeRowsSlope e p.1 p.2.1 p.2.2 w := by
    unfold actualTimeRowsSlope
    rw [coeff_atSpacing]
    rfl
  change actualTimeRows e (atSpacing p.1 1) p.2.1 p.2.2 w =
    (1 : ℝ) • actualTimeRowsSlope e (atSpacing p.1 1) p.2.1 p.2.2 w +
      actualTimeRows e (atSpacing p.1 0) p.2.1 p.2.2 w at h₁
  rw [hSlope,one_smul] at h₁
  simp only [slopeOp,ContinuousLinearMap.sub_apply,timeColumnOp_value,h₁,map_add,add_sub_cancel_right]

theorem timeColumnOp_smooth (e : Eigen) (p : InterceptParam)
    (hr : (symbols e).RegularAt p.1) (hg : p.2.1 ≠ 0) :
    ContDiffAt ℝ ∞ (timeColumnOp e) p := by
  have hO := (op_smooth hr).comp p contDiffAt_fst
  have ha (i : Fin 2) : ContDiffAt ℝ ∞ (fun x : InterceptParam => x.2.2 i) p :=
    (contDiffAt_pi.mp contDiffAt_snd.snd) i
  have hv : ContDiffAt ℝ ∞ (fun x : InterceptParam =>
      slotCLM none - ∑ i, x.2.2 i • slotCLM (sideIndex i)) p :=
    contDiffAt_const.sub (ContDiffAt.sum fun i _ => (ha i).smul contDiffAt_const)
  exact (contDiffAt_snd.fst.inv hg).smul (contDiffAt_const.clm_comp (hO.clm_comp hv))

theorem slopeOp_smooth (e : Eigen) (p : InterceptParam)
    (hr : (symbols e).RegularAt p.1) (hg : p.2.1 ≠ 0) :
    ContDiffAt ℝ ∞ (slopeOp e) p := by
  have h (J : ℝ) : ContDiffAt ℝ ∞ (fun x : InterceptParam => (atSpacing x.1 J,x.2)) p :=
    (contDiffAt_fst.fst.prodMk
      ((contDiffAt_const.prodMk contDiffAt_fst.snd.fst.snd).prodMk contDiffAt_fst.snd.snd)).prodMk contDiffAt_snd
  have hO (J : ℝ) : (symbols e).RegularAt (atSpacing p.1 J) := ⟨hr.R,hr.Λ,hr.M,hr.D⟩
  exact ((timeColumnOp_smooth e (atSpacing p.1 1,p.2) (hO 1) hg).comp p (h 1)).sub
    ((timeColumnOp_smooth e (atSpacing p.1 0,p.2) (hO 0) hg).comp p (h 0))

theorem slopeOp_uniform_first (e : Eigen) {K : Set InterceptParam}
    (hc : IsCompact K) (hr : ∀ y ∈ K, (symbols e).RegularAt y.1)
    (hg : ∀ y ∈ K, y.2.1 ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ‖fderiv ℝ (slopeOp e) y‖ ≤ C := by
  have h : ContinuousOn (fun y => ‖fderiv ℝ (slopeOp e) y‖) K := by
    intro y hy
    exact (((slopeOp_smooth e y (hr y hy) (hg y hy)).fderiv_right (m := ∞) (by simp)).continuousAt.norm).continuousWithinAt
  obtain ⟨b,hb⟩ := (hc.image_of_continuousOn h).bddAbove
  exact ⟨max 0 b,le_max_left _ _,fun y hy => (hb ⟨y,hy,rfl⟩).trans (le_max_right _ _)⟩

theorem timeRows_tiltedCoeff (e : Eigen) (p : InterceptParam) (w : Q) :
    tiltedCoeff e p (Pi.single none w) = actualTimeRows e p.1 p.2.1 p.2.2 w := by
  have hspace : spatialMask (Pi.single none w) = (0 : Grad Q) := by
    funext j
    by_cases hj : j = none <;> simp [spatialMask,hj,Pi.single_apply]
  simp only [tiltedCoeff,ContinuousLinearMap.comp_apply,physicalTiltedArrayCLM_apply,
    ← exactTiltedEval_eq,exactTiltedEval,hspace,map_zero,zero_add,timeMask,sideMask,
    Pi.single_eq_same,actualTimeRows] <;> rfl

theorem gradientUnits_single (ε : ℝ) (j : Index) (w : Q) :
    gradientUnits ε (Pi.single j w) = Pi.single j (inputUnits ε w) := by
  funext i
  by_cases h : i = j <;> simp [Pi.single_apply,h]

theorem timeColumn_test_covariance (e : Eigen) (c : SmallFrozen.Coeff)
    (p : InterceptParam) (ε : ℝ) (he : ε ≠ 0) (hr : (symbols e).RegularAt p.1) (w : Q) :
    frozenFineCLM (SmallFrozen.scaleCoeff ε c) (timeColumnOp (e.scaled ε) (physicalIntercept ε p) w) =
      frozenFineCLM c (timeColumnOp e p (inputUnits ε w)) := by
  have h := DFunLike.congr_fun (fine_tilted_coeff_scale e c p ε he hr) (Pi.single none w)
  simp only [ContinuousLinearMap.comp_apply,fineTestMap_apply,gradientUnits_single,timeRows_tiltedCoeff] at h
  simpa only [timeColumnOp_value,frozenFineCLM_apply,physicalIntercept] using h

theorem slope_test_covariance (e : Eigen) (c : SmallFrozen.Coeff)
    (p : InterceptParam) (ε : ℝ) (he : ε ≠ 0) (hr : (symbols e).RegularAt p.1) (w : Q) :
    frozenFineCLM (SmallFrozen.scaleCoeff ε c) (slopeOp (e.scaled ε) (physicalIntercept ε p) w) =
      frozenFineCLM c (slopeOp e p (inputUnits ε w)) := by
  have h (J : ℝ) :
      (atSpacing (physicalIntercept ε p).1 J,(physicalIntercept ε p).2) =
        physicalIntercept ε (atSpacing p.1 J,p.2) := rfl
  simp only [slopeOp,ContinuousLinearMap.sub_apply,map_sub,h]
  have h₀ (J : ℝ) : (symbols e).RegularAt (atSpacing p.1 J) :=
    ⟨hr.R,hr.Λ,hr.M,hr.D⟩
  rw [timeColumn_test_covariance e c (atSpacing p.1 1,p.2) ε he (h₀ 1) w,
    timeColumn_test_covariance e c (atSpacing p.1 0,p.2) ε he (h₀ 0) w]

theorem timeSlope_fine (e : Eigen) (z : Q) (g : ℝ) (a : Fin 2 → ℝ) (w : Q) :
    fine (actualTimeRowsSlope e z g a w) = actualTimeSlope e z g a w := by
  simp only [actualTimeRowsSlope,actualTimeSlope,map_smul]
  rfl

theorem slope_tested_step (e : Eigen) (c : SmallFrozen.Coeff)
    (θ : Point → InterceptParam) (x : Point) (w : Q) (ε : ℝ) (he : ε ≠ 0)
    (hr : ∀ᶠ y in 𝓝 x, (symbols e).RegularAt (θ y).1)
    (hg : (θ x).2.1 ≠ 0) (hθ : ContDiffAt ℝ ∞ θ x) :
    frozenFineCLM (SmallFrozen.scaleCoeff ε c)
      (step none (fun y => actualTimeSlope (e.scaled ε)
        (SmallFrozen.scaleQ ε (θ y).1) (θ y).2.1 (θ y).2.2 w) x) =
      frozenFineCLM c
        ((fderiv ℝ (slopeOp e) (θ x) (step none θ x)) (inputUnits ε w)) := by
  let LP := frozenFineCLM (SmallFrozen.scaleCoeff ε c)
  let LE := ContinuousLinearMap.apply ℝ Block (inputUnits ε w)
  let PE := ContinuousLinearMap.apply ℝ Block w
  let LF := frozenFineCLM c
  let P := physicalIntercept ε ∘ θ
  let f := slopeOp (e.scaled ε) ∘ P
  have hP : ContDiffAt ℝ ∞ P x :=
    (hθ.fst.fst.prodMk (hθ.fst.snd.fst.prodMk (contDiffAt_const.smul hθ.fst.snd.snd))).prodMk hθ.snd
  have hphys := ((slopeOp_smooth (e.scaled ε) (P x)
      (SmallFrozen.regular_scale hr.self_of_nhds ε) hg).comp x hP).differentiableAt (by simp)
  have hn := ((slopeOp_smooth e (θ x) hr.self_of_nhds hg).differentiableAt (by simp)).hasFDerivAt
  have hθd := hθ.differentiableAt (by simp)
  have hPder := LP.hasFDerivAt.comp x (PE.hasFDerivAt.comp x hphys.hasFDerivAt)
  have hNder := ((LF.comp LE).hasFDerivAt.comp x (hn.comp x hθd.hasFDerivAt))
  have heq : (LP ∘ PE ∘ f) =ᶠ[𝓝 x] ((LF.comp LE) ∘ slopeOp e ∘ θ) := by
    filter_upwards [hr] with y hy
    exact slope_test_covariance e c (θ y) ε he hy w
  have hh := DFunLike.congr_fun (hPder.unique (hNder.congr_of_eventuallyEq heq)) (Cartesian.e none)
  have hE : (PE ∘ f) = fun y => actualTimeSlope (e.scaled ε)
        (SmallFrozen.scaleQ ε (θ y).1) (θ y).2.1 (θ y).2.2 w := by
    funext y
    have hval := slopeOp_value (e.scaled ε) (P y) w
    change (PE ∘ f) y = _
    rw [show (PE ∘ f) y = slopeOp (e.scaled ε) (P y) w from rfl, hval] <;> rfl
  rw [← hE]
  have hstep : step none (PE ∘ f) x = PE (step none f x) := by
    change fderiv ℝ (PE ∘ f) x (Cartesian.e none) = _
    rw [(PE.hasFDerivAt.comp x hphys.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply]
    rfl
  rw [hstep]
  exact hh


/-- The actual slope derivative in the signed time singleton has
an explicit factor J. Both state tests are weak, but their two
half-weights cancel this factor exactly. -/
theorem entrance_time_slope_source_norm
    (q : Chart) (e : Eigen) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point)
    (α : Word) (N : ℕ) (m ε G K B : ℝ)
    (hm : 0 < m) (hmin : m ≤ q.J (affineClock t d₀ g x)) (hJ : q.J (affineClock t d₀ g x) ≤ 1)
    (he : 0 < ε) (he₁ : ε ≤ 1) (hN : α.length ≤ N) (hα : 0 < α.length)
    (heq : q.e = e.scaled ε)
    (hq : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hg : ContDiffAt ℝ ∞ g x) (hgn : g x ≠ 0)
    (ha : ∀ i : Axis, ContDiffAt ℝ ∞ (fun y => t y * D (dy i) g y) x)
    (hr : ∀ᶠ y in 𝓝 x, (symbols e).RegularAt (LowerMatrix.normalized ε (state q (affineClock t d₀ g y))))
    (hG : |g x| ≤ G) :
    let F := affineClock t d₀ g
    let z := state q ∘ F
    let a := fun y (i : Axis) => t y * D (dy i) g y
    let θ : Point → InterceptParam := fun y => (LowerMatrix.normalized ε (z y),g y,a y)
    ‖fderiv ℝ (slopeOp e) (θ x)‖ ≤ K →
    ‖step none θ x‖ ≤ B →
    let w := pulledStateJet q F α x
    let c₁ := (symbols e).coeff (θ x).1
    let r := step none (fun y => actualTimeSlope q.e (z y) (g y) (a y) w) x
    let E := g x • (-(α.count none : ℝ) • frozenFineCLM (Top.c q (F x)) r)
    let S := pulledScaledSize q F ε N m x
    let C := G * (α.count none : ℝ) * ‖frozenFineCLM c₁‖ * K * B
    m ^ power α * (Real.sqrt (q.J (F x)) * ‖E‖) ≤ C * S := by
  intro F z a θ hK hB w c₁ r E S C
  let J := q.J (F x)
  have hθ : ContDiffAt ℝ ∞ θ x :=
    ((LowerMatrix.normalized_smooth ε).contDiffAt.comp x hq).prodMk
      (hg.prodMk (contDiffAt_pi.mpr ha))
  have hinv (y : Point) : SmallFrozen.scaleQ ε (θ y).1 = z y := by
    change SmallFrozen.scaleQ ε (LowerMatrix.normalized ε (z y)) = z y
    rcases z y with ⟨v,j,b⟩
    simp [SmallFrozen.scaleQ,LowerMatrix.normalized,smul_smul,he.ne']
  have hc : Top.c q (F x) = SmallFrozen.scaleCoeff ε c₁ := by
    have h := SmallFrozen.coeff_scale he.ne' hr.self_of_nhds
    change (symbols (e.scaled ε)).coeff (SmallFrozen.scaleQ ε (θ x).1) =
      SmallFrozen.scaleCoeff ε c₁ at h
    rw [hinv x,← heq] at h
    exact h
  have h := slope_tested_step e c₁ θ x w ε he.ne' hr hgn hθ
  have hrEq : (fun y => actualTimeSlope (e.scaled ε) (SmallFrozen.scaleQ ε (θ y).1)
      (θ y).2.1 (θ y).2.2 w) =
      (fun y => actualTimeSlope q.e (z y) (g y) (a y) w) := by
    funext y
    rw [hinv y,← heq]
  rw [hrEq,← hc] at h
  let T := fderiv ℝ (slopeOp e) (θ x) (step none θ x)
  have hn : frozenFineCLM (Top.c q (F x)) r = frozenFineCLM c₁ (T (inputUnits ε w)) := h
  have hg₀ := (abs_nonneg _).trans hG
  have hK₀ : 0 ≤ K := (norm_nonneg (fderiv ℝ (slopeOp e) (θ x))).trans hK
  have hB₀ : 0 ≤ B := (norm_nonneg (step none θ x)).trans hB
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hT : ‖T‖ ≤ K*B :=
    ((fderiv ℝ (slopeOp e) (θ x)).le_opNorm (step none θ x)).trans
      (mul_le_mul hK hB (norm_nonneg _) hK₀)
  have hvec : ‖E‖ ≤ C * ‖inputUnits ε w‖ := by
    change ‖g x • (-(α.count none : ℝ) • frozenFineCLM (Top.c q (F x)) r)‖ ≤ _
    rw [hn]
    simp only [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (show 0 ≤ (α.count none : ℝ) from Nat.cast_nonneg _)]
    have ht := (T.le_opNorm (inputUnits ε w)).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
    have hf := ((frozenFineCLM c₁).le_opNorm (T (inputUnits ε w))).trans
      (mul_le_mul_of_nonneg_left ht (norm_nonneg _))
    calc
      _ ≤ G * ((α.count none : ℝ) *
          (‖frozenFineCLM c₁‖ * ((K*B)*‖inputUnits ε w‖))) :=
        mul_le_mul hG
          (mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg _))
          (by positivity) hg₀
      _ = _ := by dsimp [C] <;> ring
  have hJ₀ : 0 ≤ J := hm.le.trans hmin
  have hw := (pulled_scaled_geometry_and_state q F ε x hm hJ₀ hJ hα hN).2
  have hu : ‖inputUnits ε w‖ ≤ ‖SmallDensity.scaled ε w‖ := by
    have h := centralInput_norm ε he.le he₁ (fun _ => w) (none : Index)
    rwa [← gradientUnits_central,gradientUnits_apply] at h
  have hpay : m ^ power α * (Real.sqrt J * ‖E‖) ≤ C * S := calc
    _ ≤ m ^ power α * (Real.sqrt J * (C * ‖inputUnits ε w‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvec (Real.sqrt_nonneg _)) (Real.rpow_nonneg hm.le _)
    _ ≤ m ^ power α * (Real.sqrt J * (C * ‖SmallDensity.scaled ε w‖)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu hC) (Real.sqrt_nonneg _))
        (Real.rpow_nonneg hm.le _)
    _ = C * (m ^ power α * (Real.sqrt J * ‖SmallDensity.scaled ε w‖)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hw hC
  exact hpay

theorem entrance_time_slope_pair_paid
    (q : Chart) (e : Eigen) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point)
    (α : Word) (N : ℕ) (m ε G K B U Z : ℝ)
    (hm : 0 < m) (hmin : m ≤ q.J (affineClock t d₀ g x)) (hJ : q.J (affineClock t d₀ g x) ≤ 1)
    (he : 0 < ε) (he₁ : ε ≤ 1) (hN : α.length ≤ N) (hα : 0 < α.length)
    (heq : q.e = e.scaled ε)
    (hq : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hg : ContDiffAt ℝ ∞ g x) (hgn : g x ≠ 0)
    (ha : ∀ i : Axis, ContDiffAt ℝ ∞ (fun y => t y * D (dy i) g y) x)
    (hr : ∀ᶠ y in 𝓝 x, (symbols e).RegularAt (LowerMatrix.normalized ε (state q (affineClock t d₀ g y))))
    (hG : |g x| ≤ G) (hZ : 0 ≤ Z) (hU : 0 ≤ U)
    (hTest : m ^ power α * (Real.sqrt (q.J (affineClock t d₀ g x)) * Z) ≤ U) :
    let F := affineClock t d₀ g
    let z := state q ∘ F
    let a := fun y (i : Axis) => t y * D (dy i) g y
    let θ : Point → InterceptParam := fun y => (LowerMatrix.normalized ε (z y),g y,a y)
    ‖fderiv ℝ (slopeOp e) (θ x)‖ ≤ K →
    ‖step none θ x‖ ≤ B →
    let w := pulledStateJet q F α x
    let c₁ := (symbols e).coeff (θ x).1
    let r := step none (fun y => actualTimeSlope q.e (z y) (g y) (a y) w) x
    let E := g x • (-(α.count none : ℝ) • frozenFineCLM (Top.c q (F x)) r)
    let S := pulledScaledSize q F ε N m x
    let C := G * (α.count none : ℝ) * ‖frozenFineCLM c₁‖ * K * B
    m ^ (2*power α) * (q.J (F x) * (Z * ‖E‖)) ≤ U * (C*S) := by
  intro F z a θ hK hB w c₁ r E S C
  have hpay := entrance_time_slope_source_norm q e t d₀ g x α N m ε G K B hm hmin hJ he he₁ hN hα
    heq hq hg hgn ha hr hG hK hB
  let J := q.J (F x)
  have hJ₀ : 0 ≤ J := hm.le.trans hmin
  change m ^ power α * (Real.sqrt J * ‖E‖) ≤ C*S at hpay
  have hh := mul_le_mul hTest hpay
    (mul_nonneg (Real.rpow_nonneg hm.le _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))) hU
  calc
    _ = (m ^ power α * (Real.sqrt J * Z)) * (m ^ power α * (Real.sqrt J * ‖E‖)) := by
      rw [show 2 * power α = power α + power α by ring,Real.rpow_add hm]
      calc
        _ = (m ^ power α * m ^ power α) * ((Real.sqrt J)^2 * (Z*‖E‖)) := by rw [Real.sq_sqrt hJ₀]
        _ = _ := by ring
    _ ≤ _ := hh


end MHDFourCusp.MHD.PressureWord.Recovery.Product

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.slopeOp_uniform_first
#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.slope_test_covariance

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.slope_tested_step

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.entrance_time_slope_pair_paid
