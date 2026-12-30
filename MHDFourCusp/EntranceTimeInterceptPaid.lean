import MHDFourCusp.EntranceTimeInterceptAmplitude

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology
open PressureRows (Chart Eigen Axis D dy)
open Divergence (dt)
open scoped ContDiff

abbrev InterceptParam := Q × ℝ × (Fin 2 → ℝ)

def slotCLM (j : Index) : Q →L[ℝ] Grad Q :=
  ContinuousLinearMap.pi (fun i => if i = j then ContinuousLinearMap.id ℝ Q else 0)

@[simp] theorem slotCLM_apply (j : Index) (w : Q) : slotCLM j w = Pi.single j w := by
  funext i
  by_cases h : i = j
  · subst i
    simp [slotCLM]
  · simp [slotCLM,Pi.single_apply,h]

def interceptOp (e : Eigen) (p : InterceptParam) : Q →L[ℝ] Block :=
  p.2.1⁻¹ • fine.comp ((operator e (atSpacing p.1 0)).comp
    (slotCLM none - ∑ i, p.2.2 i • slotCLM (sideIndex i)))

theorem interceptOp_value (e : Eigen) (p : InterceptParam) (w : Q) :
    interceptOp e p w = actualTimeFine e (atSpacing p.1 0) p.2.1 p.2.2 w := by
  unfold actualTimeFine
  simp only [interceptOp, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.sum_apply, slotCLM_apply,
    map_sub,map_sum,map_smul,tiltedColumn]

theorem interceptOp_smooth (e : Eigen) (p : InterceptParam)
    (hr : (symbols e).RegularAt p.1) (hg : p.2.1 ≠ 0) :
    ContDiffAt ℝ ∞ (interceptOp e) p := by
  have hz : ContDiffAt ℝ ∞ (fun x : InterceptParam => atSpacing x.1 0) p :=
    contDiffAt_fst.fst.prodMk
      ((contDiffAt_const.prodMk contDiffAt_fst.snd.fst.snd).prodMk contDiffAt_fst.snd.snd)
  have hr0 : (symbols e).RegularAt (atSpacing p.1 0) := ⟨hr.R,hr.Λ,hr.M,hr.D⟩
  have hO := (op_smooth hr0).comp p hz
  have ha (i : Fin 2) : ContDiffAt ℝ ∞ (fun x : InterceptParam => x.2.2 i) p :=
    (contDiffAt_pi.mp contDiffAt_snd.snd) i
  have hv : ContDiffAt ℝ ∞ (fun x : InterceptParam =>
      slotCLM none - ∑ i, x.2.2 i • slotCLM (sideIndex i)) p :=
    contDiffAt_const.sub (ContDiffAt.sum fun i _ => (ha i).smul contDiffAt_const)
  exact (contDiffAt_snd.fst.inv hg).smul (contDiffAt_const.clm_comp (hO.clm_comp hv))

/-- Compactness is used only for the normalized coefficients at the
intercept, which is an algebraic spacing-zero evaluation. No inverse
physical spacing is present in this smooth map. -/
theorem interceptOp_uniform_first (e : Eigen) {K : Set InterceptParam}
    (hc : IsCompact K) (hr : ∀ y ∈ K, (symbols e).RegularAt y.1)
    (hg : ∀ y ∈ K, y.2.1 ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ‖fderiv ℝ (interceptOp e) y‖ ≤ C := by
  have h : ContinuousOn (fun y => ‖fderiv ℝ (interceptOp e) y‖) K := by
    intro y hy
    exact (((interceptOp_smooth e y (hr y hy) (hg y hy)).fderiv_right (m := ∞) (by simp)).continuousAt.norm).continuousWithinAt
  obtain ⟨b,hb⟩ := (hc.image_of_continuousOn h).bddAbove
  exact ⟨max 0 b,le_max_left _ _,fun y hy => (hb ⟨y,hy,rfl⟩).trans (le_max_right _ _)⟩

theorem intercept_geometry_strong (q : Chart) (F : Point → Point) (x : Point)
    (α : Word) (N : ℕ) (m ε : ℝ) (hm : 0 < m) (he : 0 ≤ ε) (he₁ : ε ≤ 1)
    (hJ : 0 ≤ q.J (F x)) (hJ1 : q.J (F x) ≤ 1) (hα : 0 < α.length) (hN : α.length ≤ N) :
    m ^ power α * (ε * ‖interceptGeometry (pulledStateJet q F α x)‖) ≤
      pulledScaledSize q F ε N m x := by
  let w := pulledStateJet q F α x
  let z := SmallDensity.scaled ε w
  have h0 : ε * ‖interceptGeometry w‖ ≤ ‖z - Frame.πH (Fin 2) State z‖ := by
    have hS : ‖ε • interceptGeometry w‖ = ε * ‖interceptGeometry w‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg he]
    rw [← hS,Frame.complement]
    change ‖(ε • w.1,ε • w.2.1,(ε • (0 : State × PressureRows.Bundle)))‖ ≤
      ‖(w.1, ε • w.2.1, (0 : State × PressureRows.Bundle))‖
    simp only [Prod.norm_def,norm_smul,Real.norm_eq_abs,abs_of_nonneg he,smul_zero,norm_zero,mul_zero]
    exact max_le_max (by simpa using mul_le_mul_of_nonneg_right he₁ (norm_nonneg w.1)) le_rfl
  exact (mul_le_mul_of_nonneg_left h0 (Real.rpow_nonneg hm.le _)).trans
    (pulled_scaled_geometry_and_state q F ε x hm hJ hJ1 hα hN).1

/-- One weak and one strong factor, at the same physical spacing. -/
theorem weak_strong_pair {m J r X Y U V : ℝ} (hm : 0 < m) (hmin : m ≤ J)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hU : 0 ≤ U)
    (hx : m ^ r * (Real.sqrt J * X) ≤ U) (hy : m ^ r * Y ≤ V) :
    m ^ (2*r) * (X*Y) ≤ m ^ (-(1/2 : ℝ)) * (U*V) := by
  have hd : m ^ (1/2 : ℝ) = Real.sqrt m := (Real.sqrt_eq_rpow _).symm
  have hh : m ^ (2*r+1/2) * (X*Y) ≤ U*V := calc
    _ = (m ^ r * (Real.sqrt m * X)) * (m ^ r * Y) := by
      rw [Real.rpow_add hm,hd, show 2*r = r+r by ring, Real.rpow_add hm]
      ring
    _ ≤ (m ^ r * (Real.sqrt J * X)) * (m ^ r * Y) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hmin) hX) (Real.rpow_nonneg hm.le _))
        (mul_nonneg (Real.rpow_nonneg hm.le _) hY)
    _ ≤ _ := mul_le_mul hx hy (mul_nonneg (Real.rpow_nonneg hm.le _) hY) hU
  have he : m ^ (-(1/2 : ℝ)) * m ^ (2*r+1/2) = m ^ (2*r) := by
    rw [← Real.rpow_add hm]
    congr 1
    ring
  rw [← he,mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hm.le _)

def physicalIntercept (ε : ℝ) (p : InterceptParam) : InterceptParam :=
  (SmallFrozen.scaleQ ε p.1,p.2)

theorem intercept_tested_step (e : Eigen) (c : SmallFrozen.Coeff)
    (θ : Point → InterceptParam) (x : Point) (w : Q) (ε : ℝ) (he : ε ≠ 0)
    (hr : ∀ᶠ y in 𝓝 x, (symbols e).RegularAt (θ y).1)
    (hg : (θ x).2.1 ≠ 0) (hθ : ContDiffAt ℝ ∞ θ x) :
    frozenFineCLM (SmallFrozen.scaleCoeff ε c)
      (step none (fun y => actualTimeFine (e.scaled ε)
        (atSpacing (SmallFrozen.scaleQ ε (θ y).1) 0) (θ y).2.1 (θ y).2.2 w) x) =
      ε • frozenFineCLM c
        ((fderiv ℝ (interceptOp e) (θ x) (step none θ x)) (interceptGeometry w)) := by
  let LP := frozenFineCLM (SmallFrozen.scaleCoeff ε c)
  let LE := ContinuousLinearMap.apply ℝ Block (interceptGeometry w)
  let PE := ContinuousLinearMap.apply ℝ Block w
  let LF := frozenFineCLM c
  let P := physicalIntercept ε ∘ θ
  let f := interceptOp (e.scaled ε) ∘ P
  have hP : ContDiffAt ℝ ∞ P x :=
    (hθ.fst.fst.prodMk (hθ.fst.snd.fst.prodMk (contDiffAt_const.smul hθ.fst.snd.snd))).prodMk hθ.snd
  have hphys := ((interceptOp_smooth (e.scaled ε) (P x)
      (SmallFrozen.regular_scale hr.self_of_nhds ε) hg).comp x hP).differentiableAt (by simp)
  have hn := ((interceptOp_smooth e (θ x) hr.self_of_nhds hg).differentiableAt (by simp)).hasFDerivAt
  have hθd := hθ.differentiableAt (by simp)
  have hPder := LP.hasFDerivAt.comp x (PE.hasFDerivAt.comp x hphys.hasFDerivAt)
  have hNder := ((LF.comp LE).hasFDerivAt.comp x (hn.comp x hθd.hasFDerivAt)).const_smul ε
  have heq : (LP ∘ PE ∘ f) =ᶠ[𝓝 x] (fun y => ε • ((LF.comp LE) ∘ interceptOp e ∘ θ) y) := by
    filter_upwards [hr] with y hy
    simp only [Function.comp_apply,LP,LE,PE,LF,f,P,physicalIntercept,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply,interceptOp_value]
    rw [intercept_fine_scale _ _ _ _ _ _ he hy,intercept_test_scale,intercept_value_geometry]
  have hh := DFunLike.congr_fun (hPder.unique (hNder.congr_of_eventuallyEq heq)) (Cartesian.e none)
  have hE : (PE ∘ f) = fun y => actualTimeFine (e.scaled ε)
        (atSpacing (SmallFrozen.scaleQ ε (θ y).1) 0) (θ y).2.1 (θ y).2.2 w := by
    funext y
    simp only [PE,f,P,physicalIntercept,Function.comp_apply,ContinuousLinearMap.apply_apply,interceptOp_value]
  rw [← hE]
  have hstep : step none (PE ∘ f) x = PE (step none f x) := by
    change fderiv ℝ (PE ∘ f) x (Cartesian.e none) = _
    rw [(PE.hasFDerivAt.comp x hphys.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply]
    rfl
  rw [hstep]
  exact hh

/-- This is the actual intercept part of the signed time singleton,
including the lapse and its word multiplicity. One physical spacing
half-power remains, because the normalized intercept acts only on
the strongly measured geometry. -/
theorem entrance_time_intercept_source_norm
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
    ‖fderiv ℝ (interceptOp e) (θ x)‖ ≤ K →
    ‖step none θ x‖ ≤ B →
    let w := pulledStateJet q F α x
    let c₁ := (symbols e).coeff (θ x).1
    let r := step none (fun y => actualTimeFine q.e (atSpacing (z y) 0) (g y) (a y) w) x
    let E := g x • (-(α.count none : ℝ) • frozenFineCLM (Top.c q (F x)) r)
    let S := pulledScaledSize q F ε N m x
    let C := G * (α.count none : ℝ) * ‖frozenFineCLM c₁‖ * K * B
    m ^ power α * ‖E‖ ≤ C * S := by
  intro F z a θ hK hB w c₁ r E S C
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
  have h := intercept_tested_step e c₁ θ x w ε he.ne' hr hgn hθ
  have hrEq : (fun y => actualTimeFine (e.scaled ε) (atSpacing (SmallFrozen.scaleQ ε (θ y).1) 0)
      (θ y).2.1 (θ y).2.2 w) =
      (fun y => actualTimeFine q.e (atSpacing (z y) 0) (g y) (a y) w) := by
    funext y
    rw [hinv y,← heq]
  rw [hrEq,← hc] at h
  let T := fderiv ℝ (interceptOp e) (θ x) (step none θ x)
  have hn : frozenFineCLM (Top.c q (F x)) r = ε • frozenFineCLM c₁ (T (interceptGeometry w)) := h
  have hg₀ := (abs_nonneg _).trans hG
  have hK₀ : 0 ≤ K := (norm_nonneg (fderiv ℝ (interceptOp e) (θ x))).trans hK
  have hB₀ : 0 ≤ B := (norm_nonneg (step none θ x)).trans hB
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hT : ‖T‖ ≤ K*B :=
    ((fderiv ℝ (interceptOp e) (θ x)).le_opNorm (step none θ x)).trans
      (mul_le_mul hK hB (norm_nonneg _) hK₀)
  have hvec : ‖E‖ ≤ C * (ε * ‖interceptGeometry w‖) := by
    change ‖g x • (-(α.count none : ℝ) • frozenFineCLM (Top.c q (F x)) r)‖ ≤ _
    rw [hn]
    simp only [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (show 0 ≤ (α.count none : ℝ) from Nat.cast_nonneg _),abs_of_nonneg he.le]
    have ht := (T.le_opNorm (interceptGeometry w)).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
    have hf := ((frozenFineCLM c₁).le_opNorm (T (interceptGeometry w))).trans
      (mul_le_mul_of_nonneg_left ht (norm_nonneg _))
    calc
      _ ≤ G * ((α.count none : ℝ) *
          (ε * (‖frozenFineCLM c₁‖ * ((K*B)*‖interceptGeometry w‖)))) :=
        mul_le_mul hG
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf he.le) (Nat.cast_nonneg _))
          (by positivity) hg₀
      _ = _ := by dsimp [C] <;> ring
  have hw := intercept_geometry_strong q F x α N m ε hm he.le he₁
    (hm.le.trans hmin) hJ hα hN
  have hpay : m ^ power α * ‖E‖ ≤ C * S := calc
    _ ≤ m ^ power α * (C * (ε * ‖interceptGeometry w‖)) :=
      mul_le_mul_of_nonneg_left hvec (Real.rpow_nonneg hm.le _)
    _ = C * (m ^ power α * (ε * ‖interceptGeometry w‖)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hw hC
  exact hpay

theorem entrance_time_intercept_pair_paid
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
    ‖fderiv ℝ (interceptOp e) (θ x)‖ ≤ K →
    ‖step none θ x‖ ≤ B →
    let w := pulledStateJet q F α x
    let c₁ := (symbols e).coeff (θ x).1
    let r := step none (fun y => actualTimeFine q.e (atSpacing (z y) 0) (g y) (a y) w) x
    let E := g x • (-(α.count none : ℝ) • frozenFineCLM (Top.c q (F x)) r)
    let S := pulledScaledSize q F ε N m x
    let C := G * (α.count none : ℝ) * ‖frozenFineCLM c₁‖ * K * B
    m ^ (2*power α) * (Z * ‖E‖) ≤ m ^ (-(1/2 : ℝ)) * (U * (C*S)) := by
  intro F z a θ hK hB w c₁ r E S C
  have hpay := entrance_time_intercept_source_norm q e t d₀ g x α N m ε G K B hm hmin hJ he he₁ hN hα
    heq hq hg hgn ha hr hG hK hB
  exact weak_strong_pair hm hmin hZ (norm_nonneg _) hU hTest hpay


end MHDFourCusp.MHD.PressureWord.Recovery.Product

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.interceptOp_uniform_first
#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.intercept_geometry_strong
#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.weak_strong_pair

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.entrance_time_intercept_pair_paid
