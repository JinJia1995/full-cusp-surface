import MHDFourCusp.EntranceOffTimeSlopeActual

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology
open PressureRows (Chart Eigen Axis D dy)
open scoped ContDiff

theorem intercept_tested_direction (e : Eigen) (c : SmallFrozen.Coeff)
    (θ : Point → InterceptParam) (x : Point) (i : Index) (w : Q) (ε : ℝ) (he : ε ≠ 0)
    (hr : ∀ᶠ y in 𝓝 x, (symbols e).RegularAt (θ y).1)
    (hg : (θ x).2.1 ≠ 0) (hθ : ContDiffAt ℝ ∞ θ x) :
    frozenFineCLM (SmallFrozen.scaleCoeff ε c)
      (step i (fun y => actualTimeFine (e.scaled ε)
        (atSpacing (SmallFrozen.scaleQ ε (θ y).1) 0) (θ y).2.1 (θ y).2.2 w) x) =
      ε • frozenFineCLM c
        ((fderiv ℝ (interceptOp e) (θ x) (step i θ x)) (interceptGeometry w)) := by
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
  have hh := DFunLike.congr_fun (hPder.unique (hNder.congr_of_eventuallyEq heq)) (Cartesian.e i)
  have hE : (PE ∘ f) = fun y => actualTimeFine (e.scaled ε)
        (atSpacing (SmallFrozen.scaleQ ε (θ y).1) 0) (θ y).2.1 (θ y).2.2 w := by
    funext y
    simp only [PE,f,P,physicalIntercept,Function.comp_apply,ContinuousLinearMap.apply_apply,interceptOp_value]
  rw [← hE]
  have hstep : step i (PE ∘ f) x = PE (step i f x) := by
    change fderiv ℝ (PE ∘ f) x (Cartesian.e i) = _
    rw [(PE.hasFDerivAt.comp x hphys.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply]
    rfl
  rw [hstep]
  exact hh


/-- One weak test and a strongly measured geometry column leave a half-power.
The time-for-space replacement contributes the remaining three tenths. -/
theorem entrance_offtime_intercept_pair_paid
    (q : Chart) (e : Eigen) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point)
    (α : Word) (i : Index) (N : ℕ) (m ε G K B U Z : ℝ)
    (hm : 0 < m) (hmin : m ≤ q.J (affineClock t d₀ g x)) (hJ : q.J (affineClock t d₀ g x) ≤ 1)
    (he : 0 < ε) (he₁ : ε ≤ 1) (hN : α.length ≤ N) (hiα : i ∈ α)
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
    ‖step i θ x‖ ≤ B →
    let w := pulledStateJet q F (none :: α.erase i) x
    let c₁ := (symbols e).coeff (θ x).1
    let r := step i (fun y => actualTimeFine q.e (atSpacing (z y) 0) (g y) (a y) w) x
    let E := g x • (-(α.count i : ℝ) • frozenFineCLM (Top.c q (F x)) r)
    let S := pulledScaledSize q F ε N m x
    let C := G * (α.count i : ℝ) * ‖frozenFineCLM c₁‖ * K * B
    m ^ (2*power α) * (Z * ‖E‖) ≤ m ^ (-(4/5 : ℝ)) * (U * (C*S)) := by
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
  have h := intercept_tested_direction e c₁ θ x i w ε he.ne' hr hgn hθ
  have hrEq : (fun y => actualTimeFine (e.scaled ε) (atSpacing (SmallFrozen.scaleQ ε (θ y).1) 0)
      (θ y).2.1 (θ y).2.2 w) =
      (fun y => actualTimeFine q.e (atSpacing (z y) 0) (g y) (a y) w) := by
    funext y
    rw [hinv y,← heq]
  rw [hrEq,← hc] at h
  let T := fderiv ℝ (interceptOp e) (θ x) (step i θ x)
  have hn : frozenFineCLM (Top.c q (F x)) r = ε • frozenFineCLM c₁ (T (interceptGeometry w)) := h
  have hg₀ := (abs_nonneg _).trans hG
  have hK₀ : 0 ≤ K := (norm_nonneg (fderiv ℝ (interceptOp e) (θ x))).trans hK
  have hB₀ : 0 ≤ B := (norm_nonneg (step i θ x)).trans hB
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hT : ‖T‖ ≤ K*B :=
    ((fderiv ℝ (interceptOp e) (θ x)).le_opNorm (step i θ x)).trans
      (mul_le_mul hK hB (norm_nonneg _) hK₀)
  have hvec : ‖E‖ ≤ C * (ε * ‖interceptGeometry w‖) := by
    change ‖g x • (-(α.count i : ℝ) • frozenFineCLM (Top.c q (F x)) r)‖ ≤ _
    rw [hn]
    simp only [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (show 0 ≤ (α.count i : ℝ) from Nat.cast_nonneg _),abs_of_nonneg he.le]
    have ht := (T.le_opNorm (interceptGeometry w)).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
    have hf := ((frozenFineCLM c₁).le_opNorm (T (interceptGeometry w))).trans
      (mul_le_mul_of_nonneg_left ht (norm_nonneg _))
    calc
      _ ≤ G * ((α.count i : ℝ) *
          (ε * (‖frozenFineCLM c₁‖ * ((K*B)*‖interceptGeometry w‖)))) :=
        mul_le_mul hG
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf he.le) (Nat.cast_nonneg _))
          (by positivity) hg₀
      _ = _ := by dsimp [C] <;> ring
  let β := none :: α.erase i
  have hβ : 0 < β.length := by simp [β]
  have hβN : β.length ≤ N := by
    rw [show β.length = α.length by
      simp only [β,List.length_cons,List.length_erase_of_mem hiα]
      have hl := List.length_pos_of_mem hiα
      omega]
    exact hN
  have hw₀ := intercept_geometry_strong q F x β N m ε hm he.le he₁
    (hm.le.trans hmin) hJ hβ hβN
  have hw : m ^ (power α + 3/10) * (ε * ‖interceptGeometry w‖) ≤ S :=
    weaken hm (hmin.trans hJ) (shift_le hiα none) (by positivity) hw₀
  have hpay : m ^ (power α + 3/10) * ‖E‖ ≤ C * S := calc
    _ ≤ m ^ (power α + 3/10) * (C * (ε * ‖interceptGeometry w‖)) :=
      mul_le_mul_of_nonneg_left hvec (Real.rpow_nonneg hm.le _)
    _ = C * (m ^ (power α + 3/10) * (ε * ‖interceptGeometry w‖)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hw hC
  have hp : m ^ (power α - (-(3/10 : ℝ))) * ‖E‖ ≤ C*S := by
    simpa only [sub_neg_eq_add] using hpay
  simpa only [show -(3/10 : ℝ)-1/2 = -(4/5 : ℝ) by norm_num] using
    weak_strong_pair_shift hm hmin hZ (norm_nonneg E) hU hTest hp

end MHDFourCusp.MHD.PressureWord.Recovery.Product

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.entrance_offtime_intercept_pair_paid
