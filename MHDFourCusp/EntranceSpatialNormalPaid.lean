import MHDFourCusp.EntranceSpatialNativeDerivative
import MHDFourCusp.EntranceEndpointJoint

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2700000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Filter Topology
open PressureRows (Chart Eigen Axis D dy clockChange)
open Divergence (dt)
open Recovery.Product
open scoped ContDiff

/-- The normal input in the pure spatial singleton is paired
strongly, using the recovered normal word. This is the term in the
real pressure operator, not in a frozen surrogate. -/
theorem entrance_spatial_normal_fine_pair
    (e : Eigen) (N : ℕ) (U : ℝ) {K : Set Q}
    (hKC : IsCompact K) (hU : 1 ≤ U)
    (hrK : ∀ z ∈ K, (symbols e).RegularAt z) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
    ∀ (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
      (x : Point) (α : Word) (i : Index) (m ε M L G A₁ C : ℝ),
    let F := affineClock t d₀ g
    let p := F x
    let z := state q ∘ F
    let zN := LowerMatrix.normalized ε ∘ z
    let a := fun y (j : Axis) => t y * D (dy j) g y
    0 < m → m ≤ q.J p → q.J p ≤ 1 →
    0 < ε → ε ≤ 1 → q.e = e.scaled ε →
    StripNorm.UniformTest (symbols e) Top.form K M L → zN x ∈ K →
    i ∈ α → α.length = N → t dt = 1 →
    (∀ᶠ y in 𝓝 x, q.Valid (F y)) →
    (∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y) →
    PressureWord.Smooth q p →
    ContDiffAt ℝ ∞ z x → ContDiffAt ℝ ∞ g x →
    (∀ j, ContDiffAt ℝ ∞ (fun y => a y j) x) →
    (∀ᶠ y in 𝓝 x, (symbols e).RegularAt (zN y)) →
    (∀ β : Word, β.length ≤ N → 2*β.length ≤ N+1 →
      m ^ low β * ‖jet β zN x‖ ≤ U) →
    |g x| ≤ G → 0 ≤ A₁ →
    (∀ y z, |A q p y z| ≤ A₁ * (‖y‖*‖z‖)) →
    let H := entranceWordColumn q t d₀ g α p
    let V := ((c q p).Z H, Corrected.B (c q p) H)
    let w := pulledStateJet q F (normalIndex :: α.erase i) x
    let S := pulledScaledSize q F ε N m x
    m ^ (power α+3/10)*‖w.2.2‖ ≤ C*S →
    let E := g x • (-(α.count i : ℝ) • frozenFineTest (c q p)
      (step i (entrancePressureOperator q t d₀ g) x (Pi.single normalIndex w)))
    let cN := (symbols e).coeff (zN x)
    m ^ (2*power α) * |2*A q p V.1 E.1 + ∑ j, 2*A q p (V.2 j) (E.2 j)| ≤
      m ^ (-(4/5 : ℝ)) *
        (6*A₁ * (Real.sqrt (L*StripNorm.testedCost M L)*S *
          (G*(α.count i : ℝ)*‖fineTestMap cN‖*C₀*max 1 C*S))) := by
  let hCO : Q → Q →L[ℝ] (Grad Q →L[ℝ] Rows) := fderiv ℝ (operator e)
  have hOc : ContinuousOn hCO K := fun y hy =>
    (((op_smooth (hrK y hy)).fderiv_right (m := ∞) (by simp)).continuousAt).continuousWithinAt
  obtain ⟨B,hB⟩ := hKC.exists_bound_of_continuousOn (f := hCO) hOc
  let C₀ := max 0 B * U
  have hU₀ := zero_le_one.trans hU
  refine ⟨C₀,by dsimp only [C₀]; positivity,?_⟩
  intro q t d₀ g x α i m ε M L G A₁ C F p z zN a hm hmin hJ he he₁ heq hTest hK
    hi hN ht hv hInv hs hz hg ha hr hLow hG hA₁ hform H V w S hw E cN
  let ξ : Grad Q := Pi.single normalIndex w
  let ξN := gradientUnits ε ξ
  let U₀ := Real.sqrt (L*StripNorm.testedCost M L)*S
  let r := m ^ (power α+3/10)
  let K₀ := G*(α.count i : ℝ)*‖fineTestMap cN‖*C₀
  have hα := List.length_pos_of_mem hi
  have hU₀' : 0 ≤ U₀ := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hG₀ := (abs_nonneg _).trans hG
  have hr₀ : 0 ≤ r := Real.rpow_nonneg hm.le _
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hK₀ : 0 ≤ K₀ := by dsimp only [K₀]; positivity
  have hw' := entrance_spatial_normal_full_budget q F x α i N m ε C hm hmin hJ he.le he₁ hi hN hw
  have hξN : r * ‖ξN‖ ≤ max 1 C*S :=
    (mul_le_mul_of_nonneg_left (entrance_spatial_normal_array_units ε w) hr₀).trans hw'
  have hZ := entrance_fine_test_norm q t d₀ g x α N m hm he heq hTest hK hα hN ht hJ hv hInv hz
  have hsz : ContDiffAt ℝ ∞ zN x := (LowerMatrix.normalized_smooth ε).contDiffAt.comp x hz
  have hlow1 : low [i] = 0 := by
    have hd : degree [i] ≤ 6/5 := by simpa using degree_hi [i]
    rw [low,max_eq_left (by linarith : degree [i]-12 ≤ 0)]
  have hzi : ‖step i zN x‖ ≤ U := by
    have h := hLow [i] (by simp; omega) (by simp; omega)
    rwa [hlow1,Real.rpow_zero,one_mul,jet_cons] at h
  let QN := operator e ∘ zN
  have hQ (y : Point) : SmallFrozen.scaleQ ε (zN y) = z y := by
    change SmallFrozen.scaleQ ε (LowerMatrix.normalized ε (z y)) = z y
    rcases z y with ⟨u,v,w'⟩
    simp [SmallFrozen.scaleQ,LowerMatrix.normalized,smul_smul,he.ne']
  have hc : c q p = SmallFrozen.scaleCoeff ε cN := by
    have hh := SmallFrozen.coeff_scale he.ne' hr.self_of_nhds
    change (symbols (e.scaled ε)).coeff (SmallFrozen.scaleQ ε (zN x)) = _ at hh
    rw [hQ x,← heq] at hh
    exact hh
  have hGeom (v : Rows) : fineTestMap (c q p) (scaleRows ε 1 v) = ε • fineTestMap cN v := by
    rw [hc,fineTestMap_apply,fineTestMap_apply]
    exact row_frozen_fine_scale ε ε 1 (one_mul ε) cN v
  have hState (v : Rows) : fineTestMap (c q p) (scaleRows 1 ε⁻¹ v) = fineTestMap cN v := by
    rw [hc,fineTestMap_apply,fineTestMap_apply,row_frozen_fine_scale ε 1 ε⁻¹
      (inv_mul_cancel₀ he.ne'),one_smul]
  have hOp : step i (entrancePressureOperator q t d₀ g) x ξ =
      step i (operator q.e ∘ z) x ξ := by
    apply entrance_spatial_only_step q t d₀ g x i ξ _ hs hz hg hInv.self_of_nhds.1 ha
    simp [ξ,Pi.single_eq_of_ne,normalIndex]
  have hEq : E = g x • (-(α.count i : ℝ) • fineTestMap cN (step i QN x ξN)) := by
    change g x • (-(α.count i : ℝ) • fineTestMap (c q p)
      (step i (entrancePressureOperator q t d₀ g) x ξ)) = _
    rw [hOp,entrance_native_operator_derivative_test q e F x i ε (fineTestMap (c q p))
      (fineTestMap cN) hGeom hState ξ he.ne' heq hz hr]
  have hDeriv : step i QN x = hCO (zN x) (step i zN x) := by
    have h := (((op_smooth (hrK _ hK)).differentiableAt (by simp)).hasFDerivAt.comp x
      (hsz.differentiableAt (by simp)).hasFDerivAt).fderiv
    change fderiv ℝ QN x (Cartesian.e i) = _
    rw [h,ContinuousLinearMap.comp_apply]
    rfl
  have hCoeff : ‖step i QN x‖ ≤ C₀ := by
    rw [hDeriv]
    exact ((hCO (zN x)).le_opNorm _).trans
      (mul_le_mul ((hB _ hK).trans (le_max_right _ _)) hzi (norm_nonneg _) (le_max_left _ _))
  have hE : ‖E‖ ≤ K₀*‖ξN‖ := by
    rw [hEq,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_neg,
      abs_of_nonneg (show 0 ≤ (α.count i : ℝ) from Nat.cast_nonneg _)]
    have hn := ((step i QN x).le_opNorm ξN).trans
      (mul_le_mul_of_nonneg_right hCoeff (norm_nonneg _))
    calc
      _ ≤ G*((α.count i : ℝ)*(‖fineTestMap cN‖*(C₀*‖ξN‖))) :=
        mul_le_mul hG (mul_le_mul_of_nonneg_left (((fineTestMap cN).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left hn (norm_nonneg _))) (Nat.cast_nonneg _))
          (by positivity) hG₀
      _ = _ := by dsimp only [K₀]; ring
  have hEp : r * ‖E‖ ≤ K₀*(max 1 C*S) := calc
    _ ≤ r*(K₀*‖ξN‖) := mul_le_mul_of_nonneg_left hE hr₀
    _ = K₀*(r*‖ξN‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hξN hK₀
  have hh : m ^ (power α - (-(3/10 : ℝ))) * ‖E‖ ≤ K₀*(max 1 C*S) := by
    simpa only [sub_neg_eq_add] using hEp
  have hpair := weak_strong_pair_shift hm hmin (norm_nonneg V) (norm_nonneg E) hU₀' hZ hh
  calc
    _ ≤ m ^ (2*power α) * ((6*A₁)*(‖V‖*‖E‖)) :=
      mul_le_mul_of_nonneg_left (fine_pair_abs_le (A q p) V E A₁ hA₁ hform)
        (Real.rpow_nonneg hm.le _)
    _ = (6*A₁) * (m ^ (2*power α) * (‖V‖*‖E‖)) := by ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hpair (show 0 ≤ 6*A₁ by positivity)
      norm_num at h
      exact h.trans_eq (by dsimp only [U₀,K₀]; ring)

end MHDFourCusp.MHD.PressureWord.Top

#print axioms MHDFourCusp.MHD.PressureWord.Top.entrance_spatial_normal_fine_pair
