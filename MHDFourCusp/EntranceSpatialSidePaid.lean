import MHDFourCusp.EntranceSpatialSideDerivative
import MHDFourCusp.EntranceSpatialNativeDerivative
import MHDFourCusp.EntranceEndpointJoint

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 3600000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Filter Topology
open PressureRows (Chart Eigen Axis D dy clockChange)
open Divergence (dt)
open Recovery.Product
open scoped ContDiff

/-- The actual transverse column in the purely spatial singleton
has no critical spacing loss. The differentiated spacing and the
geometry-only intercept each cost at most one half. -/
theorem entrance_spatial_side_fine_pair
    (e : Eigen) (k : Axis) (N : ℕ) (U : ℝ) {K : Set Q}
    (hKC : IsCompact K) (hU : 1 ≤ U)
    (hrK : ∀ z ∈ K, (symbols e).RegularAt z) :
    ∃ C₀ Cs Cb : ℝ, 0 ≤ C₀ ∧ 0 ≤ Cs ∧ 0 ≤ Cb ∧
    ∀ (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
      (x : Point) (α : Word) (i : Index) (m ε M L G A₁ L₀ : ℝ),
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
    0 ≤ L₀ → |step i (q.J ∘ F) x| ≤ L₀ * Real.sqrt (q.J p) →
    |g x| ≤ G → 0 ≤ A₁ →
    (∀ y z, |A q p y z| ≤ A₁ * (‖y‖*‖z‖)) →
    let H := entranceWordColumn q t d₀ g α p
    let V := ((c q p).Z H, Corrected.B (c q p) H)
    let w := pulledStateJet q F (sideIndex k :: α.erase i) x
    let S := pulledScaledSize q F ε N m x
    let E := g x • (-(α.count i : ℝ) • frozenFineTest (c q p)
      (step i (entrancePressureOperator q t d₀ g) x (Pi.single (sideIndex k) w)))
    let cN := (symbols e).coeff (zN x)
    let C := 6*A₁ * (Real.sqrt (L*StripNorm.testedCost M L)*S *
      (G*(α.count i : ℝ)*‖frozenFineCLM cN‖*S))
    m ^ (2*power α) * |2*A q p V.1 E.1 + ∑ j, 2*A q p (V.2 j) (E.2 j)| ≤
      C * (m ^ (-(1/2 : ℝ)) * (L₀*C₀+Cb) + Cs) := by
  let F₀ := sideSlopeOp e k
  let F₁ := fderiv ℝ F₀
  let F₂ := fderiv ℝ (sideInterceptOp e k)
  have h₀c : ContinuousOn F₀ K := fun y hy => (sideSlopeOp_smooth e k y (hrK y hy)).continuousAt.continuousWithinAt
  have h₁c : ContinuousOn F₁ K := fun y hy =>
    (((sideSlopeOp_smooth e k y (hrK y hy)).fderiv_right (m := ∞) (by simp)).continuousAt).continuousWithinAt
  have h₂c : ContinuousOn F₂ K := fun y hy =>
    (((sideInterceptOp_smooth e k y (hrK y hy)).fderiv_right (m := ∞) (by simp)).continuousAt).continuousWithinAt
  obtain ⟨C₀,hC₀⟩ := hKC.exists_bound_of_continuousOn (f := F₀) h₀c
  obtain ⟨Cs,hCs⟩ := hKC.exists_bound_of_continuousOn (f := F₁) h₁c
  obtain ⟨Cb,hCb⟩ := hKC.exists_bound_of_continuousOn (f := F₂) h₂c
  have hU₀ := zero_le_one.trans hU
  refine ⟨max 0 C₀,max 0 Cs*U,max 0 Cb*U,le_max_left _ _,by positivity,by positivity,?_⟩
  intro q t d₀ g x α i m ε M L G A₁ L₀ F p z zN a hm hmin hJ he he₁ heq hTest hK
    hi hN ht hv hInv hs hz hg ha hr hLow hL₀ hJd hG hA₁ hform H V w S E cN C
  let ξ : Grad Q := Pi.single (sideIndex k) w
  let wN := inputUnits ε w
  let X := frozenFineCLM cN
  let J := q.J p
  let U₀ := Real.sqrt (L*StripNorm.testedCost M L)*S
  let r := m ^ power α
  let K₁ := G*(α.count i : ℝ)*‖X‖
  let C₁ := F₀ ∘ zN
  let B₁ := sideInterceptOp e k ∘ zN
  let E₀ := g x • (-(α.count i : ℝ) • X (step i (q.J ∘ F) x • C₁ x wN))
  let E₁ := g x • (-(α.count i : ℝ) • X (step i C₁ x wN))
  let E₂ := g x • (-(α.count i : ℝ) • X (step i B₁ x (interceptGeometry wN)))
  have hα := List.length_pos_of_mem hi
  have hU₀' : 0 ≤ U₀ := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hG₀ := (abs_nonneg _).trans hG
  have hJ₀ := hm.le.trans hmin
  have hr₀ := Real.rpow_nonneg hm.le (power α)
  have hK₁ : 0 ≤ K₁ := by dsimp only [K₁]; positivity
  have hCsU : 0 ≤ max 0 Cs * U := by positivity
  have hCbU : 0 ≤ max 0 Cb * U := by positivity
  have hzN : ContDiffAt ℝ ∞ zN x := (LowerMatrix.normalized_smooth ε).contDiffAt.comp x hz
  have hlow1 : low [i] = 0 := by
    have hd : degree [i] ≤ 6/5 := by simpa using degree_hi [i]
    rw [low,max_eq_left (by linarith : degree [i]-12 ≤ 0)]
  have hzi : ‖step i zN x‖ ≤ U := by
    have h := hLow [i] (by simp; omega) (by simp; omega)
    rwa [hlow1,Real.rpow_zero,one_mul,jet_cons] at h
  have hDeriv {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
      (T : Q → G) (hT : ContDiffAt ℝ ∞ T (zN x)) :
      step i (T ∘ zN) x = fderiv ℝ T (zN x) (step i zN x) := by
    have hh := ((hT.differentiableAt (by simp)).hasFDerivAt.comp x
      (hzN.differentiableAt (by simp)).hasFDerivAt).fderiv
    change fderiv ℝ (T ∘ zN) x (Cartesian.e i) = _
    rw [hh,ContinuousLinearMap.comp_apply]
    rfl
  have hC₁ : ‖step i C₁ x‖ ≤ max 0 Cs*U := by
    rw [hDeriv F₀ (sideSlopeOp_smooth e k _ (hrK _ hK))]
    exact ((F₁ (zN x)).le_opNorm _).trans
      (mul_le_mul ((hCs _ hK).trans (le_max_right _ _)) hzi (norm_nonneg _) (le_max_left _ _))
  have hB₁ : ‖step i B₁ x‖ ≤ max 0 Cb*U := by
    rw [hDeriv (sideInterceptOp e k) (sideInterceptOp_smooth e k _ (hrK _ hK))]
    exact ((F₂ (zN x)).le_opNorm _).trans
      (mul_le_mul ((hCb _ hK).trans (le_max_right _ _)) hzi (norm_nonneg _) (le_max_left _ _))
  have hQ : SmallFrozen.scaleQ ε (zN x) = z x := by
    change SmallFrozen.scaleQ ε (LowerMatrix.normalized ε (z x)) = z x
    rcases z x with ⟨u,v,w'⟩
    simp [SmallFrozen.scaleQ,LowerMatrix.normalized,smul_smul,he.ne']
  have hc : c q p = SmallFrozen.scaleCoeff ε cN := by
    have hh := SmallFrozen.coeff_scale he.ne' hr.self_of_nhds
    change (symbols (e.scaled ε)).coeff (SmallFrozen.scaleQ ε (zN x)) = _ at hh
    rw [hQ,← heq] at hh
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
    simp [ξ,Pi.single_eq_of_ne,sideIndex]
  have hEq : E = E₀ + J • E₁ + E₂ := by
    change g x • (-(α.count i : ℝ) • fineTestMap (c q p)
      (step i (entrancePressureOperator q t d₀ g) x ξ)) = _
    rw [hOp,entrance_native_operator_derivative_test q e F x i ε (fineTestMap (c q p))
      (fineTestMap cN) hGeom hState ξ he.ne' heq hz hr]
    rw [show ξ = Pi.single (sideIndex k) w from rfl,gradientUnits_single]
    change g x • (-(α.count i : ℝ) • X (fine
      (step i (operator e ∘ zN) x (Pi.single (sideIndex k) wN)))) = _
    rw [side_fine_direction_split e k zN x i wN hzN hr.self_of_nhds]
    change g x • (-(α.count i : ℝ) • X
      (step i (q.J ∘ F) x • C₁ x wN + J • step i C₁ x wN +
      step i B₁ x (interceptGeometry wN))) = _
    simp only [E₀,E₁,E₂,map_add,map_smul,smul_add,smul_smul]
    rw [show g x * (-(α.count i : ℝ) * J) = J * (g x * -(α.count i : ℝ)) by ring,
      ← mul_assoc (g x) (-(α.count i : ℝ)) (step i (q.J ∘ F) x)]
  let β := sideIndex k :: α.erase i
  have hβ : 0 < β.length := by simp [β]
  have hβN : β.length ≤ N := by
    simpa only [β,List.length_cons,(Recovery.removed hi hN).1] using (le_rfl : N ≤ N)
  have hpow : power β ≤ power α := by
    apply power_mono
    have hlen : β.length = α.length := by simp only [β,List.length_cons,(Recovery.removed hi rfl).1]
    have hcnt : β.count none ≤ α.count none := by
      rw [show β = sideIndex k :: α.erase i from rfl,List.count_cons_of_ne (by simp [sideIndex])]
      exact (Recovery.removed hi rfl).2
    have hcnt' : (β.count none : ℝ) ≤ α.count none := by exact_mod_cast hcnt
    unfold degree Weights.degree
    rw [hlen]
    linarith
  have hbase := pulled_scaled_geometry_and_state q F ε x hm hJ₀ hJ hβ hβN
  have hweak : r*(Real.sqrt J*‖wN‖) ≤ S := by
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (inputUnits_norm ε he.le he₁ w) (Real.sqrt_nonneg _)) hr₀).trans
        (weaken hm (hmin.trans hJ) hpow (by positivity) hbase.2)
  have hgeo : r*‖interceptGeometry wN‖ ≤ S := by
    have hh : ‖interceptGeometry wN‖ ≤
        ‖SmallDensity.scaled ε w-Frame.πH (Fin 2) State (SmallDensity.scaled ε w)‖ := by
      rw [Frame.complement]
      change ‖(ε • w.1,ε • w.2.1,(0 : PressureWord.H))‖ ≤ ‖(w.1,ε • w.2.1,(0 : PressureWord.H))‖
      simp only [Prod.norm_def]
      apply max_le_max _ le_rfl
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos he]
      exact mul_le_of_le_one_left (norm_nonneg _) he₁
    exact (mul_le_mul_of_nonneg_left hh hr₀).trans
      (weaken hm (hmin.trans hJ) hpow (norm_nonneg _) hbase.1)
  have hTestV := entrance_fine_test_norm q t d₀ g x α N m hm he heq hTest hK hα hN ht hJ hv hInv hz
  have hTst (v : Block) : ‖g x • (-(α.count i : ℝ) • X v)‖ ≤ K₁*‖v‖ := by
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_neg,
      abs_of_nonneg (show 0 ≤ (α.count i : ℝ) from Nat.cast_nonneg _)]
    calc
      _ ≤ G*((α.count i : ℝ)*(‖X‖*‖v‖)) :=
        mul_le_mul hG (mul_le_mul_of_nonneg_left (X.le_opNorm v) (Nat.cast_nonneg _))
          (by positivity) hG₀
      _ = _ := by dsimp only [K₁]; ring
  have he0 : r*‖E₀‖ ≤ K₁*(L₀*max 0 C₀*S) := by
    have hh := hTst (step i (q.J ∘ F) x • C₁ x wN)
    have hC : ‖C₁ x wN‖ ≤ max 0 C₀*‖wN‖ :=
      ((C₁ x).le_opNorm _).trans (mul_le_mul_of_nonneg_right ((hC₀ _ hK).trans (le_max_right _ _)) (norm_nonneg _))
    have hnorm : ‖step i (q.J ∘ F) x • C₁ x wN‖ ≤ L₀*Real.sqrt J*(max 0 C₀*‖wN‖) := by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul hJd hC (norm_nonneg _) (by positivity)
    have hn := hh.trans (mul_le_mul_of_nonneg_left hnorm hK₁)
    calc
      _ ≤ r*(K₁*(L₀*Real.sqrt J*(max 0 C₀*‖wN‖))) := mul_le_mul_of_nonneg_left hn hr₀
      _ = (K₁*L₀*max 0 C₀)*(r*(Real.sqrt J*‖wN‖)) := by ring
      _ ≤ (K₁*L₀*max 0 C₀)*S := mul_le_mul_of_nonneg_left hweak (by positivity)
      _ = _ := by ring
  have he1 : r*(Real.sqrt J*‖E₁‖) ≤ K₁*(max 0 Cs*U*S) := by
    have h1 := (hTst (step i C₁ x wN)).trans
      (mul_le_mul_of_nonneg_left (((step i C₁ x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hC₁ (norm_nonneg _))) hK₁)
    calc
      _ ≤ r*(Real.sqrt J*(K₁*((max 0 Cs*U)*‖wN‖))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)) hr₀
      _ = (K₁*(max 0 Cs*U))*(r*(Real.sqrt J*‖wN‖)) := by ring
      _ ≤ (K₁*(max 0 Cs*U))*S := mul_le_mul_of_nonneg_left hweak (by positivity)
      _ = _ := by ring
  have he2 : r*‖E₂‖ ≤ K₁*(max 0 Cb*U*S) := by
    have h1 := (hTst (step i B₁ x (interceptGeometry wN))).trans
      (mul_le_mul_of_nonneg_left (((step i B₁ x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hB₁ (norm_nonneg _))) hK₁)
    calc
      _ ≤ r*(K₁*((max 0 Cb*U)*‖interceptGeometry wN‖)) := mul_le_mul_of_nonneg_left h1 hr₀
      _ = (K₁*(max 0 Cb*U))*(r*‖interceptGeometry wN‖) := by ring
      _ ≤ (K₁*(max 0 Cb*U))*S := mul_le_mul_of_nonneg_left hgeo (by positivity)
      _ = _ := by ring
  have b₀ := weak_strong_pair_shift (s := (0:ℝ)) hm hmin (norm_nonneg V) (norm_nonneg E₀)
    hU₀' hTestV (by simpa only [sub_zero] using he0)
  have b₁ := spacing_two_weak_shift (s := (0:ℝ)) hm hJ₀ (norm_nonneg E₁)
    hU₀' hTestV (by simpa only [sub_zero] using he1)
  have b₂ := weak_strong_pair_shift (s := (0:ℝ)) hm hmin (norm_nonneg V) (norm_nonneg E₂)
    hU₀' hTestV (by simpa only [sub_zero] using he2)
  have hNorm : m ^ (2*power α)*(‖V‖*‖E‖) ≤
      U₀*K₁*S * (m ^ (-(1/2 : ℝ))*(L₀ * max 0 C₀ + max 0 Cb * U)+max 0 Cs*U) := by
    rw [hEq]
    have b := (norm_add_le (E₀ + J • E₁) E₂).trans (add_le_add_right (norm_add_le E₀ (J • E₁)) ‖E₂‖)
    have hj0 : 0 ≤ J := hJ₀
    have hbJ : ‖J • E₁‖ = J * ‖E₁‖ := by
      rw [norm_smul J E₁,Real.norm_eq_abs J,abs_of_nonneg hj0]
    rw [hbJ] at b
    calc
      _ ≤ m ^ (2*power α)*(‖V‖*(‖E₀‖+J*‖E₁‖+‖E₂‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b (norm_nonneg _))
          (Real.rpow_nonneg hm.le _)
      _ = m ^ (2*power α)*(‖V‖*‖E₀‖) + m ^ (2*power α)*(J*(‖V‖*‖E₁‖)) +
          m ^ (2*power α)*(‖V‖*‖E₂‖) := by ring
      _ ≤ _ := (add_le_add (add_le_add b₀ b₁) b₂).trans_eq (by
        rw [zero_sub,Real.rpow_zero,one_mul]; ring)
  calc
    _ ≤ m ^ (2*power α) * ((6*A₁)*(‖V‖*‖E‖)) :=
      mul_le_mul_of_nonneg_left (fine_pair_abs_le (A q p) V E A₁ hA₁ hform) (Real.rpow_nonneg hm.le _)
    _ = 6*A₁*(m ^ (2*power α)*(‖V‖*‖E‖)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hNorm (by positivity)).trans_eq
      (by dsimp only [C,U₀,K₁,X]; ring)

end MHDFourCusp.MHD.PressureWord.Top

#print axioms MHDFourCusp.MHD.PressureWord.Top.entrance_spatial_side_fine_pair
