import MHDFourCusp.EntrancePureSpatialCurrent
import MHDFourCusp.EntranceEndpointJointOtherTests

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2800000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology
open PressureRows (Chart Eigen)
open scoped ContDiff

/-- The whole spatial input of one singleton carries no replacement
loss in the weak energy. Unlike the fine test, the rough and
geometric tests need no spacing-zero affine split of this source. -/
theorem entrance_pure_spatial_other_source
    (e : Eigen) (N : ℕ) (U : ℝ) {K : Set Q}
    (hKC : IsCompact K) (hU : 1 ≤ U)
    (hrK : ∀ z ∈ K, (symbols e).RegularAt z) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
    ∀ (q : Chart) (F : Point → Point) (x : Point) (α : Word) (i : Index)
       (m ε l G : ℝ) (out un : Rows →L[ℝ] TestBlock),
    let p := F x
    let z := state q ∘ F
    let zN := LowerMatrix.normalized ε ∘ z
    0 < m → m ≤ q.J p → q.J p ≤ 1 →
    0 < ε → ε ≤ 1 → q.e = e.scaled ε →
    zN x ∈ K → i ∈ α → α.length = N →
    ContDiffAt ℝ ∞ z x →
    (∀ᶠ y in 𝓝 x, (symbols e).RegularAt (zN y)) →
    (∀ β : Word, β.length ≤ N → 2*β.length ≤ N+1 →
      m ^ low β * ‖jet β zN x‖ ≤ U) →
    |l| ≤ G →
    (∀ v, out (scaleRows ε 1 v) = ε • un v) →
    (∀ v, out (scaleRows 1 ε⁻¹ v) = un v) →
    let O := operator q.e ∘ z
    let ξ := spatialMask (jet (α.erase i) (gradient z) x)
    let R := l • (-(α.count i : ℝ) • step i O x ξ)
    let S := pulledScaledSize q F ε N m x
    m ^ power α * (Real.sqrt (q.J p) * ‖out R‖) ≤
      G * (α.count i : ℝ) * ‖un‖ * C₀ * S := by
  let hCO : Q → Q →L[ℝ] (Grad Q →L[ℝ] Rows) := fderiv ℝ (operator e)
  have hOc : ContinuousOn hCO K := fun y hy =>
    (((op_smooth (hrK y hy)).fderiv_right (m := ∞) (by simp)).continuousAt).continuousWithinAt
  obtain ⟨B,hB⟩ := hKC.exists_bound_of_continuousOn (f := hCO) hOc
  let C₀ := max 0 B * U
  have hU₀ := zero_le_one.trans hU
  refine ⟨C₀,by dsimp only [C₀]; positivity,?_⟩
  intro q F x α i m ε l G out un p z zN hm hmin hJ he he₁ heq hK hi hN hz hr hLow
    hG hGeom hState O ξ R S
  let ξN := gradientUnits ε ξ
  let J := q.J p
  let r := m ^ power α
  let QN := operator e ∘ zN
  have hJ₀ := hm.le.trans hmin
  have hr₀ := Real.rpow_nonneg hm.le (power α)
  have hG₀ := (abs_nonneg _).trans hG
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hα := List.length_pos_of_mem hi
  have hsz : ContDiffAt ℝ ∞ zN x := (LowerMatrix.normalized_smooth ε).contDiffAt.comp x hz
  have hlow1 : low [i] = 0 := by
    have hd : degree [i] ≤ 6/5 := by simpa using degree_hi [i]
    rw [low,max_eq_left (by linarith : degree [i]-12 ≤ 0)]
  have hzi : ‖step i zN x‖ ≤ U := by
    have h := hLow [i] (by simp; omega) (by simp; omega)
    rwa [hlow1,Real.rpow_zero,one_mul,jet_cons] at h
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
  have hξN : r * (Real.sqrt J * ‖ξN‖) ≤ S := by
    rw [← mul_assoc,← abs_of_nonneg (mul_nonneg hr₀ (Real.sqrt_nonneg _)),← Real.norm_eq_abs,← norm_smul]
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro j
    rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),mul_assoc]
    by_cases hj : j = none
    · subst j
      simp [ξN,ξ,gradientUnits_apply,spatialMask]
    · let β := j :: α.erase i
      have hβ : 0 < β.length := by simp [β]
      have hn : β.length = N := (Recovery.removed hi hN).1
      have hh : power β ≤ power α := by
        apply power_mono
        have hlen : β.length = α.length := hn.trans hN.symm
        have hcnt : β.count none ≤ α.count none := by
          rw [show β = j :: α.erase i from rfl,List.count_cons_of_ne hj]
          exact (Recovery.removed hi hN).2
        have hcnt' : (β.count none : ℝ) ≤ α.count none := by exact_mod_cast hcnt
        unfold degree Weights.degree
        rw [hlen]
        linarith
      have hw : ξN j = inputUnits ε (pulledStateJet q F β x) := by
        change inputUnits ε (spatialMask (jet (α.erase i) (gradient z) x) j) =
          inputUnits ε (jet β z x)
        rw [show spatialMask (jet (α.erase i) (gradient z) x) j =
          jet (α.erase i) (gradient z) x j by simp [spatialMask,hj]]
        rw [jet_gradient hz,show β = j :: α.erase i from rfl,jet_cons]
      rw [hw]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (inputUnits_norm ε he.le he₁ _)
        (Real.sqrt_nonneg _)) hr₀).trans
        (weaken hm (hmin.trans hJ) hh (by positivity)
          (pulled_scaled_geometry_and_state q F ε x hm hJ₀ hJ hβ hn.le).2)
  have hEq : out R = l • (-(α.count i : ℝ) • un (step i QN x ξN)) := by
    unfold R
    rw [map_smul,map_smul,entrance_native_operator_derivative_test q e F x i ε out un
      hGeom hState ξ he.ne' heq hz hr]
  have hb : ‖out R‖ ≤ (G*(α.count i : ℝ)*‖un‖*C₀) * ‖ξN‖ := by
    rw [hEq,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_neg,
      abs_of_nonneg (show 0 ≤ (α.count i : ℝ) from Nat.cast_nonneg _)]
    have hh := ((step i QN x).le_opNorm ξN).trans (mul_le_mul_of_nonneg_right hCoeff (norm_nonneg ξN))
    calc
      _ ≤ G*((α.count i : ℝ)*(‖un‖*(C₀*‖ξN‖))) :=
        mul_le_mul hG (mul_le_mul_of_nonneg_left ((un.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left hh (norm_nonneg _))) (Nat.cast_nonneg _))
          (by positivity) hG₀
      _ = _ := by ring
  calc
    _ ≤ r*(Real.sqrt J*((G*(α.count i : ℝ)*‖un‖*C₀)*‖ξN‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)) hr₀
    _ = (G*(α.count i : ℝ)*‖un‖*C₀)*(r*(Real.sqrt J*‖ξN‖)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hξN (by positivity)

end MHDFourCusp.MHD.PressureWord.Recovery.Product

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.entrance_pure_spatial_other_source
