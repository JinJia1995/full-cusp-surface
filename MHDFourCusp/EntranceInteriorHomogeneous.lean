import MHDFourCusp.TiltedInteriorStateTame

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2200000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Filter Topology
open PressureRows (Chart Eigen Axis D dy clockChange)
open Divergence (dt)
open Recovery.Product
open scoped ContDiff

/-- The full interior fine pairing is homogeneous in the actual
packed energy. Derivatives of the prescribed clock only contribute
bounded coefficients, even when every coefficient hit falls there.
The two weak factors spend one power of spacing; the short words
return three fifths. -/
theorem entrance_interior_homogeneous_pair
    (e : Eigen) (N : ℕ) (U : ℝ) {K : Set Q}
    (hKC : IsCompact K) (hU : 1 ≤ U)
    (hrK : ∀ z ∈ K, (symbols e).RegularAt z) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
    ∀ (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
      (x : Point) (α : Word) (m ε M L G A₁ Γ : ℝ),
    let F := affineClock t d₀ g
    let p := F x
    let z := state q ∘ F
    let zN := LowerMatrix.normalized ε ∘ z
    let a := fun y (i : Axis) => t y * D (dy i) g y
    0 < m → m ≤ q.J p → q.J p ≤ 1 →
    0 < ε → ε ≤ 1 → q.e = e.scaled ε →
    StripNorm.UniformTest (symbols e) Top.form K M L → zN x ∈ K →
    0 < α.length → α.length = N → 1 ≤ power α → t dt = 1 →
    (∀ᶠ y in 𝓝 x, q.Valid (F y)) →
    (∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y) →
    PressureWord.Smooth q p →
    ContDiffAt ℝ ∞ z x → ContDiffAt ℝ ∞ g x →
    (∀ i, ContDiffAt ℝ ∞ (fun y => a y i) x) →
    (∀ᶠ y in 𝓝 x, (symbols e).RegularAt (zN y)) →
    (∀ β : Word, β.length ≤ N → 2*β.length ≤ N+1 →
      m ^ low β * ‖jet β zN x‖ ≤ U) →
    0 ≤ Γ →
    (∀ (ν : ClockBranch) (β : Word), β.length ≤ N →
      ‖jet β (clockScalar (F := Grad Q →L[ℝ] Rows)
        (fun y => clockWeight (g y) (a y) ν)) x‖ ≤ Γ) →
    |g x| ≤ G → 0 ≤ A₁ →
    (∀ y z, |A q p y z| ≤ A₁ * (‖y‖*‖z‖)) →
    let H := entranceWordColumn q t d₀ g α p
    let V := ((c q p).Z H, Corrected.B (c q p) H)
    let P := entrancePressureOperator q t d₀ g
    let E := frozenFineTest (c q p) (-(g x • interior 2 α P (gradient z) x))
    let c₁ := (symbols e).coeff (zN x)
    let S := pulledScaledSize q F ε N m x
    m ^ (2*power α) * |2*A q p V.1 E.1 + ∑ i, 2*A q p (V.2 i) (E.2 i)| ≤
      m ^ (-(2/5 : ℝ)) *
        (6*A₁ * (Real.sqrt (L * StripNorm.testedCost M L) * S *
          (G * ‖fineTestMap c₁‖ * Γ * C₀ * S))) := by
  let P₀ := ∑ ν : ClockBranch, ‖clockMaskCLM ν‖
  have hP₀ : 0 ≤ P₀ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hUpos : 0 ≤ U := zero_le_one.trans hU
  obtain ⟨C,hC,hComp⟩ := composition N N hKC (zero_le_one.trans hU)
    (fun z hz => op_smooth (hrK z hz))
  let C₀ := 4 * ((2:ℝ)^N * ((2:ℝ)^N * ((C*P₀)*U)))
  refine ⟨C₀,by dsimp [C₀]; positivity,?_⟩
  intro q t d₀ g x α m ε M L G A₁ Γ F p z zN a hm hmin hJ he he₁ heq hTest hnK
    hα hN hp ht hv hi h hs hg ha hr hLow hΓ hClock hG hA₁ hform H V P E c₁ S
  let J := q.J p
  let T := S / (ε * Real.sqrt J)
  let r := m ^ (power α - 3/5)
  let U₀ := Real.sqrt (L * StripNorm.testedCost M L) * S
  have hm₁ := hmin.trans hJ
  have hT : 0 ≤ T := div_nonneg (Real.sqrt_nonneg _) (mul_nonneg he.le (Real.sqrt_nonneg _))
  have hG₀ := (abs_nonneg _).trans hG
  have hU₀ : 0 ≤ U₀ := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hzn := (LowerMatrix.normalized_smooth ε).contDiffAt.comp x hs
  have hzt := normalized_state_tame q F x N m ε U hm hmin hJ he he₁ hU hs hLow
  have hAt : Tame N m T C (operator e ∘ zN) x :=
    fun β hβ => hComp hm hm₁ hT hzn hnK hzt β hβ hβ
  have hYt := tame_const_scale zN x N m T U ε hm he.le hzn hzt
  let Y := fun y => ε • zN y
  let B := tiltedCoeff e ∘ (fun y => (zN y,g y,a y) : Point → InterceptParam)
  let f := interior 2 α B (gradient Y) x
  have hraw := tilted_interior_clock_bound e zN g a Y x α N m T (ε*U) C P₀ Γ
    hm hm₁ hT (mul_nonneg he.le (zero_le_one.trans hU)) hC hP₀ hΓ hN.le hp
    hg hi.self_of_nhds.1 ha ((op_smooth (hrK _ hnK)).comp x hzn)
    (hzn.const_smul ε) hAt hYt
    (fun ν => Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ ν)) hClock
  have hraw' : r * ‖f‖ ≤ Γ * C₀ * (ε*T) := hraw.trans_eq (by dsimp [C₀]; ring)
  have hεz : SmallFrozen.scaleQ ε (zN x) = z x := by
    change SmallFrozen.scaleQ ε (LowerMatrix.normalized ε (z x)) = z x
    rcases z x with ⟨w,k,v⟩
    simp [SmallFrozen.scaleQ,LowerMatrix.normalized,smul_smul,he.ne']
  have hc : c q p = SmallFrozen.scaleCoeff ε c₁ := by
    have ha := SmallFrozen.coeff_scale he.ne' hr.self_of_nhds
    change (symbols (e.scaled ε)).coeff (SmallFrozen.scaleQ ε (zN x)) = SmallFrozen.scaleCoeff ε c₁ at ha
    rw [hεz,← heq] at ha
    exact ha
  have hEq := entrance_interior_normalized q e c₁ t d₀ g x α ε he heq h hs hg hi.self_of_nhds.1 ha hr
  rw [← hc] at hEq
  have heq' : E = -(g x • fineTestMap c₁ f) := by
    change fineTestMap (c q p) (-(g x • interior 2 α P (gradient z) x)) = _
    rw [map_neg,map_smul,fineTestMap_apply,hEq,fineTestMap_apply] <;> rfl
  have hE : ‖E‖ ≤ (G * ‖fineTestMap c₁‖) * ‖f‖ := by
    rw [heq',norm_neg,norm_smul,Real.norm_eq_abs,mul_assoc]
    exact mul_le_mul hG ((fineTestMap c₁).le_opNorm f) (norm_nonneg _) hG₀
  have hJT : Real.sqrt J * (ε*T) = S := by
    have hv := Real.sqrt_ne_zero'.mpr (hm.trans_le hmin)
    dsimp [T]
    field_simp [he.ne',hv] <;> ring
  have hpaid : r * (Real.sqrt J * ‖E‖) ≤ G*‖fineTestMap c₁‖*Γ*C₀*S := calc
    _ ≤ r * (Real.sqrt J * ((G*‖fineTestMap c₁‖)*‖f‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (Real.sqrt_nonneg _)) (Real.rpow_nonneg hm.le _)
    _ = (G*‖fineTestMap c₁‖*Real.sqrt J) * (r*‖f‖) := by ring
    _ ≤ (G*‖fineTestMap c₁‖*Real.sqrt J) * (Γ*C₀*(ε*T)) :=
      mul_le_mul_of_nonneg_left hraw' (by positivity)
    _ = (G*‖fineTestMap c₁‖*Γ*C₀)*(Real.sqrt J*(ε*T)) := by ring
    _ = _ := by rw [hJT]
  have hW := entrance_fine_test_norm q t d₀ g x α N m hm he heq hTest hnK hα hN ht hJ hv hi hs
  have hpair := weak_pair_shift hm hmin (norm_nonneg V) (norm_nonneg E) hU₀ hW hpaid
  have hpair' : m ^ (2*power α) * (‖V‖*‖E‖) ≤
    m ^ (-(2/5 : ℝ))*(U₀*(G*‖fineTestMap c₁‖*Γ*C₀*S)) := by
    simpa only [show (3/5 : ℝ)-1 = -(2/5 : ℝ) by norm_num] using hpair
  calc
    _ ≤ m ^ (2*power α) * (6*A₁*(‖V‖*‖E‖)) :=
      mul_le_mul_of_nonneg_left (fine_pair_abs_le (A q p) V E A₁ hA₁ hform) (Real.rpow_nonneg hm.le _)
    _ = 6*A₁ * (m ^ (2*power α) * (‖V‖*‖E‖)) := by ring
    _ ≤ 6*A₁ * (m ^ (-(2/5 : ℝ))*(U₀*(G*‖fineTestMap c₁‖*Γ*C₀*S))) :=
      mul_le_mul_of_nonneg_left hpair' (mul_nonneg (by norm_num) hA₁)
    _ = _ := by dsimp [U₀]; ring

end MHDFourCusp.MHD.PressureWord.Top

#print axioms MHDFourCusp.MHD.PressureWord.Top.entrance_interior_homogeneous_pair
