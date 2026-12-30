import MHDFourCusp.EntranceEndpointClockSource
import MHDFourCusp.EntranceTimeInterceptActual

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2800000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Filter Topology
open PressureRows (Chart Eigen Axis D dy clockChange)
open Divergence (dt)
open Recovery.Product
open scoped ContDiff

/-- Clock hits in the actual endpoint cost only an integrable
spacing power, including the case in which all coefficients are
undifferentiated and every derivative falls on the clock. -/
theorem entrance_endpoint_clock_paid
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
    let O := operator q.e ∘ z
    let b := fun y => physicalTiltedArrayCLM (g y) (a y) (gradient z x)
    let E := g x • frozenFineTest (c q p) (interior 0 α O b x)
    let cN := (symbols e).coeff (zN x)
    let S := pulledScaledSize q F ε N m x
    m ^ (2*power α) * |2*A q p V.1 E.1 + ∑ i, 2*A q p (V.2 i) (E.2 i)| ≤
      m ^ (-(2/5 : ℝ)) *
        (6*A₁ * (Real.sqrt (L * StripNorm.testedCost M L) * S *
          (G * ‖fineTestMap cN‖ * Γ * C₀ * S))) := by
  obtain ⟨C₀,hC₀,hbound⟩ := entrance_endpoint_clock_homogeneous_source e N U hKC hU hrK
  refine ⟨C₀,hC₀,?_⟩
  intro q t d₀ g x α m ε M L G A₁ Γ F p z zN a hm hmin hJ he he₁ heq hTest hK
    hα hN hp ht hv hi hz hg ha hr hLow hΓ hClock hG hA₁ hform H V O b E cN S
  let Z := Real.sqrt (L*StripNorm.testedCost M L)*S
  have hZ : 0 ≤ Z := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hh : SmallFrozen.scaleQ ε (zN x) = z x := by
    change SmallFrozen.scaleQ ε (LowerMatrix.normalized ε (z x)) = z x
    rcases z x with ⟨u,v,w⟩
    simp [SmallFrozen.scaleQ,LowerMatrix.normalized,smul_smul,he.ne']
  have hc : c q p = SmallFrozen.scaleCoeff ε cN := by
    have h := SmallFrozen.coeff_scale he.ne' hr.self_of_nhds
    change (symbols (e.scaled ε)).coeff (SmallFrozen.scaleQ ε (zN x)) = _ at h
    rw [hh,← heq] at h
    exact h
  have hGeom (v : Rows) : fineTestMap (c q p) (scaleRows ε 1 v) = ε • fineTestMap cN v := by
    rw [hc,fineTestMap_apply,fineTestMap_apply]
    exact row_frozen_fine_scale ε ε 1 (one_mul ε) cN v
  have hState (v : Rows) : fineTestMap (c q p) (scaleRows 1 ε⁻¹ v) = fineTestMap cN v := by
    rw [hc,fineTestMap_apply,fineTestMap_apply,row_frozen_fine_scale ε 1 ε⁻¹
      (inv_mul_cancel₀ he.ne'),one_smul]
  have hEp := hbound q t d₀ g x α m ε G Γ (fineTestMap (c q p)) (fineTestMap cN)
    hm hmin hJ he he₁ heq hK (by omega) hN.le hp hi hz hg ha hr hLow hΓ hClock hG hGeom hState
  change m ^ (power α-3/5) * (Real.sqrt (q.J p) * ‖E‖) ≤ _ at hEp
  have hvp := entrance_fine_test_norm q t d₀ g x α N m hm he heq hTest hK hα hN ht hJ hv hi hz
  have pp := weak_pair_shift (t := (3/5 : ℝ)) hm hmin (norm_nonneg V) (norm_nonneg E) hZ hvp hEp
  calc
    _ ≤ m ^ (2*power α) * ((6*A₁)*(‖V‖*‖E‖)) :=
      mul_le_mul_of_nonneg_left (fine_pair_abs_le (A q p) V E A₁ hA₁ hform) (Real.rpow_nonneg hm.le _)
    _ = 6*A₁ * (m ^ (2*power α) * (‖V‖*‖E‖)) := by ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left pp (show 0 ≤ 6*A₁ by positivity)
      norm_num at h
      exact h.trans_eq (by dsimp only [Z]; ring)

end MHDFourCusp.MHD.PressureWord.Top

#print axioms MHDFourCusp.MHD.PressureWord.Top.entrance_endpoint_clock_paid
