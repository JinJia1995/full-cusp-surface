import MHDFourCusp.TiltedMovingSoftGeom
import MHDFourCusp.TiltedMovingSoftGeomRows
import MHDFourCusp.TiltedGeometryPaidSource

/-!
# Geometric source with derivative base above the minimum
-/
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Set Filter Topology
open PressureRows (Chart Axis Eigen D dy db clockChange)
open Divergence (dt)
open Top (ClockProfiles lowerLapse lowerLapse_derivative)
open Top.LowerMaterial
open Top.Joint.Higher (plainRaw plainSize plainDensity plain_geometry_and_state)
open scoped ContDiff
open Top (lowerClockSlope entranceWordColumn geometricCurlWork)
open PressureEnergy (Graph Col)
private theorem geo_source_block_at (c : SmallFrozen.Coeff) (a : LocalEnergy.Form State)
    (u : Col) (R : PressureEnergy.Errors) :
    let V : TestBlock := (Geometric.Gₐ c u, Geometric.Gᵢ c u)
    let E := geoSourceMap c (assemble R)
    GeoFlux.source c a u R = 2*a V.1 E.1 + ∑ i, 2*a (V.2 i) (E.2 i) := by
  intro V E
  simp only [E,geoSourceMap_apply,V,GeoFlux.source,StripNorm.geoSourceA,
    StripNorm.geoSourceI,extract_assemble]

private theorem geo_source_restore_at (c : SmallFrozen.Coeff) (r : Rows)
    {m ε J n D C S : ℝ} (hm : 0 < m) (he : 0 < ε) (hd : ‖geoSourceMap c‖ ≤ D)
    (hrow : m^(n+3/10) * (Real.sqrt J * ‖scaleRows 1 ε r‖) ≤ C*S) :
    m^(n+3/10) * (Real.sqrt J * ‖geoSourceMap (SmallFrozen.scaleCoeff ε c) r‖) ≤ D*C*S := by
  rw [geometry_map_restore c ε he.ne' r]
  have he' := ((geoSourceMap c).le_opNorm (scaleRows 1 ε r)).trans
    (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  have hD := (norm_nonneg _).trans hd
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he' (Real.sqrt_nonneg J))
    (Real.rpow_nonneg hm.le (n+3/10))).trans ?_
  rw [mul_left_comm (Real.sqrt J),mul_left_comm (m ^ (n+3/10)),mul_assoc D]
  exact mul_le_mul_of_nonneg_left hrow hD

private theorem geo_source_pair_price_at (a : LocalEnergy.Form State) (V E : TestBlock)
    {w m J n D C A M L S : ℝ} (hm : 0 < m) (hmw : m ≤ w) (hmin : m ≤ J) (hA : ‖a‖ ≤ A)
    (hS : 0 ≤ S)
    (hV : w^n * ‖V‖ ≤ Real.sqrt (L * StripNorm.testedCost M L) * S)
    (hE : w^(n+3/10) * (Real.sqrt J * ‖E‖) ≤ D*C*S) :
    w^(2*n) * |2*a V.1 E.1 + ∑ i, 2*a (V.2 i) (E.2 i)| ≤
      geometrySourceCost C D A M L * m ^ (-(4:ℝ)/5) * S^2 := by
  have hA₀ := (norm_nonneg a).trans hA
  have hform (v u : State) : |a v u| ≤ A * (‖v‖*‖u‖) := by
    rw [← Real.norm_eq_abs,← mul_assoc]
    exact ((a v).le_opNorm u).trans (mul_le_mul_of_nonneg_right
      ((a.le_opNorm v).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg v)))
      (norm_nonneg u))
  have hpair := Top.fine_pair_abs_le a V E A hA₀ hform
  have hw := hm.trans_le hmw
  let B := Real.sqrt (L * StripNorm.testedCost M L)
  have hx : m ^ (0 : ℝ) * (w^n * ‖V‖) ≤ B*S := by simpa using hV
  have hy : m ^ ((0 : ℝ) + 3/10) * (Real.sqrt J * (w^n * ‖E‖)) ≤ D*C*S := by
    rw [zero_add]
    refine (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hm.le hmw (show (0:ℝ) ≤ 3/10 by norm_num)) (by positivity)).trans ?_
    rw [Real.rpow_add hw] at hE
    exact le_trans (le_of_eq (by ring)) hE
  have hcost : w^(2*n) * (‖V‖ * ‖E‖) ≤ m ^ (-(4:ℝ)/5) * (B*(D*C)) * S^2 := by
    have hh := geometry_pair_price hm hmin (by positivity) (Real.sqrt_nonneg _) hS hx hy
    rw [mul_zero,Real.rpow_zero,one_mul] at hh
    rw [← sq_weight hw.le]
    exact le_trans (le_of_eq (by ring)) hh
  refine (mul_le_mul_of_nonneg_left hpair (Real.rpow_nonneg (hm.le.trans hmw) (2*n))).trans ?_
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hcost (mul_nonneg (show (0:ℝ) ≤ 6 by norm_num) hA₀)).trans_eq
    (by unfold geometrySourceCost B; ring)

theorem geometry_source_word_at
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point)
    (α : Word) (N : ℕ) (m w ε : ℝ) {e : Eigen} {C D A M L : ℝ} {K : Set Q}
    (hm : 0 < m) (hmw : m ≤ w) (he : 0 < ε) (heq : q.e = e.scaled ε)
    (hTest : StripNorm.UniformTest (symbols e) Top.form K M L)
    (hk : LowerMatrix.normalized ε (state q (affineClock t d₀ g x)) ∈ K)
    (ha : 0 < α.length) (hN : α.length ≤ N) (ht : t dt = 1)
    (hmin : m ≤ q.J (affineClock t d₀ g x)) (hJ : q.J (affineClock t d₀ g x) ≤ 1)
    (hv : ∀ᶠ y in 𝓝 x, q.Valid (affineClock t d₀ g y))
    (hi : ∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y)
    (hf : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hmap : ∀ z ∈ K, ‖geoSourceMap ((symbols e).coeff z)‖ ≤ D)
    (hmetric : ∀ z ∈ K, ‖Top.form z‖ ≤ A) :
    let F := affineClock t d₀ g
    let p := F x
    let H := entranceWordColumn q t d₀ g α
    let S := plainSize q F ε N w x
    let r := assemble (StripNorm.rowError (Top.c q p) (Graph.diff H p))
    w^(power α+3/10) * (Real.sqrt (q.J p) * ‖scaleRows 1 ε r‖) ≤ C*S →
    w^(2*power α) * |geometrySource q H p| ≤
      geometrySourceCost C D A M L * m ^ (-(4:ℝ)/5) * S^2 := by
  intro F p H S r hrow
  let z := LowerMatrix.normalized ε (state q p)
  let c₀ := Top.c q p
  let cN := (symbols e).coeff z
  let V : TestBlock := (Geometric.Gₐ c₀ (H p), Geometric.Gᵢ c₀ (H p))
  let E := geoSourceMap c₀ r
  have hc : c₀ = SmallFrozen.scaleCoeff ε cN :=
    SmallDensity.chart_coeff (x := p) he.ne' heq (hTest.regular z hk)
  have hE : w^(power α+3/10) * (Real.sqrt (q.J p) * ‖E‖) ≤ D*C*S := by
    unfold E
    rw [hc]
    exact geo_source_restore_at cN r (hm.trans_le hmw) he (hmap z hk) hrow
  have hV := Top.plain_geom_test_block_norm q t d₀ g x α N w (hm.trans_le hmw) he heq hTest hk
    ha hN ht hJ hv hi hf
  have hs : geometrySource q H p =
      2*Top.A q p V.1 E.1 + ∑ i, 2*Top.A q p (V.2 i) (E.2 i) :=
    geo_source_block_at c₀ (Top.A q p) (H p) (StripNorm.rowError c₀ (Graph.diff H p))
  rw [hs]
  exact geo_source_pair_price_at (Top.A q p) V E (n := power α) (M := M) (L := L)
    (D := D) (C := C) hm hmw hmin (hmetric z hk) (Real.sqrt_nonneg _) hV hE

theorem geometry_source_family_at (e : Eigen) (K : Set Q) (M L U : ℝ) (N : ℕ)
    (t : Point →L[ℝ] ℝ) (Ξ : ClockProfiles) (A : Set Point)
    (hN : 0 < N) (hU : 1 ≤ U) (hK : IsCompact K) (hΩ : ∀ z ∈ K, z.1 ∈ Ω)
    (hTest : StripNorm.UniformTest (symbols e) Top.form K M L)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hA : IsCompact A) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ ψ, Ξ.Mem ψ → (∀ z, D dt ψ z = 0) → (∀ z, D db ψ z = 0) →
    ∀ (q : Chart) (d₀ x : Point) (m w ε : ℝ),
      let g := lowerLapse ψ ε
      let F := affineClock t d₀ g
      let p := F x
      let z := LowerMatrix.normalized ε ∘ state q ∘ F
      x ∈ A → -(1/2:ℝ) ≤ ε * ψ x → (∑ i, |lowerClockSlope t g x i|) ≤ 1/4 →
      0 < m → m ≤ w → w ≤ 1 → m ≤ q.J p → q.J p ≤ 1 → 0 < ε → ε ≤ 1 → q.e = e.scaled ε →
      Smooth q p → z x ∈ K → (∀ᶠ y in 𝓝 x, (symbols e).RegularAt (z y)) →
      (∀ β : Word, β.length ≤ N → 2*β.length ≤ N+1 → w ^ low β * ‖jet β z x‖ ≤ U) →
      let S := plainSize q F ε N w x
      let W := entranceWordColumn q t d₀ g
      (∑ α ∈ Hierarchy.positive N, w^(2*power α) * |g x * geometrySource q (W α) p|) ≤
        C * m ^ (-(4:ℝ)/5) * S^2 := by
  obtain ⟨C,hC,hr⟩ := geometry_rows_family_at e K U N t Ξ A hN hU hK hTest.regular
    ht hb hy hA
  obtain ⟨D,hD,hmap⟩ := geometry_map_compact e K hK hTest.regular
  obtain ⟨a,ha,hmetric⟩ := geometry_metric_compact K hK hΩ
  obtain ⟨R,hR,hG⟩ := primal_profile_family Ξ N hA
  let P := geometrySourceCost C D a M L
  have hP : 0 ≤ P := by unfold P geometrySourceCost; positivity
  refine ⟨((Hierarchy.positive N).card : ℝ) * ((1+R)*P),by positivity,?_⟩
  intro ψ hmem h₀ hb₀
  have hψ := hmem.smooth
  intro q d₀ x m w ε g F p z hx hx₀ htilt hm hmw hw hmin hJ he he₁ heq hq hk hreg hLow S W
  obtain ⟨hg,hgi,hi,_⟩ := normal_curl_lapse_germs t ψ ε x hψ h₀ hb₀ hx₀
  obtain ⟨hv,hz,_⟩ := normal_curl_regular q t d₀ g x ht hg hgi hi hq
  have hpos := hm.trans_le hmw
  have hrow := hr ψ hmem h₀ hb₀ q d₀ x w ε hx hx₀ htilt (hm.trans_le hmw) hw (hm.trans_le hmin) hJ he he₁ heq hq hk hreg hLow
  calc
    _ ≤ ∑ _α ∈ Hierarchy.positive N, (1+R)*(P * m ^ (-(4:ℝ)/5) * S^2) := by
      refine Finset.sum_le_sum fun α hα => ?_
      obtain ⟨hα₀,hα₁⟩ := primal_positive_lengths hN α hα
      have h := geometry_source_word_at q t d₀ g x α N m w ε hm hmw he heq hTest hk hα₀ hα₁ ht
        hmin hJ hv hi hz hmap hmetric (hrow α hα₀ hα₁)
      rw [abs_mul,mul_left_comm]
      exact mul_le_mul (hG ψ hmem ε he.le he₁ x hx).1 h (by positivity) (by positivity)
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]; ring

end MHDFourCusp.MHD.PressureWord.Recovery.Product
end
#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.geometry_source_word_at
#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.geometry_source_family_at
