import MHDFourCusp.EntranceInteriorRoughGeometry
import MHDFourCusp.EntranceEndpointNativeOtherSource

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Filter Topology
open PressureRows (Chart Eigen Axis D dy db clockChange)
open Divergence (dt)
open Recovery.Product
open scoped ContDiff

/-- The native endpoint contribution to the actual rough and geometric currents. -/
theorem entrance_endpoint_native_rough_geometric_pairs
    (e : Eigen) (N : ℕ) (U : ℝ) {K : Set Q}
    (hKC : IsCompact K) (hU : 1 ≤ U)
    (hrK : ∀ z ∈ K, (symbols e).RegularAt z) :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
    ∀ (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
      (x : Point) (α : Word) (m ε M L G A₁ B : ℝ),
    let F := affineClock t d₀ g
    let p := F x
    let z := state q ∘ F
    let zN := LowerMatrix.normalized ε ∘ z
    let a := fun y (i : Axis) => t y * D (dy i) g y
    0 < m → m ≤ q.J p → q.J p ≤ 1 →
    0 < ε → ε ≤ 1 → q.e = e.scaled ε →
    StripNorm.UniformTest (symbols e) Top.form K M L → zN x ∈ K →
    0 < α.length → α.length = N → t dt = 1 →
    t db = 0 → (∀ i : Axis, t (dy i) = 0) →
    D dt g x = 0 → D db g x = 0 →
    (∀ᶠ y in 𝓝 x, q.Valid (F y)) →
    (∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y) →
    ContDiffAt ℝ ∞ z x → ContDiffAt ℝ ∞ g x →
    (∀ i, ContDiffAt ℝ ∞ (fun y => a y i) x) →
    (∀ᶠ y in 𝓝 x, (symbols e).RegularAt (zN y)) →
    (∀ β : Word, β.length ≤ N → 2*β.length ≤ N+1 →
      m ^ low β * ‖jet β zN x‖ ≤ U) →
    ‖physicalTiltedArrayCLM (g x) (a x)‖ ≤ B →
    |g x| ≤ G → 0 ≤ A₁ →
    (∀ y z, |A q p y z| ≤ A₁ * (‖y‖*‖z‖)) →
    let H := entranceWordColumn q t d₀ g α p
    let V := ((c q p).Z H, Corrected.B (c q p) H)
    let ξ := gradient (state q) p
    let D := fun y => forcing q.e y - operator q.e y ξ
    let R := g x • jet α (D ∘ z) x
    let c₁ := (symbols e).coeff (zN x)
    let S := pulledScaledSize q F ε N m x
    let U₀ := Real.sqrt (L * StripNorm.testedCost M L) * S
    let S₀ := G*(C₀+B*C₁)*S
    (m ^ (2*power α) * |2*A q p V.1 (Coupling.roughZ (c q p) (extract R)) +
        ∑ i, 2*A q p (V.2 i) (Coupling.roughB (c q p) (extract R) i)| ≤
      6*A₁ * (U₀*(‖frozenRoughCLM c₁‖*S₀))) ∧
    (m ^ (2*power α) * |GeoFlux.source (c q p) (A q p) H (extract R)| ≤
      m ^ (-(1/2 : ℝ)) * (6*A₁ * (U₀*(‖geoSourceMap c₁‖*S₀)))) := by
  obtain ⟨C₀,C₁,hC₀,hC₁,hbound⟩ := entrance_endpoint_native_other_source e N U hKC hU hrK
  refine ⟨C₀,C₁,hC₀,hC₁,?_⟩
  intro q t d₀ g x α m ε M L G A₁ B F p z zN a hm hmin hJ he he₁ heq hTest hnK
    hα hN ht hb hy h0 hdb hv hi hs hg ha hr hLow hB hG hA₁ hform H V ξ D R c₁ S U₀ S₀
  let c₀ := c q p
  let J := q.J p
  let A₀ := A q p
  let Er := frozenRoughCLM c₀ R
  let Eg := geoSourceMap c₀ R
  let Vg := (Geometric.Gₐ c₀ H, Geometric.Gᵢ c₀ H)
  have hU₀ : 0 ≤ U₀ := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hεz : SmallFrozen.scaleQ ε (zN x) = z x := by
    change SmallFrozen.scaleQ ε (LowerMatrix.normalized ε (z x)) = z x
    rcases z x with ⟨w,k,v⟩
    simp [SmallFrozen.scaleQ,LowerMatrix.normalized,smul_smul,he.ne']
  have hc : c₀ = SmallFrozen.scaleCoeff ε c₁ := by
    have ha := SmallFrozen.coeff_scale he.ne' hr.self_of_nhds
    change (symbols (e.scaled ε)).coeff (SmallFrozen.scaleQ ε (zN x)) = SmallFrozen.scaleCoeff ε c₁ at ha
    rw [hεz,← heq] at ha
    exact ha
  have hR₁ (v : Rows) : frozenRoughCLM c₀ (scaleRows ε 1 v) = ε • frozenRoughCLM c₁ v := by
    rw [hc,roughScale_geometry]
  have hR₂ (v : Rows) : frozenRoughCLM c₀ (scaleRows 1 ε⁻¹ v) = frozenRoughCLM c₁ v := by
    rw [hc,roughScale_state c₁ ε he.ne']
  have hG₁ (v : Rows) : geoSourceMap c₀ (scaleRows ε 1 v) = ε • geoSourceMap c₁ v := by
    rw [hc,geoSourceMap_scale c₁ ε ε 1 (one_mul ε)]
  have hG₂ (v : Rows) : geoSourceMap c₀ (scaleRows 1 ε⁻¹ v) = geoSourceMap c₁ v := by
    rw [hc,geoSourceMap_scale c₁ ε 1 ε⁻¹ (inv_mul_cancel₀ he.ne'),one_smul]
  have hR₃ (v : Rows) : frozenRoughCLM c₀ (scaleRows (ε*ε) ε v) =
      (ε*ε) • frozenRoughCLM c₁ v := by
    rw [hc]
    simpa only [frozenRoughCLM_apply] using row_frozen_rough_scale ε (ε*ε) ε rfl c₁ v
  have hG₃ (v : Rows) : geoSourceMap c₀ (scaleRows (ε*ε) ε v) =
      (ε*ε) • geoSourceMap c₁ v := by
    rw [hc,geoSourceMap_scale c₁ ε (ε*ε) ε rfl]
  have hzR := hbound q t d₀ g x α m ε G B (frozenRoughCLM c₀) (frozenRoughCLM c₁)
    hm hmin hJ he he₁ heq hnK hα hN.le ht hb hy (hg.differentiableAt (by simp)) h0 hdb
    hi.self_of_nhds.1 hv.self_of_nhds hs hr hLow hG hB hR₁ hR₂ hR₃
  have hzG := hbound q t d₀ g x α m ε G B (geoSourceMap c₀) (geoSourceMap c₁)
    hm hmin hJ he he₁ heq hnK hα hN.le ht hb hy (hg.differentiableAt (by simp)) h0 hdb
    hi.self_of_nhds.1 hv.self_of_nhds hs hr hLow hG hB hG₁ hG₂ hG₃
  have hRN : m ^ power α * (Real.sqrt J * ‖Er‖) ≤ ‖frozenRoughCLM c₁‖*S₀ := by
    have he : Er = g x • frozenRoughCLM c₀ (jet α (D ∘ z) x) := map_smul _ _ _
    rw [he]
    exact hzR.trans_eq (by dsimp only [S₀]; ring)
  have hGN : m ^ power α * (Real.sqrt J * ‖Eg‖) ≤ ‖geoSourceMap c₁‖*S₀ := by
    have he : Eg = g x • geoSourceMap c₀ (jet α (D ∘ z) x) := map_smul _ _ _
    rw [he]
    exact hzG.trans_eq (by dsimp only [S₀]; ring)
  have hV := entrance_fine_test_norm q t d₀ g x α N m hm he heq hTest hnK hα hN ht hJ hv hi hs
  have hVg := entrance_geom_test_block_norm q t d₀ g x α N m hm he heq hTest hnK
    hα hN.le ht hJ hv hi hs
  have hweak := spacing_two_weak_shift (s := 0) hm (hm.le.trans hmin) (norm_nonneg Er) hU₀ hV
    (by simpa using hRN)
  have hC : 0 ≤ S₀ := by
    dsimp only [S₀]
    have hG₀ := (abs_nonneg _).trans hG
    have hB₀ := (norm_nonneg _).trans hB
    have hS : 0 ≤ S := Real.sqrt_nonneg _
    positivity
  have hstrong := spacing_strong_weak_shift (s := 0) hm hmin (norm_nonneg Vg) (norm_nonneg Eg)
    (mul_nonneg (norm_nonneg _) hC) hVg (by simpa using hGN)
  have hEqR : 2*A₀ V.1 (Coupling.roughZ c₀ (extract R)) +
        ∑ i, 2*A₀ (V.2 i) (Coupling.roughB c₀ (extract R) i) =
      J*(2*A₀ V.1 Er.1 + ∑ i, 2*A₀ (V.2 i) (Er.2 i)) := by
    simp only [Er,frozenRoughCLM_apply,frozenRoughTest,Coupling.roughZ,Coupling.roughB,map_smul,
      Fin.sum_univ_two,smul_eq_mul]
    change _ = c₀.J * _
    ring
  constructor
  · change m ^ (2*power α) * |2*A₀ V.1 (Coupling.roughZ c₀ (extract R)) +
        ∑ i, 2*A₀ (V.2 i) (Coupling.roughB c₀ (extract R) i)| ≤ _
    rw [hEqR,abs_mul,abs_of_nonneg (show 0 ≤ J from hm.le.trans hmin)]
    have hpair := fine_pair_abs_le A₀ V Er A₁ hA₁ hform
    calc
      _ ≤ m^(2*power α)*(J*(6*A₁*(‖V‖*‖Er‖))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpair (hm.le.trans hmin))
          (Real.rpow_nonneg hm.le _)
      _ = 6*A₁*(m^(2*power α)*(J*(‖V‖*‖Er‖))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by simpa using hweak) (mul_nonneg (by norm_num) hA₁)
  · have hEqG : GeoFlux.source c₀ A₀ H (extract R) =
        2*A₀ Vg.1 Eg.1 + ∑ i, 2*A₀ (Vg.2 i) (Eg.2 i) := by
      simp only [Eg,geoSourceMap_apply,Vg,GeoFlux.source,StripNorm.geoSourceA,StripNorm.geoSourceI]
    change m^(2*power α)*|GeoFlux.source c₀ A₀ H (extract R)| ≤ _
    rw [hEqG]
    have hpair := fine_pair_abs_le A₀ Vg Eg A₁ hA₁ hform
    have hh : m^(2*power α) * (‖Vg‖*‖Eg‖) ≤
        m^(-(1/2 : ℝ)) * (U₀*(‖geoSourceMap c₁‖*S₀)) := by
      simpa only [zero_sub] using hstrong
    calc
      _ ≤ m^(2*power α)*(6*A₁*(‖Vg‖*‖Eg‖)) :=
        mul_le_mul_of_nonneg_left hpair (Real.rpow_nonneg hm.le _)
      _ = 6*A₁*(m^(2*power α)*(‖Vg‖*‖Eg‖)) := by ring
      _ ≤ 6*A₁*(m^(-(1/2 : ℝ))*(U₀*(‖geoSourceMap c₁‖*S₀))) :=
        mul_le_mul_of_nonneg_left hh (mul_nonneg (by norm_num) hA₁)
      _ = _ := by ring

end MHDFourCusp.MHD.PressureWord.Top

#print axioms MHDFourCusp.MHD.PressureWord.Top.entrance_endpoint_native_rough_geometric_pairs
