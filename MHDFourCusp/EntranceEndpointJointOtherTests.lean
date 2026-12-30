import MHDFourCusp.EntranceEndpointNativeOtherTests
import MHDFourCusp.EntranceEndpointClockOtherTests

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 3800000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Filter Topology
open PressureRows (Chart Eigen Axis D dy db clockChange)
open Divergence (dt)
open Recovery.Product
open scoped ContDiff

/-- The full endpoint in the rough state and geometric currents.
The frozen source maps act on the same physical row as the fine
estimate, including the scalar label row. -/
theorem entrance_endpoint_joint_other_tests
    (e : Eigen) (N : ℕ) (U : ℝ) {K : Set Q}
    (hKC : IsCompact K) (hU : 1 ≤ U)
    (hrK : ∀ z ∈ K, (symbols e).RegularAt z) :
    ∃ C₀ C₁ Cc : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 ≤ Cc ∧
    ∀ (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
      (x : Point) (α : Word) (m ε M L G A₁ B Γ : ℝ),
    let F := affineClock t d₀ g
    let p := F x
    let z := state q ∘ F
    let zN := LowerMatrix.normalized ε ∘ z
    let a := fun y (i : Axis) => t y * D (dy i) g y
    0 < m → m ≤ q.J p → q.J p ≤ 1 →
    0 < ε → ε ≤ 1 → q.e = e.scaled ε →
    StripNorm.UniformTest (symbols e) Top.form K M L → zN x ∈ K →
    0 < α.length → α.length = N → 1 ≤ power α → t dt = 1 →
    t db = 0 → (∀ i : Axis, t (dy i) = 0) →
    D dt g x = 0 → D db g x = 0 →
    (∀ᶠ y in 𝓝 x, q.Valid (F y)) →
    (∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y) →
    PressureWord.Smooth q p →
    ContDiffAt ℝ ∞ z x → ContDiffAt ℝ ∞ g x →
    (∀ i, ContDiffAt ℝ ∞ (fun y => a y i) x) →
    (∀ᶠ y in 𝓝 x, (symbols e).RegularAt (zN y)) →
    (∀ β : Word, β.length ≤ N → 2*β.length ≤ N+1 →
      m ^ low β * ‖jet β zN x‖ ≤ U) →
    ‖physicalTiltedArrayCLM (g x) (a x)‖ ≤ B →
    0 ≤ Γ →
    (∀ (ν : ClockBranch) (β : Word), β.length ≤ N →
      ‖jet β (clockScalar (F := Grad Q →L[ℝ] Rows)
        (fun y => clockWeight (g y) (a y) ν)) x‖ ≤ Γ) →
    |g x| ≤ G → 0 ≤ A₁ →
    (∀ y z, |A q p y z| ≤ A₁ * (‖y‖*‖z‖)) →
    let H := entranceWordColumn q t d₀ g α p
    let V := ((c q p).Z H, Corrected.B (c q p) H)
    let P := entrancePressureOperator q t d₀ g
    let R := g x • (jet α (forcing q.e ∘ z) x - jet α P x (gradient z x))
    let cN := (symbols e).coeff (zN x)
    let S := pulledScaledSize q F ε N m x
    let W := 6*A₁ * (Real.sqrt (L*StripNorm.testedCost M L)*S*(G*S))
    (m ^ (2*power α) * |2*A q p V.1 (Coupling.roughZ (c q p) (extract R)) +
        ∑ i, 2*A q p (V.2 i) (Coupling.roughB (c q p) (extract R) i)| ≤
      W * ‖frozenRoughCLM cN‖ * (C₀+B*C₁+m^(3/5 : ℝ)*Γ*Cc)) ∧
    (m ^ (2*power α) * |GeoFlux.source (c q p) (A q p) H (extract R)| ≤
      W * ‖geoSourceMap cN‖ * (m^(-(1/2 : ℝ))*(C₀+B*C₁)+m^(1/10 : ℝ)*Γ*Cc)) := by
  obtain ⟨C₀,C₁,hC₀,hC₁,hnative⟩ := entrance_endpoint_native_rough_geometric_pairs e N U hKC hU hrK
  obtain ⟨Cc,hCc,hclock⟩ := entrance_endpoint_clock_rough_geometric_pairs e N U hKC hU hrK
  refine ⟨C₀,C₁,Cc,hC₀,hC₁,hCc,?_⟩
  intro q t d₀ g x α m ε M L G A₁ B Γ F p z zN a hm hmin hJ he he₁ heq hTest hK
    hα hN hp ht hb hy h0 hdb hv hi hs hz hg ha hr hLow hB hΓ hClock hG hA₁ hform H V P R cN S W
  let ξ := gradient (state q) p
  let D := fun y => forcing q.e y - operator q.e y ξ
  let O := operator q.e ∘ z
  let b := fun y => physicalTiltedArrayCLM (g y) (a y) (gradient z x)
  let Rn := g x • jet α (D ∘ z) x
  let Rc := g x • interior 0 α O b x
  let J := q.J p
  let c₀ := c q p
  let A₀ := A q p
  let Vg := (Geometric.Gₐ c₀ H, Geometric.Gᵢ c₀ H)
  let r := m ^ (2*power α)
  let Wr := fun u : Rows => 2*A₀ V.1 (Coupling.roughZ c₀ (extract u)) +
        ∑ i, 2*A₀ (V.2 i) (Coupling.roughB c₀ (extract u) i)
  let Wg := fun u : Rows => GeoFlux.source c₀ A₀ H (extract u)
  let test := fun X Y : TestBlock => 2*A₀ X.1 Y.1 + ∑ i, 2*A₀ (X.2 i) (Y.2 i)
  have hr₀ : 0 ≤ r := Real.rpow_nonneg hm.le _
  have hEq : R = Rn-Rc := by
    unfold R
    rw [entrance_endpoint_native q t d₀ g x α ht hb hy hg h0 hdb hi.self_of_nhds.1 hs hz ha]
    change g x • (jet α (D ∘ z) x - interior 0 α O b x) = _
    rw [smul_sub]
  have hTestSub (X Y Z : TestBlock) : test X (Y-Z) = test X Y-test X Z := by
    simp only [test,Prod.fst_sub,Prod.snd_sub,Pi.sub_apply,map_sub,mul_sub,Finset.sum_sub_distrib]
    ring
  have hR (u : Rows) : Wr u = J * test V (frozenRoughCLM c₀ u) := by
    simp only [Wr,test,frozenRoughCLM_apply,frozenRoughTest,Coupling.roughZ,Coupling.roughB,
      map_smul,Fin.sum_univ_two,smul_eq_mul]
    change _ = c₀.J * _
    ring
  have hGmap (u : Rows) : Wg u = test Vg (geoSourceMap c₀ u) := by
    simp only [Wg,test,geoSourceMap_apply,Vg,GeoFlux.source,StripNorm.geoSourceA,StripNorm.geoSourceI]
  have hRsub : Wr R = Wr Rn-Wr Rc := by rw [hEq,hR,hR,hR,map_sub,hTestSub,mul_sub]
  have hGsub : Wg R = Wg Rn-Wg Rc := by rw [hEq,hGmap,hGmap,hGmap,map_sub,hTestSub]
  have pn := hnative q t d₀ g x α m ε M L G A₁ B hm hmin hJ he he₁ heq hTest hK
    hα hN ht hb hy h0 hdb hv hi hz hg ha hr hLow hB hG hA₁ hform
  have pc := hclock q t d₀ g x α m ε M L G A₁ Γ hm hmin hJ he he₁ heq hTest hK
    hα hN hp ht hv hi hs hz hg ha hr hLow hΓ hClock hG hA₁ hform
  have hn₁ : r * |Wr Rn| ≤ W * ‖frozenRoughCLM cN‖*(C₀+B*C₁) := by
    have h := pn.1
    change r * |Wr Rn| ≤ _ at h
    exact h.trans_eq (by dsimp only [W]; ring)
  have hn₂ : r * |Wg Rn| ≤ W * ‖geoSourceMap cN‖*(m^(-(1/2 : ℝ))*(C₀+B*C₁)) := by
    have h := pn.2
    change r * |Wg Rn| ≤ _ at h
    exact h.trans_eq (by dsimp only [W]; ring)
  have hc₁ : r * |Wr Rc| ≤ W * ‖frozenRoughCLM cN‖*(m^(3/5 : ℝ)*Γ*Cc) := by
    have h := pc.1
    change r * |Wr Rc| ≤ _ at h
    exact h.trans_eq (by dsimp only [W]; ring)
  have hc₂ : r * |Wg Rc| ≤ W * ‖geoSourceMap cN‖*(m^(1/10 : ℝ)*Γ*Cc) := by
    have h := pc.2
    change r * |Wg Rc| ≤ _ at h
    exact h.trans_eq (by dsimp only [W]; ring)
  have habs (u v : ℝ) : |u-v| ≤ |u|+|v| := by
    simpa only [sub_eq_add_neg,abs_neg] using abs_add_le u (-v)
  constructor
  · change r * |Wr R| ≤ _
    rw [hRsub]
    exact ((mul_le_mul_of_nonneg_left (habs _ _) hr₀).trans_eq (mul_add _ _ _)).trans
      ((add_le_add hn₁ hc₁).trans_eq (by ring))
  · change r * |Wg R| ≤ _
    rw [hGsub]
    exact ((mul_le_mul_of_nonneg_left (habs _ _) hr₀).trans_eq (mul_add _ _ _)).trans
      ((add_le_add hn₂ hc₂).trans_eq (by ring))

end MHDFourCusp.MHD.PressureWord.Top

#print axioms MHDFourCusp.MHD.PressureWord.Top.entrance_endpoint_joint_other_tests
