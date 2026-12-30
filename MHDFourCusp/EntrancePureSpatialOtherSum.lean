import MHDFourCusp.EntrancePureSpatialOtherTests

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2900000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Filter Topology
open PressureRows (Chart Eigen Axis D dy db clockChange)
open Divergence (dt)
open Recovery.Product
open scoped ContDiff

/-- Pure spatial singleton work in the two remaining currents,
summed over the actual word with its multiplicities. -/
theorem entrance_pure_spatial_rough_geometric_sum
    (e : Eigen) (N : ℕ) (U : ℝ) {K : Set Q}
    (hKC : IsCompact K) (hU : 1 ≤ U)
    (hrK : ∀ z ∈ K, (symbols e).RegularAt z) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
    ∀ (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
      (x : Point) (α : Word) (m ε M L G A₁ : ℝ),
    let F := affineClock t d₀ g
    let p := F x
    let z := state q ∘ F
    let zN := LowerMatrix.normalized ε ∘ z
    0 < m → m ≤ q.J p → q.J p ≤ 1 →
    0 < ε → ε ≤ 1 → q.e = e.scaled ε →
    StripNorm.UniformTest (symbols e) Top.form K M L → zN x ∈ K →
    0 < α.length → α.length = N → t dt = 1 →
    (∀ᶠ y in 𝓝 x, q.Valid (F y)) →
    (∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y) →
    ContDiffAt ℝ ∞ z x →
    (∀ᶠ y in 𝓝 x, (symbols e).RegularAt (zN y)) →
    (∀ β : Word, β.length ≤ N → 2*β.length ≤ N+1 →
      m ^ low β * ‖jet β zN x‖ ≤ U) →
    |g x| ≤ G → 0 ≤ A₁ →
    (∀ y z, |A q p y z| ≤ A₁ * (‖y‖*‖z‖)) →
    let H := entranceWordColumn q t d₀ g α p
    let V := ((c q p).Z H, Corrected.B (c q p) H)
    let O := operator q.e ∘ z
    let ξ := fun i : Index => spatialMask (jet (α.erase i) (gradient z) x)
    let I := Finset.univ.filter (fun i : Index => i ∈ α)
    let R := g x • (-(∑ i : Index, α.count i • step i O x (ξ i)))
    let cN := (symbols e).coeff (zN x)
    let S := pulledScaledSize q F ε N m x
    let U₀ := Real.sqrt (L*StripNorm.testedCost M L)*S
    (m ^ (2*power α) * |2*A q p V.1 (Coupling.roughZ (c q p) (extract R)) +
        ∑ j, 2*A q p (V.2 j) (Coupling.roughB (c q p) (extract R) j)| ≤
      ∑ i ∈ I, 6*A₁*(U₀*(‖frozenRoughCLM cN‖*(G*(α.count i : ℝ)*C₀*S)))) ∧
    (m ^ (2*power α) * |GeoFlux.source (c q p) (A q p) H (extract R)| ≤
      ∑ i ∈ I, m ^ (-(1/2 : ℝ))*(6*A₁*(U₀*(‖geoSourceMap cN‖*(G*(α.count i : ℝ)*C₀*S))))) := by
  obtain ⟨C₀,hC₀,hbound⟩ := entrance_pure_spatial_rough_geometric_pair e N U hKC hU hrK
  refine ⟨C₀,hC₀,?_⟩
  intro q t d₀ g x α m ε M L G A₁ F p z zN hm hmin hJ he he₁ heq hTest hK
    hα hN ht hv hInv hz hr hLow hG hA₁ hform H V O ξ I R cN S U₀
  let r := m ^ (2*power α)
  let ri := fun i : Index => g x • (-(α.count i : ℝ) • step i O x (ξ i))
  let A₀ := A q p
  let c₀ := c q p
  let Vg := (Geometric.Gₐ c₀ H,Geometric.Gᵢ c₀ H)
  let test := fun X Y : TestBlock => 2*A₀ X.1 Y.1 + ∑ j, 2*A₀ (X.2 j) (Y.2 j)
  let Wr := fun R : Rows => 2*A₀ V.1 (Coupling.roughZ c₀ (extract R)) +
        ∑ j, 2*A₀ (V.2 j) (Coupling.roughB c₀ (extract R) j)
  let Wg := fun R : Rows => GeoFlux.source c₀ A₀ H (extract R)
  have hR : R = ∑ i ∈ I, ri i := by
    unfold R
    rw [smul_neg,Finset.smul_sum,← Finset.sum_neg_distrib]
    have hfull : ∑ i : Index, -(g x • α.count i • step i O x (ξ i)) = ∑ i : Index, ri i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Nat.cast_smul_eq_nsmul ℝ]
      simp only [ri,neg_smul,smul_neg]
    rw [hfull]
    symm
    exact Finset.sum_filter_of_ne (fun i _ hne => by
      by_contra hn
      exact hne (by simp [ri,List.count_eq_zero_of_not_mem hn]))
  have hTestsum (X : TestBlock) (f : Index → TestBlock) (J : Finset Index) :
      test X (∑ i ∈ J, f i) = ∑ i ∈ J, test X (f i) := by
    induction J using Finset.induction_on with
    | empty => simp [test]
    | @insert i J hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi]
      have hadd (u v : TestBlock) : test X (u+v) = test X u+test X v := by
        simp only [test,Prod.fst_add,Prod.snd_add,Pi.add_apply,map_add,mul_add,Finset.sum_add_distrib]
        ring
      rw [hadd,ih]
  have hRtest (u : Rows) : Wr u = q.J p * test V (frozenRoughCLM c₀ u) := by
    simp only [Wr,test,frozenRoughCLM_apply,frozenRoughTest,Coupling.roughZ,Coupling.roughB,
      map_smul,Fin.sum_univ_two,smul_eq_mul]
    change _ = c₀.J * _
    ring
  have hGtest (u : Rows) : Wg u = test Vg (geoSourceMap c₀ u) := by
    simp only [Wg,test,geoSourceMap_apply,Vg,GeoFlux.source,StripNorm.geoSourceA,StripNorm.geoSourceI]
  have hRsum : Wr R = ∑ i ∈ I, Wr (ri i) := by
    rw [hR,hRtest,map_sum,hTestsum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (hRtest (ri i)).symm
  have hGsum : Wg R = ∑ i ∈ I, Wg (ri i) := by
    rw [hR,hGtest,map_sum,hTestsum]
    exact Finset.sum_congr rfl fun i _ => (hGtest (ri i)).symm
  have hr₀ : 0 ≤ r := Real.rpow_nonneg hm.le _
  constructor
  · change r * |Wr R| ≤ _
    rw [hRsum]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hr₀).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    exact (hbound q t d₀ g x α i m ε M L G A₁ hm hmin hJ he he₁ heq hTest hK
      (Finset.mem_filter.mp hi).2 hN ht hv hInv hz hr hLow hG hA₁ hform).1
  · change r * |Wg R| ≤ _
    rw [hGsum]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hr₀).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    exact (hbound q t d₀ g x α i m ε M L G A₁ hm hmin hJ he he₁ heq hTest hK
      (Finset.mem_filter.mp hi).2 hN ht hv hInv hz hr hLow hG hA₁ hform).2

end MHDFourCusp.MHD.PressureWord.Top

#print axioms MHDFourCusp.MHD.PressureWord.Top.entrance_pure_spatial_rough_geometric_sum
