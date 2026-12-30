import MHDFourCusp.TiltedMovingSoftTame
import MHDFourCusp.EntranceInteriorRoughGeometry

/-!
# Geometric tests at an uncorrected level
-/
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 5500
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Filter Topology
open PressureRows (Chart Eigen Axis D dy clockChange)
open Divergence (dt)
open Recovery.Product
open Geometric (Gₐ Gᵢ)
open Joint.Higher (plainRaw plainDensity plainSize)
open scoped ContDiff

theorem plain_geometry_test_norm
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) (α : Word) (N : ℕ) (m : ℝ)
    {e : Eigen} {ε M L : ℝ} {K : Set Q}
    (hm : 0 < m) (hε : 0 < ε) (he : q.e = e.scaled ε)
    (hTest : StripNorm.UniformTest (symbols e) Top.form K M L)
    (hK : LowerMatrix.normalized ε (state q (affineClock t d₀ g x)) ∈ K)
    (ha : 0 < α.length) (hN : α.length ≤ N) (ht : t dt = 1)
    (hJ : q.J (affineClock t d₀ g x) ≤ 1)
    (hv : ∀ᶠ y in 𝓝 x, q.Valid (affineClock t d₀ g y))
    (hi : ∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y)
    (hf : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x) :
    let F := affineClock t d₀ g
    let p := F x
    let H := entranceWordColumn q t d₀ g α p
    let S := Real.sqrt (L * StripNorm.testedCost M L) * plainSize q F ε N m x
    (m ^ power α * ‖Gₐ (c q p) H‖ ≤ S) ∧
      (∀ i, m ^ power α * ‖Gᵢ (c q p) H i‖ ≤ S) := by
  intro F p H S
  let w := pulledStateJet q F α x
  let C := entranceWordColumn q t d₀ g α
  let c₀ := c q p
  let A₀ := A q p
  let b := pulledPositionJet q F α x
  let E := StripNorm.testedDensity (N+1) α.length c₀ A₀ 0 w b
  let T := StripNorm.testedCost M L
  have hvalid : q.Valid p := hv.self_of_nhds
  have hcol : H = StripNorm.column w := entranceWordColumn_at q t d₀ g α x ht hi
  have hgauge (P : Q →L[ℝ] State) (h : ∀ᶠ y in 𝓝 x, q.e.ℓ (P (state q (F y))) = 0) :
      q.e.ℓ (P w) = 0 :=
    (jet_linear hf (q.e.ℓ.comp P) α).symm.trans
      ((jet_congr (g := fun _ => (0:ℝ)) h α).self_of_nhds.trans (jet_zero α))
  have hV : c₀.ℓ w.2.2.1 = 0 := hgauge residual (hv.mono fun _ h => h.base.residual)
  have hW (i : Axis) : c₀.ℓ (w.2.2.2 i) = 0 := by
    have hy : PressureRows.label (dy i) = 0 := by
      change Cartesian.e (some i.succ) (some 0) = 0
      simp [Cartesian.e]
    exact hgauge (transverseState i) (hv.mono fun _ h => (h.gauge (dy i)).self_of_nhds.trans hy)
  have hmetric (u : State) : ‖u‖^2 ≤ L * A₀ u u :=
    (hTest.form _ hK u).reverse
  have hnon (u : State) : 0 ≤ A₀ u u := ConeSpeed.metric_nonneg hvalid.ambient _
  have hcomp := SmallDensity.test_packed_raw hvalid hJ hε he hTest hK (N+1) α.length w b hV hW
  have hra : E ≤ T * plainRaw q F ε N α x := hcomp.forward
  have hJL : 0 ≤ L := zero_le_one.trans hTest.metric
  have hT : 0 ≤ T := zero_le_one.trans hcomp.one
  have hJ₀ : 0 ≤ c₀.J := hvalid.positive.le
  have hD : 0 ≤ plainDensity q F ε N m x :=
    Finset.sum_nonneg fun β _ => mul_nonneg (Real.rpow_nonneg hm.le _)
      ((StripNorm.base_nonneg _ _).trans (StripNorm.base_le _ _ hJ₀))
  have hshare : m ^ (2*power α) * plainRaw q F ε N α x ≤
      plainDensity q F ε N m x :=
    Finset.single_le_sum (f := fun β => m ^ (2*power β) * plainRaw q F ε N β x)
      (fun β _ => mul_nonneg (Real.rpow_nonneg hm.le _)
        ((StripNorm.base_nonneg _ _).trans (StripNorm.base_le _ _ hJ₀))) (positive_mem ha hN)
  have hE : A₀ (Gₐ c₀ H) (Gₐ c₀ H) + ∑ i, A₀ (Gᵢ c₀ H i) (Gᵢ c₀ H i) ≤ E := by
    rw [hcol]
    unfold E StripNorm.testedDensity StripNorm.testedPair
    have hZ : StripNorm.testVector (N+1) α.length c₀ 0 (c₀.Z (StripNorm.column w)) =
        c₀.Z (StripNorm.column w) := by simp [StripNorm.testVector]
    rw [hZ]
    have hTail : 0 ≤ c₀.J *
        (A₀ (c₀.Z (StripNorm.column w)) (c₀.Z (StripNorm.column w)) +
          ∑ i, A₀ (StripNorm.transverseColumns (N+1) α.length c₀ (StripNorm.column w) i)
                 (StripNorm.transverseColumns (N+1) α.length c₀ (StripNorm.column w) i)) :=
      mul_nonneg hJ₀ (add_nonneg (hnon _) (Finset.sum_nonneg fun i _ => hnon _))
    linarith only [hTail,sq_nonneg ‖w.1‖,sq_nonneg b]
  have hmain (u : State) (hu : A₀ u u ≤ E) : m ^ power α * ‖u‖ ≤ S := by
    apply (sq_le_sq₀ (mul_nonneg (Real.rpow_nonneg hm.le _) (norm_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
    change (m ^ power α * ‖u‖)^2 ≤
      (Real.sqrt (L*T) * Real.sqrt (plainDensity q F ε N m x))^2
    rw [mul_pow,mul_pow,sq_weight hm.le,Real.sq_sqrt (mul_nonneg hJL hT),Real.sq_sqrt hD]
    calc
      _ ≤ m ^ (2*power α) * (L*(T*plainRaw q F ε N α x)) :=
        mul_le_mul_of_nonneg_left
          ((hmetric u).trans (mul_le_mul_of_nonneg_left (hu.trans hra) hJL))
          (Real.rpow_nonneg hm.le _)
      _ = (L*T) * (m ^ (2*power α)*plainRaw q F ε N α x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hshare (mul_nonneg hJL hT)
  constructor
  · exact hmain _ ((le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hnon _)).trans hE)
  · intro i
    exact hmain _ ((Finset.single_le_sum (f := fun j => A₀ (Gᵢ c₀ H j) (Gᵢ c₀ H j))
      (fun _ _ => hnon _) (Finset.mem_univ _)).trans ((le_add_of_nonneg_left (hnon _)).trans hE))

theorem plain_geom_test_block_norm
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point)
    (α : Word) (N : ℕ) (m : ℝ) {e : Eigen} {ε M L : ℝ} {K : Set Q}
    (hm : 0 < m) (hε : 0 < ε) (he : q.e = e.scaled ε)
    (hTest : StripNorm.UniformTest (symbols e) Top.form K M L)
    (hK : LowerMatrix.normalized ε (state q (affineClock t d₀ g x)) ∈ K)
    (ha : 0 < α.length) (hN : α.length ≤ N) (ht : t dt = 1)
    (hJ : q.J (affineClock t d₀ g x) ≤ 1)
    (hv : ∀ᶠ y in 𝓝 x, q.Valid (affineClock t d₀ g y))
    (hi : ∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y)
    (hf : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x) :
    let F := affineClock t d₀ g
    let p := F x
    let H := entranceWordColumn q t d₀ g α p
    let V := (Geometric.Gₐ (c q p) H, Geometric.Gᵢ (c q p) H)
    let S := Real.sqrt (L * StripNorm.testedCost M L) * plainSize q F ε N m x
    m^power α * ‖V‖ ≤ S := by
  intro F p H V S
  obtain ⟨hn,hside⟩ := plain_geometry_test_norm q t d₀ g x α N m hm hε he
    hTest hK ha hN ht hJ hv hi hf
  rw [Prod.norm_def,mul_max_of_nonneg _ _ (Real.rpow_nonneg hm.le _),max_le_iff]
  refine ⟨hn,?_⟩
  have hS : 0 ≤ S := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h : ‖(m^power α) • V.2‖ ≤ S := by
    apply (pi_norm_le_iff_of_nonneg hS).mpr
    intro i
    simpa only [Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hm.le _)] using hside i
  simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hm.le _)] using h

end MHDFourCusp.MHD.PressureWord.Top
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.plain_geometry_test_norm
#print axioms MHDFourCusp.MHD.PressureWord.Top.plain_geom_test_block_norm
