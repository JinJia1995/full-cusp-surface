import MHDFourCusp.TiltedGeometryBalance
import MHDFourCusp.EntranceTopDensity

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Filter Topology
open PressureEnergy (Dir Col)
open PressureRows (Chart Eigen D Axis dy clockChange)
open Recovery.Product
open Divergence (dt)
open Geometric (Gₐ Gᵢ)
open scoped ContDiff

theorem affineGeometricCurrent_time (q : Chart) (H : Point → Col) (t : Point →L[ℝ] ℝ)
    (d₀ : Point) (g : Point → ℝ) (x : Point) :
    let p := affineClock t d₀ g x
    let a := fun i : Axis => t x * D (dy i) g x
    let c₀ := c q p
    affineGeometricCurrent q H t d₀ g .t x =
      clockMass q p a (Gₐ c₀ (H p)) + ∑ i, clockMass q p a (Gᵢ c₀ (H p) i) := by
  intro p a c₀
  change geometricColumnCurrent q H .t p -
    ∑ i, a i * geometricColumnCurrent q H (.y i) p = _
  simp only [geometricColumnCurrent, GeoFlux.transverse_flux, clockMass,
    map_sub, map_sum, map_smul, smul_eq_mul]
  have hD (i : Axis) : (q.frame p).D i = c₀.D i := rfl
  have hN : GeoFlux.flux c₀ (A q p) (H p) .t =
      A q p (Gₐ c₀ (H p)) (Gₐ c₀ (H p)) +
        ∑ i, A q p (Gᵢ c₀ (H p) i) (Gᵢ c₀ (H p) i) := rfl
  change GeoFlux.flux c₀ (A q p) (H p) .t - _ = _
  rw [hN]
  simp only [hD, A, c₀, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  ring

/-- With the same positive slope budget, the two measured fluxes and the
raw primal term suffice for the top scaled density. There is no second
loss of the small slope factor when the geometry is added. -/
theorem entrance_top_state_geometry_density_reverse (q : Chart) (t : Point →L[ℝ] ℝ)
    (d₀ : Point) (g : Point → ℝ) (x : Point) (α : Word) (N : ℕ)
    {e : Eigen} {ε M H : ℝ} {K : Set Q}
    (hε : 0 < ε) (he : q.e = e.scaled ε)
    (hTest : StripNorm.UniformTest (symbols e) Top.form K M H)
    (hK : LowerMatrix.normalized ε (state q (affineClock t d₀ g x)) ∈ K)
    (hα : α.length = N) (ht : t dt = 1)
    (hJ : q.J (affineClock t d₀ g x) ≤ 1)
    (hv : ∀ᶠ y in 𝓝 x, q.Valid (affineClock t d₀ g y))
    (hi : ∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y)
    (hf : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hspeed : ∀ i : Axis, |q.U (affineClock t d₀ g x) (v i.succ)| +
      ConeSpeed.speed (q.U (affineClock t d₀ g x)) ≤ 7/4)
    (hSlope : (7/4 : ℝ) * ∑ i : Axis, |t x * D (dy i) g x| ≤ 1) :
    let F := affineClock t d₀ g
    let p := F x
    let H₁ := entranceWordColumn q t d₀ g α
    let κ₀ := 1-(7/4 : ℝ)*∑ i : Axis, |t x * D (dy i) g x|
    let w := pulledStateJet q F α x
    let c₀ := c q p
    let A₀ := A q p
    let E := ‖w.1‖^2 + (pulledPositionJet q F α x)^2
    κ₀ * pulledScaledRaw q F ε N α x ≤ StripNorm.testedCost M H *
      (E + affineGeometricCurrent q H₁ t d₀ g .t x +
        affineColumnCurrent q H₁ t d₀ g .t x) := by
  intro F p H₁ κ₀ w c₀ A₀ E
  let a := fun i : Axis => t x * D (dy i) g x
  have hp : q.Valid p := hv.self_of_nhds
  have hgauge (L : Q →L[ℝ] State) (h : ∀ᶠ y in 𝓝 x, q.e.ℓ (L (state q (F y))) = 0) :
      q.e.ℓ (L w) = 0 :=
    (jet_linear hf (q.e.ℓ.comp L) α).symm.trans
      ((jet_congr (g := fun _ => (0:ℝ)) h α).self_of_nhds.trans (jet_zero α))
  have hV : c₀.ℓ w.2.2.1 = 0 := hgauge residual (hv.mono fun _ h => h.base.residual)
  have hW (i : Axis) : c₀.ℓ (w.2.2.2 i) = 0 := by
    have hy : PressureRows.label (dy i) = 0 := by
      change Cartesian.e (some i.succ) (some 0) = 0
      simp [Cartesian.e]
    exact hgauge (transverseState i) (hv.mono fun _ h => (h.gauge (dy i)).self_of_nhds.trans hy)
  have hcompare := SmallDensity.test_packed_raw hp hJ hε he hTest hK N α.length w
    (pulledPositionJet q F α x) hV hW
  have hcol : H₁ p = StripNorm.column w := entranceWordColumn_at q t d₀ g α x ht hi
  have hm (u : State) : κ₀ * A₀ u u ≤ clockMass q p a u := by
    have h := clockMass_lower q p hp a u hspeed
    rw [metricLength,Real.sq_sqrt (ConeSpeed.metric_nonneg hp.ambient u)] at h
    exact h
  let Z := c₀.Z (H₁ p)
  let B := Corrected.B c₀ (H₁ p)
  let EG := A₀ (Gₐ c₀ (H₁ p)) (Gₐ c₀ (H₁ p)) +
    ∑ i, A₀ (Gᵢ c₀ (H₁ p) i) (Gᵢ c₀ (H₁ p) i)
  let ET := c₀.J * (A₀ Z Z + ∑ i, A₀ (B i) (B i))
  have hsplit : StripNorm.testedDensity N α.length c₀ A₀ 0 w (pulledPositionJet q F α x) =
      E + EG + ET := by
    simp only [EG,ET,Z,B,hcol,StripNorm.testedDensity,StripNorm.testedPair,
      StripNorm.transverseColumns,StripNorm.testVector,hα,if_true]
    rfl
  have hGeo : κ₀ * EG ≤ affineGeometricCurrent q H₁ t d₀ g .t x := by
    rw [affineGeometricCurrent_time]
    change κ₀ * _ ≤ clockMass q p a (Gₐ c₀ (H₁ p)) + ∑ i, clockMass q p a (Gᵢ c₀ (H₁ p) i)
    dsimp only [EG]
    rw [mul_add,Finset.mul_sum]
    exact add_le_add (hm _) (Finset.sum_le_sum fun _ _ => hm _)
  have hTop : κ₀ * ET ≤ affineColumnCurrent q H₁ t d₀ g .t x := by
    rw [affineColumnCurrent_time_signed]
    change κ₀ * _ ≤ c₀.J * (clockMass q p a Z + ∑ i, clockMass q p a (B i))
    dsimp only [ET]
    rw [mul_left_comm,mul_add,Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (add_le_add (hm _) (Finset.sum_le_sum fun _ _ => hm _)) hp.positive.le
  have hκ : 0 ≤ κ₀ := sub_nonneg.mpr hSlope
  have hκ₁ : κ₀ ≤ 1 := sub_le_self _ (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  have hE : 0 ≤ E := add_nonneg (sq_nonneg _) (sq_nonneg _)
  calc
    _ ≤ κ₀ * (StripNorm.testedCost M H *
      StripNorm.testedDensity N α.length c₀ A₀ 0 w (pulledPositionJet q F α x)) :=
      mul_le_mul_of_nonneg_left hcompare.reverse hκ
    _ = StripNorm.testedCost M H * (κ₀*E + κ₀*EG + κ₀*ET) := by rw [hsplit,mul_left_comm]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (mul_le_of_le_one_left hE hκ₁) hGeo) hTop)
      (zero_le_one.trans hcompare.one)

end MHDFourCusp.MHD.PressureWord.Top

#print axioms MHDFourCusp.MHD.PressureWord.Top.affineGeometricCurrent_time
#print axioms MHDFourCusp.MHD.PressureWord.Top.entrance_top_state_geometry_density_reverse
