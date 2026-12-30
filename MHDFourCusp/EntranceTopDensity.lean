import MHDFourCusp.SmallDensity
import MHDFourCusp.TiltedCellSignedMass
import MHDFourCusp.TiltedCurlScaled

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Filter Topology
open PressureRows (Chart Eigen D Axis dy clockChange)
open Recovery.Product
open Divergence (dt)
open scoped ContDiff

/-- The uncommuted value/position and the separate geometry terms do not
belong to the signed column energy. They are retained here explicitly. -/
def entranceTopCompanion (q : Chart) (F : Point → Point) (α : Word) (x : Point) : ℝ :=
  let w := pulledStateJet q F α x
  let A₀ := A q (F x)
  let c₀ := c q (F x)
  let H₀ := StripNorm.column w
  (‖w.1‖^2 + (pulledPositionJet q F α x)^2) +
    StripNorm.testedPair A₀ (Geometric.Gₐ c₀ H₀) (Geometric.Gₐ c₀ H₀) (Geometric.Gᵢ c₀ H₀)

/-- The same top-order tilted mass controls the corresponding term of the
scaled density, together with the geometry and raw value/position energies.
The slope factor acts only on this comparison, not on the signed rate. -/
theorem entrance_top_density_reverse (q : Chart) (t : Point →L[ℝ] ℝ)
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
    let κ₀ := 1-(7/4 : ℝ)*∑ i : Axis, |t x * D (dy i) g x|
    κ₀ * pulledScaledRaw q F ε N α x ≤ StripNorm.testedCost M H *
      (entranceTopCompanion q F α x +
        affineColumnCurrent q (entranceWordColumn q t d₀ g α) t d₀ g .t x) := by
  intro F κ₀
  let p := F x
  let w := pulledStateJet q F α x
  let c₀ := c q p
  let A₀ := A q p
  let C := entranceWordColumn q t d₀ g α
  let a := fun i : Axis => t x * D (dy i) g x
  let Z := c₀.Z (StripNorm.column w)
  let B := Corrected.B c₀ (StripNorm.column w)
  let E := entranceTopCompanion q F α x
  have hp : q.Valid p := hv.self_of_nhds
  have zeroWord (P : Q →L[ℝ] State)
      (h : ∀ᶠ y in 𝓝 x, q.e.ℓ (P (state q (F y))) = 0) :
      q.e.ℓ (P w) = 0 :=
    (jet_linear hf (q.e.ℓ.comp P) α).symm.trans
      ((jet_congr (g := fun _ => (0:ℝ)) h α).self_of_nhds.trans (jet_zero α))
  have hV : c₀.ℓ w.2.2.1 = 0 := by
    exact zeroWord residual (hv.mono fun _ h => h.base.residual)
  have hW (i : Axis) : c₀.ℓ (w.2.2.2 i) = 0 := by
    have hside : PressureRows.label (dy i) = 0 := by
      change Cartesian.e (some i.succ) (some 0) = 0
      simp [Cartesian.e]
    exact zeroWord (transverseState i) (hv.mono fun _ h => (h.gauge (dy i)).self_of_nhds.trans hside)
  have hcompare := SmallDensity.test_packed_raw hp hJ hε he hTest hK N α.length w
    (pulledPositionJet q F α x) hV hW
  have hExpr :
      StripNorm.testedDensity N α.length c₀ A₀ 0 w (pulledPositionJet q F α x) =
        E + c₀.J * (A₀ Z Z + ∑ i, A₀ (B i) (B i)) := by
    simp only [StripNorm.testedDensity, StripNorm.testVector,
      StripNorm.transverseColumns, hα, if_true, entranceTopCompanion, StripNorm.testedPair]
    rfl
  have hκ₀ : 0 ≤ κ₀ := sub_nonneg.mpr hSlope
  have hκ₀₁ : κ₀ ≤ 1 := sub_le_self _ (mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun i _ => abs_nonneg _))
  have hE : 0 ≤ E := by
    unfold E entranceTopCompanion StripNorm.testedPair
    exact add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) <|
      add_nonneg (ConeSpeed.metric_nonneg hp.ambient _) <|
        Finset.sum_nonneg fun _ _ => ConeSpeed.metric_nonneg hp.ambient _
  have hMass (u : State) : κ₀ * A₀ u u ≤ clockMass q p a u := by
    have h := clockMass_lower q p hp a u hspeed
    rw [metricLength, Real.sq_sqrt (ConeSpeed.metric_nonneg hp.ambient u)] at h
    exact h
  have hcol : C p = StripNorm.column w := entranceWordColumn_at q t d₀ g α x ht hi
  have hJpos : 0 ≤ c₀.J := hp.positive.le
  have hTime : κ₀ * (c₀.J * (A₀ Z Z + ∑ i, A₀ (B i) (B i))) ≤
      affineColumnCurrent q C t d₀ g .t x := by
    rw [affineColumnCurrent_time_signed]
    change κ₀ * (c₀.J * _) ≤ c₀.J *
      (clockMass q p a ((base q).Z C p) + ∑ i, clockMass q p a (Corrected.B c₀ (C p) i))
    rw [PressureEnergy.Graph.Z, show (base q).c p = c₀ from rfl, hcol]
    rw [mul_left_comm, mul_add, Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (hMass Z) (Finset.sum_le_sum fun i _ => hMass (B i))) hJpos
  calc
    _ ≤ κ₀ * (StripNorm.testedCost M H *
        StripNorm.testedDensity N α.length c₀ A₀ 0 w (pulledPositionJet q F α x)) :=
      mul_le_mul_of_nonneg_left hcompare.reverse hκ₀
    _ = StripNorm.testedCost M H *
        (κ₀*E + κ₀*(c₀.J * (A₀ Z Z + ∑ i, A₀ (B i) (B i)))) := by
      rw [hExpr, mul_left_comm, mul_add κ₀]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (mul_le_of_le_one_left hE hκ₀₁) hTime)
      (zero_le_one.trans hcompare.one)

end MHDFourCusp.MHD.PressureWord.Top

#print axioms MHDFourCusp.MHD.PressureWord.Top.entrance_top_density_reverse
