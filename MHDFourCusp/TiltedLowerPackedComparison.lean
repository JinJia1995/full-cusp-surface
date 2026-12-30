import MHDFourCusp.TiltedGeometricMass
import MHDFourCusp.TiltedLowerActualMass

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Set Filter Topology
open PressureRows (Chart Eigen D Axis dy clockChange)
open Recovery.Product
open Divergence (dt)
open Geometric (Gₐ Gᵢ)
open scoped ContDiff Topology

/-- At a lower order the same tilted lower current controls the raw
primal and residual norm together with the separate geometric mass.
The constant is used only in comparison, not in the signed rate. -/
theorem entrance_lower_state_geometry_density_reverse (q : Chart) (t : Point →L[ℝ] ℝ)
    (d₀ : Point) (g : Point → ℝ) (cut : ℝ → ℝ) (ν : ℝ) (x : Point) (α : Word) (N : ℕ)
    {e : Eigen} {ε M H : ℝ} {K : Set Q}
    (hε : 0 < ε) (he : q.e = e.scaled ε)
    (hTest : StripNorm.UniformTest (symbols e) Top.form K M H)
    (hK : LowerMatrix.normalized ε (state q (affineClock t d₀ g x)) ∈ K)
    (hα : α.length < N) (ht : t dt = 1)
    (hJ : q.J (affineClock t d₀ g x) ≤ 1)
    (hv : ∀ᶠ y in 𝓝 x, q.Valid (affineClock t d₀ g y))
    (hi : ∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y)
    (hf : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hspeed : ∀ i : Axis, |q.U (affineClock t d₀ g x) (v i.succ)| +
      ConeSpeed.speed (q.U (affineClock t d₀ g x)) ≤ 7/4)
    (hSlope : ∑ i : Axis, |t x * D (dy i) g x| ≤ (1/4 : ℝ)) :
    let F := affineClock t d₀ g
    let p := F x
    let H₁ := entranceWordColumn q t d₀ g α
    let G := PressureEnergy.Solution.graph q cut ν
    let w := pulledStateJet q F α x
    let E := ‖w.1‖^2 + (pulledPositionJet q F α x)^2
    (∀ i : Axis, |G.d i p| ≤ (7/4 : ℝ)) →
    |G.fields.m p| * PressureEnergy.bound (G.fields.U p) (G.fields.K p) (G.fields.Λ p) ≤ 1/2 →
    (1/16 : ℝ) * pulledScaledRaw q F ε N α x ≤ StripNorm.testedCost M H *
      (E + affineGeometricCurrent q H₁ t d₀ g .t x +
        affineLowerCurrent G H₁ t d₀ g .t x) := by
  intro F p H₁ G w E hd hM
  let c₀ := c q p
  let A₀ := A q p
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
  have hm (u : State) : (1/16 : ℝ) * A₀ u u ≤ clockMass q p a u := by
    have h := clockMass_lower q p hp a u hspeed
    rw [metricLength,Real.sq_sqrt (ConeSpeed.metric_nonneg hp.ambient u)] at h
    exact (mul_le_mul_of_nonneg_right (by linarith only [hSlope])
      (ConeSpeed.metric_nonneg hp.ambient u)).trans h
  let Z := c₀.Z (H₁ p)
  let B := c₀.Y (H₁ p)
  let EG := A₀ (Gₐ c₀ (H₁ p)) (Gₐ c₀ (H₁ p)) +
    ∑ i, A₀ (Gᵢ c₀ (H₁ p) i) (Gᵢ c₀ (H₁ p) i)
  let ET := c₀.J * (A₀ Z Z + ∑ i, A₀ (B i) (B i))
  have hsplit : StripNorm.testedDensity N α.length c₀ A₀ 0 w (pulledPositionJet q F α x) =
      E + EG + ET := by
    simp only [EG,ET,Z,B,hcol,StripNorm.testedDensity,StripNorm.testedPair,
      StripNorm.transverseColumns,StripNorm.testVector,hα.ne,if_false,zero_smul,sub_zero] <;> rfl
  have hGeo : (1/16 : ℝ) * EG ≤ affineGeometricCurrent q H₁ t d₀ g .t x := by
    rw [affineGeometricCurrent_time]
    change (1/16 : ℝ) * _ ≤ clockMass q p a (Gₐ c₀ (H₁ p)) + ∑ i, clockMass q p a (Gᵢ c₀ (H₁ p) i)
    dsimp only [EG]
    rw [mul_add,Finset.mul_sum]
    exact add_le_add (hm _) (Finset.sum_le_sum fun _ _ => hm _)
  have hLow : (1/16 : ℝ) * ET ≤ affineLowerCurrent G H₁ t d₀ g .t x := by
    rw [affineLowerCurrent_time]
    change (1/16 : ℝ) * (q.J p * (G.fields.A p (G.Z H₁ p) (G.Z H₁ p) +
      G.squareY H₁ p)) ≤ q.J p * lowerTiltedMass G H₁ p a
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (lowerTiltedMass_coercive G H₁ p a hp.ambient hM hspeed hd
      hSlope) hp.positive.le
  have hE : 0 ≤ E := add_nonneg (sq_nonneg _) (sq_nonneg _)
  calc
    _ ≤ (1/16 : ℝ) * (StripNorm.testedCost M H *
      StripNorm.testedDensity N α.length c₀ A₀ 0 w (pulledPositionJet q F α x)) :=
      mul_le_mul_of_nonneg_left hcompare.reverse (by norm_num)
    _ = StripNorm.testedCost M H * ((1/16 : ℝ)*E + (1/16 : ℝ)*EG + (1/16 : ℝ)*ET) := by rw [hsplit,mul_left_comm]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (mul_le_of_le_one_left hE (by norm_num)) hGeo) hLow)
      (zero_le_one.trans hcompare.one)

end MHDFourCusp.MHD.PressureWord.Top
