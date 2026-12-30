import MHDFourCusp.TiltedMovingPlain
import MHDFourCusp.TiltedMaterialStep

/-!
# Spatial differentiation at the derivative weight

The cost of adding a spatial letter uses only positivity of J and
the upper bound on the weight. It does not compare the two.
-/
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 7500
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
open Cusp Filter Topology
open PressureEnergy (Graph Col Coeff vec Fields partialD totalDiv)
open PressureRows (Chart Axis D HasD dy db clockChange Eigen)
open Divergence (dt)
open Recovery.Product
open Joint.Higher (plainSize plain_geometry_and_state)
open scoped ContDiff

theorem plain_column (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (cut : ℝ → ℝ) (ν : ℝ) (x : Point) (α : Word) (N : ℕ)
    {ε P m : ℝ} (he : 0 ≤ ε) (he₁ : ε ≤ 1) (hm : 0 < m)
    (ht : t dt = 1) (hi : ∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y)
    (h : SmallChange.Bounds q (affineClock t d₀ g x) ε P)
    (hα : 0 < α.length) (hN : α.length ≤ N) :
    let G := PressureEnergy.Solution.graph q cut ν
    let F := affineClock t d₀ g
    let p := F x
    let W := entranceWordColumn q t d₀ g α
    let u := m ^ power α
    let s := ‖SmallDensity.scaled ε (jet α (state q ∘ F) x)‖
    let S := plainSize q F ε N m x
    0 ≤ q.J p → q.J p ≤ 1 →
    ColumnBounds G p (W p) P ε s ∧ u * (Real.sqrt (q.J p) * s) ≤ S ∧
      weightedNorm (q.J p) u (G.Z W p) ≤ zCost P * S := by
  intro G F p W u s S hj hJ
  have hw : ColumnBounds G p (W p) P ε s := by
    unfold W p F
    rw [entranceWordColumn_at q t d₀ g α x ht hi]
    exact column_bounds q cut ν _ he he₁ h _
  have hP : 0 ≤ P := zero_le_one.trans h.one
  have hz : 0 ≤ zCost P := by unfold zCost yCost; positivity
  have hs := (plain_geometry_and_state q F ε x hm hj hJ hα hN).2
  exact ⟨hw,hs,weightedNorm_bound (Real.rpow_pos_of_pos hm _).le hz hs hw.Z⟩

/-- The two separate bounds also control the exact neighbor cost in
the transverse equation. -/
theorem plain_spatial_pair (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (cut : ℝ → ℝ) (ν : ℝ) (x : Point) (α : Word) (N : ℕ)
    (j : Index) (hj : Spatial j)
    {ε P m : ℝ} (he : 0 ≤ ε) (he₁ : ε ≤ 1) (hm : 0 < m)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : DifferentiableAt ℝ g x) (hga : D db g x = 0)
    (hi : ∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y)
    (h : SmallChange.Bounds q (affineClock t d₀ g x) ε P)
    (hα : 0 < α.length) (hN : α.length < N) :
    let G := PressureEnergy.Solution.graph q cut ν
    let F := affineClock t d₀ g
    let p := F x
    let b := m ^ power (j::α)
    let u := m ^ power α
    let v := G.Z (entranceWordColumn q t d₀ g (j::α)) p
    let z := D (Cartesian.e j) (lowerPackedZMap G ∘ F) x (jet α (state q ∘ F) x)
    let S := plainSize q F ε N m x
    0 ≤ q.J p → q.J p ≤ 1 → G.FrameC1 p →
    (∑ i, |lowerClockSlope t g x i| ≤ (1/4 : ℝ)) →
    weightedNorm (q.J p) b v ≤ zCost P * S ∧
      weightedNorm (q.J p) u z ≤ 2 * tCost P * S := by
  intro G F p b u v z S h₀ h₁ hG ha
  have hP : 0 ≤ P := zero_le_one.trans h.one
  have ht₀ : 0 ≤ 2 * tCost P := by unfold tCost yCost; positivity
  have hs := (plain_geometry_and_state q F ε x hm h₀ h₁ hα hN.le).2
  refine ⟨(plain_column q t d₀ g cut ν x (j::α) N he he₁ hm ht hi h
    (by simp) hN h₀ h₁).2.2, ?_⟩
  have hz := packed_spatial G t d₀ g x (jet α (state q ∘ F) x) j hj hb hy hg hga
    he₁ hP (norm_nonneg _) hG ha (column_bounds q cut ν p he he₁ h _)
  exact weightedNorm_bound (Real.rpow_pos_of_pos hm _).le ht₀ hs hz

theorem plain_spatial_Z (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (cut : ℝ → ℝ) (ν : ℝ) (x : Point) (α : Word) (N : ℕ)
    (j : Index) (hj : Spatial j)
    {ε P m : ℝ} (he : 0 ≤ ε) (he₁ : ε ≤ 1) (hm : 0 < m)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : DifferentiableAt ℝ g x) (hga : D db g x = 0)
    (hi : ∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y)
    (h : SmallChange.Bounds q (affineClock t d₀ g x) ε P)
    (hα : 0 < α.length) (hN : α.length < N)
    (hf : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x) :
    let G := PressureEnergy.Solution.graph q cut ν
    let F := affineClock t d₀ g
    let p := F x
    let W := entranceWordColumn q t d₀ g α
    let S := plainSize q F ε N m x
    0 ≤ q.J p → m ≤ 1 → q.J p ≤ 1 → G.FrameC1 p →
    (∑ i, |lowerClockSlope t g x i| ≤ (1/4 : ℝ)) →
    weightedNorm (q.J p) (m ^ power α) (D (Cartesian.e j) (G.Z W ∘ F) x) ≤
      spatialLoss m * ((zCost P + 2 * tCost P) * S) := by
  intro G F p W S h₀ hm₁ h₁ hG ha
  obtain ⟨hv,hz⟩ := plain_spatial_pair q t d₀ g cut ν x α N j hj he he₁ hm
    ht hb hy hg hga hi h hα hN h₀ h₁ hG ha
  let u := m ^ power α
  let b := m ^ power (j::α)
  let v := G.Z (entranceWordColumn q t d₀ g (j::α)) p
  let z := D (Cartesian.e j) (lowerPackedZMap G ∘ F) x (jet α (state q ∘ F) x)
  have hμ := spatialLoss_one hm hm₁
  have hu : 0 ≤ u := (Real.rpow_pos_of_pos hm _).le
  have hF : DifferentiableAt ℝ F x := by
    have hFi := (PressureRows.clockChange_side t dt g x db hg hb).add (HasD.const x db d₀)
    exact hFi.diff
  have heq : D (Cartesian.e j) (G.Z W ∘ F) x = v + z :=
    entrance_lower_Z_neighbor q G t d₀ g x α j ht hi hF hG hf
  rw [heq]
  have hstep : u ≤ spatialLoss m * b :=
    lower_actual_spatial_weight_step hm hm₁ α j hj.ne
  calc
    _ ≤ weightedNorm (q.J p) u v + weightedNorm (q.J p) u z := by
      unfold weightedNorm
      rw [← mul_add, ← mul_add]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (norm_add_le _ _) (Real.sqrt_nonneg _)) hu
    _ ≤ spatialLoss m * weightedNorm (q.J p) b v +
        spatialLoss m * weightedNorm (q.J p) u z := by
      refine add_le_add ?_ (le_mul_of_one_le_left (weightedNorm_nonneg hu _) hμ)
      unfold weightedNorm
      rw [← mul_assoc (spatialLoss m)]
      exact mul_le_mul_of_nonneg_right hstep (by positivity)
    _ ≤ _ := by
      rw [← mul_add, add_mul (zCost P)]
      exact mul_le_mul_of_nonneg_left (add_le_add hv hz) (zero_le_one.trans hμ)

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.plain_column
#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.plain_spatial_pair
#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.plain_spatial_Z
