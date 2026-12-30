import MHDFourCusp.TiltedMaterialWeights

/-!
# The spatial derivatives of the lower equation

The coefficient part of a pulled side derivative consists of its
native side derivative plus the slope times the native time derivative.
Both apply to the old packed word. The differentiated word in the
remaining term has exactly one more spatial letter.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
open Cusp Filter Topology
open PressureEnergy (Graph Col Coeff vec Fields partialD totalDiv)
open PressureRows (Chart Axis D HasD dy db clockChange Eigen)
open Divergence (dt)
open Recovery.Product
open scoped ContDiff

/-- Spatial directions in the pulled frame. -/
def Spatial (j : Index) : Prop := j = normalIndex ∨ ∃ i : Axis, j = sideIndex i

theorem Spatial.ne {j : Index} (h : Spatial j) : j ≠ none := by
  rcases h with rfl | ⟨i,rfl⟩
  · decide
  · simp [sideIndex]

theorem packed_spatial (G : Graph) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) (w : Q) (j : Index) (hj : Spatial j)
    (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : DifferentiableAt ℝ g x) (hga : D db g x = 0)
    {ε P s : ℝ} (he₁ : ε ≤ 1) (hP : 0 ≤ P) (hs : 0 ≤ s) :
    let F := affineClock t d₀ g
    let p := F x
    G.FrameC1 p → (∑ i, |lowerClockSlope t g x i| ≤ (1/4 : ℝ)) →
    ColumnBounds G p (StripNorm.column w) P ε s →
    ‖D (Cartesian.e j) (lowerPackedZMap G ∘ F) x w‖ ≤ 2 * tCost P * s := by
  intro F p hG ha hw
  let M := lowerPackedZMap G
  have hM := (lowerPackedZMap_smooth hG).differentiableAt le_rfl
  have hchain {v z : Point} (h : HasD x v F z) : D v (M ∘ F) x = D z M p :=
    ((HasD.eval hM z).comp h).value
  have ht : 0 ≤ tCost P := by unfold tCost yCost; positivity
  have hT (l : PressureEnergy.Dir) : ‖D (vec l) M p w‖ ≤ tCost P * s := by
    rw [lowerPackedZMap_D_native hG]
    exact (hw.T l).trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ht he₁) hs)
  rcases hj with rfl | ⟨i,rfl⟩
  · have hFa : HasD x db F db := by
      simpa only [F, affineClock, hga, mul_zero, zero_smul, add_zero] using
        (PressureRows.clockChange_side t dt g x db hg hb).add (HasD.const x db d₀)
    change ‖D db (M ∘ F) x w‖ ≤ _
    rw [hchain hFa]
    exact (hT .a).trans (by linarith only [mul_nonneg ht hs])
  · let a := lowerClockSlope t g x
    have hFi : HasD x (dy i) F (dy i + a i • dt) := by
      simpa only [F, affineClock, a, lowerClockSlope, add_zero] using
        (PressureRows.clockChange_side t dt g x (dy i) hg (hy i)).add (HasD.const x (dy i) d₀)
    change ‖D (dy i) (M ∘ F) x w‖ ≤ _
    rw [hchain hFi]
    change ‖((fderiv ℝ M p) (vec (.y i) + a i • vec .t)) w‖ ≤ _
    simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
    refine (norm_add_le _ _).trans ((add_le_add (hT (.y i))
      (scalar_le (axis_small ha i) (hT .t))).trans_eq ?_)
    ring

theorem entrance_column (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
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
    let S := pulledScaledSize q F ε N m x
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
  have hs := (pulled_scaled_geometry_and_state q F ε x hm hj hJ hα hN).2
  exact ⟨hw,hs,weightedNorm_bound (Real.rpow_pos_of_pos hm _).le hz hs hw.Z⟩

/-- The two separate bounds also control the exact neighbor cost in
the transverse equation. -/
theorem entrance_spatial_pair (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point)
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
    let S := pulledScaledSize q F ε N m x
    0 ≤ q.J p → q.J p ≤ 1 → G.FrameC1 p →
    (∑ i, |lowerClockSlope t g x i| ≤ (1/4 : ℝ)) →
    weightedNorm (q.J p) b v ≤ zCost P * S ∧
      weightedNorm (q.J p) u z ≤ 2 * tCost P * S := by
  intro G F p b u v z S h₀ h₁ hG ha
  have hP : 0 ≤ P := zero_le_one.trans h.one
  have ht₀ : 0 ≤ 2 * tCost P := by unfold tCost yCost; positivity
  have hs := (pulled_scaled_geometry_and_state q F ε x hm h₀ h₁ hα hN.le).2
  refine ⟨(entrance_column q t d₀ g cut ν x (j::α) N he he₁ hm ht hi h
    (by simp) hN h₀ h₁).2.2, ?_⟩
  have hz := packed_spatial G t d₀ g x (jet α (state q ∘ F) x) j hj hb hy hg hga
    he₁ hP (norm_nonneg _) hG ha (column_bounds q cut ν p he he₁ h _)
  exact weightedNorm_bound (Real.rpow_pos_of_pos hm _).le ht₀ hs hz

theorem entrance_spatial_Z (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point)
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
    let S := pulledScaledSize q F ε N m x
    m ≤ q.J p → q.J p ≤ 1 → G.FrameC1 p →
    (∑ i, |lowerClockSlope t g x i| ≤ (1/4 : ℝ)) →
    weightedNorm (q.J p) (m ^ power α) (D (Cartesian.e j) (G.Z W ∘ F) x) ≤
      spatialLoss m * ((zCost P + 2 * tCost P) * S) := by
  intro G F p W S h₀ h₁ hG ha
  obtain ⟨hv,hz⟩ := entrance_spatial_pair q t d₀ g cut ν x α N j hj he he₁ hm
    ht hb hy hg hga hi h hα hN (hm.le.trans h₀) h₁ hG ha
  let u := m ^ power α
  let b := m ^ power (j::α)
  let v := G.Z (entranceWordColumn q t d₀ g (j::α)) p
  let z := D (Cartesian.e j) (lowerPackedZMap G ∘ F) x (jet α (state q ∘ F) x)
  have hμ := spatialLoss_one hm (h₀.trans h₁)
  have hu : 0 ≤ u := (Real.rpow_pos_of_pos hm _).le
  have hF : DifferentiableAt ℝ F x := by
    have hFi := (PressureRows.clockChange_side t dt g x db hg hb).add (HasD.const x db d₀)
    exact hFi.diff
  have heq : D (Cartesian.e j) (G.Z W ∘ F) x = v + z :=
    entrance_lower_Z_neighbor q G t d₀ g x α j ht hi hF hG hf
  rw [heq]
  have hstep : u ≤ spatialLoss m * b :=
    lower_actual_spatial_weight_step hm (h₀.trans h₁) α j hj.ne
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
