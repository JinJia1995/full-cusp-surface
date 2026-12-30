import MHDFourCusp.TiltedMovingSoftTransport
import MHDFourCusp.TiltedMaterialBackground

/-!
# The transverse material derivative

Only here is the derivative loss enlarged to the physical loss.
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

variable {q : Chart} {t : Point →L[ℝ] ℝ} {d₀ : Point} {g : Point → ℝ}
    {cut : ℝ → ℝ} {ν : ℝ} {x : Point} {m w ε P A B K : ℝ}

theorem loss_anti {m w : ℝ} (hm : 0 < m) (hmw : m ≤ w) : spatialLoss w ≤ spatialLoss m :=
  Real.rpow_le_rpow_of_nonpos hm hmw (by norm_num)

private theorem sum_material_terms (a b c e : Axis → ℝ)
    (w h j x y z r : ℝ)
    (ha : ∀ i, w^2 * |h * a i| ≤ x)
    (hb : ∀ i, w^2 * |j * b i| ≤ y)
    (hc : ∀ i, w^2 * |j * c i| ≤ z + r * e i) :
    w^2 * |h * (∑ i, a i) + j * (∑ i, b i) + 2 * j * (∑ i, c i)| ≤
      2 * (x + y + 2*z) + 2*r * (∑ i, e i) := by
  let H (i : Axis) := h * a i + j * b i + 2 * (j * c i)
  have hsum (i : Axis) : w^2 * |H i| ≤ x + y + 2*(z + r*e i) := by
    have hs := (abs_add_le _ _).trans
      (add_le_add (abs_add_le (h * a i) (j * b i)) (le_refl |2 * (j * c i)|))
    rw [abs_mul 2, abs_of_pos (by norm_num : (0:ℝ) < 2)] at hs
    refine (mul_le_mul_of_nonneg_left hs (sq_nonneg w)).trans ?_
    linarith only [ha i,hb i,hc i]
  have he : h * (∑ i, a i) + j * (∑ i, b i) + 2 * j * (∑ i, c i) = ∑ i, H i := by
    simp only [H, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
  rw [he]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (sq_nonneg w)).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun i _ => hsum i).trans_eq ?_
  simp only [Fin.sum_univ_two]
  ring

theorem TransportData.background_at (d : TransportData q t d₀ g cut ν x m ε P A B K)
    (weight : w ∈ Set.Ioc 0 1) (hmw : m ≤ w)
    (α : Word) (N : ℕ) (hα : 0 < α.length) (hN : α.length < N) :
    let G := PressureEnergy.Solution.graph q cut ν
    let F := affineClock t d₀ g
    let p := F x
    let W := entranceWordColumn q t d₀ g α
    let u := w ^ power α
    let S := plainSize q F ε N w x
    Graph.ColumnC1 W p →
    u^2 * |background G W t d₀ g x - zBackground G W t d₀ g x| ≤
      spatialLoss m * (transverseCost A P B K * S^2) +
      2 * loadCost A P * S * totalLoad G W p (g x) u := by
  intro G F p W u S hw
  let f := G.fields
  let L := direction (G.c p) (lowerClockSlope t g x) (g x)
  let Y := U G W t d₀ g
  let a := fun i => f.A p (Y i x) (Y i x)
  let b := fun i => D L (f.A ∘ F) x (Y i x) (Y i x)
  let e := fun i => f.A p (Y i x) (D L (Y i) x)
  let r := transverseLoad G W p (g x) u
  let μ := spatialLoss m
  let h := advection G t d₀ g x
  have hu : 0 ≤ u := (Real.rpow_pos_of_pos weight.1 _).le
  have hj : 0 ≤ f.J p := d.weight.le.trans d.spacing
  have hμ : 1 ≤ μ := spatialLoss_one d.weight (d.spacing.trans d.upper)
  have hμ₀ := zero_le_one.trans hμ
  have hB := d.bound.nonneg
  have hP := zero_le_one.trans d.coeff.one
  have hC : 0 ≤ advectionCost P B := by unfold advectionCost; positivity
  have h₁ (i : Axis) : u^2 * |h * a i| ≤ μ * advectionCost P B * A * (uCost P * S)^2 :=
    weighted_diagonal hj hu (mul_nonneg hμ₀ hC) d.advection_bound d.metric
      (d.U_at weight α N hα hN.le i)
  have h₂ (i : Axis) : u^2 * |f.J p * b i| ≤ 1 * B * (uCost P * S)^2 :=
    weighted_diagonal hj hu zero_le_one (by rw [abs_of_nonneg hj, one_mul])
      d.bound.metric' (d.U_at weight α N hα hN.le i)
  have h₃ (i : Axis) : u^2 * |f.J p * e i| ≤ μ * (workCost A P B K * S^2) +
      loadCost A P * S * r i := by
    have hwk : 0 ≤ workCost A P B K := by
      have ha := (norm_nonneg (f.A p)).trans d.metric
      have hk := d.proj₀
      unfold workCost stepCost rCost uCost pCost vCost zCost tCost yCost
      positivity
    exact (d.U_work_at weight α N hα hN i hw).trans (add_le_add
      (mul_le_mul_of_nonneg_right (loss_anti d.weight hmw) (mul_nonneg hwk (sq_nonneg _))) le_rfl)
  have he : background G W t d₀ g x - zBackground G W t d₀ g x =
      h * (∑ i, a i) + f.J p * (∑ i, b i) + 2 * f.J p * (∑ i, e i) := by
    unfold background
    simp only [sub_eq_add_neg]
    change zBackground G W t d₀ g x + h * (∑ i, a i) + f.J p * (∑ i, b i) +
      2 * f.J p * (∑ i, e i) + -zBackground G W t d₀ g x = _
    ring
  rw [he]
  refine (sum_material_terms a b e r u h (f.J p) _ _ _ _ h₁ h₂ h₃).trans ?_
  have h₄ := le_mul_of_one_le_left
    (mul_nonneg hB (sq_nonneg (uCost P * S))) hμ
  change _ ≤ μ * (transverseCost A P B K * S^2) + 2 * loadCost A P * S * (∑ i, r i)
  unfold transverseCost
  linarith only [h₄]

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.TransportData.background_at
