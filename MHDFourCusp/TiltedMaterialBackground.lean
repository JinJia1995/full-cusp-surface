import MHDFourCusp.TiltedMaterialTransport

/-!
# The transverse part of the lower material background

All three summands in the exact background are estimated together.
After the projection error is separated, only a single factor of
m^(-9/10) multiplies the squared pulled state size.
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

def advectionCost (P B : ℝ) := B * (P*B + 2*(2*B) + (P + 2*B))

def transverseCost (A P B K : ℝ) :=
  2 * ((advectionCost P B * A + B) * (uCost P)^2 + 2 * workCost A P B K)

variable {q : Chart} {t : Point →L[ℝ] ℝ} {d₀ : Point} {g : Point → ℝ}
    {cut : ℝ → ℝ} {ν : ℝ} {x : Point} {m ε P A B K : ℝ}

theorem TransportData.advection_bound (d : TransportData q t d₀ g cut ν x m ε P A B K) :
    let G := PressureEnergy.Solution.graph q cut ν
    let p := affineClock t d₀ g x
    |advection G t d₀ g x| ≤ spatialLoss m * advectionCost P B * G.fields.J p := by
  intro G p
  let f := G.fields
  let j := f.J p
  let J := f.J ∘ affineClock t d₀ g
  have hB := d.bound.nonneg
  have hP : 0 ≤ P := zero_le_one.trans d.coeff.one
  have hj : 0 ≤ j := d.weight.le.trans d.spacing
  have hJ : j ≤ Real.sqrt j := by
    apply (Real.le_sqrt hj hj).mpr
    simpa only [sq] using (mul_le_of_le_one_right hj (show j ≤ 1 from d.upper))
  have hσ : |f.σ p * D db J x| ≤ P * (B * Real.sqrt j) := by
    rw [abs_mul]
    exact mul_le_mul (sigma_le d.small d.coeff) d.bound.normal (abs_nonneg _) hP
  have hs : |∑ i, G.d i p * D (dy i) J x| ≤ 2 * (2 * (B * Real.sqrt j)) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply axis_two
    intro i
    rw [abs_mul]
    exact mul_le_mul ((d.drift i).trans (by norm_num)) (d.bound.side i)
      (abs_nonneg _) (by norm_num)
  have h₁ : |partialD .a f.σ p| ≤ P :=
    (d.coeff.dSigma .a).trans (mul_le_of_le_one_right hP d.small)
  have h₂ : |∑ i, partialD (.y i) (G.d i) p| ≤ 2 * B :=
    (Finset.abs_sum_le_sum_abs _ _).trans (axis_two d.bound.drift')
  have h₃ : |j * (partialD .a f.σ p - ∑ i, partialD (.y i) (G.d i) p)| ≤
      Real.sqrt j * (P+2*B) := by
    rw [abs_mul, abs_of_nonneg hj]
    exact mul_le_mul hJ ((abs_sub _ _).trans (add_le_add h₁ h₂)) (abs_nonneg _)
      (Real.sqrt_nonneg _)
  have h₄ := ((abs_sub _ _).trans (add_le_add hσ hs))
  unfold advection
  rw [abs_mul]
  refine (mul_le_mul d.bound.lapse ((abs_add_le _ _).trans (add_le_add h₄ h₃))
    (abs_nonneg _) hB).trans ?_
  have hC : 0 ≤ advectionCost P B := by unfold advectionCost; positivity
  calc
    _ = advectionCost P B * Real.sqrt j := by unfold advectionCost; ring
    _ ≤ advectionCost P B * (spatialLoss m * j) :=
      mul_le_mul_of_nonneg_left (spatialLoss_sqrt d.weight d.spacing d.upper) hC
    _ = _ := by unfold j f; ring

private theorem sum_three (a b c e : Axis → ℝ)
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

def totalLoad (G : Graph) (W : Point → Col) (p : Point) (s w : ℝ) :=
  ∑ i, transverseLoad G W p s w i

/-- Leave the entire Z background unchanged. Both the signed error
and its negative obey the same estimate. -/
theorem TransportData.background_bound (d : TransportData q t d₀ g cut ν x m ε P A B K)
    (α : Word) (N : ℕ) (hα : 0 < α.length) (hN : α.length < N) :
    let G := PressureEnergy.Solution.graph q cut ν
    let F := affineClock t d₀ g
    let p := F x
    let W := entranceWordColumn q t d₀ g α
    let u := m ^ power α
    let S := pulledScaledSize q F ε N m x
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
  have hu : 0 ≤ u := (Real.rpow_pos_of_pos d.weight _).le
  have hj : 0 ≤ f.J p := d.weight.le.trans d.spacing
  have hμ : 1 ≤ μ := spatialLoss_one d.weight (d.spacing.trans d.upper)
  have hμ₀ := zero_le_one.trans hμ
  have hB := d.bound.nonneg
  have hP := zero_le_one.trans d.coeff.one
  have hC : 0 ≤ advectionCost P B := by unfold advectionCost; positivity
  have h₁ (i : Axis) : u^2 * |h * a i| ≤ μ * advectionCost P B * A * (uCost P * S)^2 :=
    weighted_diagonal hj hu (mul_nonneg hμ₀ hC) d.advection_bound d.metric
      (d.U_bound α N hα hN.le i)
  have h₂ (i : Axis) : u^2 * |f.J p * b i| ≤ 1 * B * (uCost P * S)^2 :=
    weighted_diagonal hj hu zero_le_one (by rw [abs_of_nonneg hj, one_mul])
      d.bound.metric' (d.U_bound α N hα hN.le i)
  have h₃ (i : Axis) : u^2 * |f.J p * e i| ≤ μ * (workCost A P B K * S^2) +
      loadCost A P * S * r i := d.U_work α N hα hN i hw
  have he : background G W t d₀ g x - zBackground G W t d₀ g x =
      h * (∑ i, a i) + f.J p * (∑ i, b i) + 2 * f.J p * (∑ i, e i) := by
    unfold background
    simp only [sub_eq_add_neg]
    change zBackground G W t d₀ g x + h * (∑ i, a i) + f.J p * (∑ i, b i) +
      2 * f.J p * (∑ i, e i) + -zBackground G W t d₀ g x = _
    ring
  rw [he]
  refine (sum_three a b e r u h (f.J p) _ _ _ _ h₁ h₂ h₃).trans ?_
  have h₄ := le_mul_of_one_le_left
    (mul_nonneg hB (sq_nonneg (uCost P * S))) hμ
  change _ ≤ μ * (transverseCost A P B K * S^2) + 2 * loadCost A P * S * (∑ i, r i)
  unfold transverseCost
  linarith only [h₄]

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
end
