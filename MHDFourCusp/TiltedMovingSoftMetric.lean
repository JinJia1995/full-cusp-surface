import MHDFourCusp.TiltedMovingSoftSpatial
import MHDFourCusp.TiltedMaterialBudget

/-!
# The physical spacing factor in the material terms

The cost of the square root of J is taken at the true minimum.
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

theorem TransportData.regularJ_at (d : TransportData q t d₀ g cut ν x m ε P A B K)
    (weight : w ∈ Set.Ioc 0 1)
    (α : Word) (N : ℕ) (hα : 0 < α.length) (hN : α.length ≤ N)
    {H ν₀ : ℝ} (hν : 0 ≤ ν₀) :
    let G := PressureEnergy.Solution.graph q cut ν
    let F := affineClock t d₀ g
    let p := F x
    let f := G.fields
    let Z := G.Z (entranceWordColumn q t d₀ g α) p
    let u := w ^ power α
    let S := plainSize q F ε N w x
    MetricDerivative G p H → |f.m p| ≤ 1 → f.m' p = ν₀ / ε →
    u^2 * |g x * f.J p * regularJ f p Z Z| ≤
      B * regularJCost A P H ν₀ * (zCost P * S)^2 := by
  intro G F p f Z u S hH hm hν'
  have hj : 0 ≤ f.J p := d.weight.le.trans d.spacing
  have hu : 0 ≤ u := (Real.rpow_pos_of_pos weight.1 _).le
  have hZ := (plain_column q t d₀ g cut ν x α N d.positive.le d.small
    weight.1 d.tm d.inv d.coeff hα hN hj d.upper).2.2
  have h : |g x * f.J p| ≤ B * f.J p := by
    rw [abs_mul, abs_of_nonneg hj]
    exact mul_le_mul_of_nonneg_right d.bound.lapse hj
  exact weighted_diagonal hj hu d.bound.nonneg h (d.regularJ_bound hν hH hm hν') hZ

theorem TransportData.spacing_at (d : TransportData q t d₀ g cut ν x m ε P A B K)
    (weight : w ∈ Set.Ioc 0 1)
    (α : Word) (N : ℕ) (hα : 0 < α.length) (hN : α.length ≤ N) :
    let G := PressureEnergy.Solution.graph q cut ν
    let F := affineClock t d₀ g
    let p := F x
    let W := entranceWordColumn q t d₀ g α
    let u := w ^ power α
    let S := plainSize q F ε N w x
    |G.fields.m p| ≤ 1 →
    u^2 * |spacingWork G W t d₀ g x| ≤ spatialLoss m * (spacingCost A P B * S^2) := by
  intro G F p W u S hm
  let f := G.fields
  let z := G.Z W p
  let J := f.J ∘ F
  let j := f.J p
  let μ := spatialLoss m
  have hB := d.bound.nonneg
  have hP := zero_le_one.trans d.coeff.one
  have hu : 0 ≤ u := (Real.rpow_pos_of_pos weight.1 _).le
  have hμ : 0 ≤ μ := zero_le_one.trans (spatialLoss_one d.weight (d.spacing.trans d.upper))
  have hj : 0 ≤ j := d.weight.le.trans d.spacing
  have hJ : Real.sqrt j ≤ μ * j := spatialLoss_sqrt d.weight d.spacing d.upper
  have hZ : weightedNorm j u z ≤ zCost P * S := (plain_column q t d₀ g cut ν x α N
    d.positive.le d.small weight.1 d.tm d.inv d.coeff hα hN hj d.upper).2.2
  have h₀ : |f.σ p * D db J x| ≤ P * B * μ * j := by
    rw [abs_mul]
    refine (mul_le_mul (sigma_le d.small d.coeff) d.bound.normal (abs_nonneg _) hP).trans ?_
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJ hB) hP).trans_eq (by ring)
  have h₁ : u^2 * |f.σ p * D db J x * f.mass p z z| ≤
      P * B * μ * (A + A*P) * (zCost P * S)^2 :=
    weighted_diagonal hj hu (by positivity) h₀ (mass_bound d.metric d.coeff.M hm) hZ
  have h₂ (i : Axis) : u^2 * |D (dy i) J x * f.AD i p z z| ≤
      B * μ * (A * P) * (zCost P * S)^2 := by
    have h : |D (dy i) J x| ≤ B * μ * j :=
      (d.bound.side i).trans ((mul_le_mul_of_nonneg_left hJ hB).trans_eq (mul_assoc _ _ _).symm)
    exact weighted_diagonal hj hu (by positivity) h (compose_bound d.metric (d.coeff.D i)) hZ
  let r := fun i => D (dy i) J x * f.AD i p z z
  have h₃ : u^2 * |∑ i, r i| ≤ 2 * (B * μ * (A * P) * (zCost P * S)^2) := by
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (sq_nonneg _)).trans ?_
    rw [Finset.mul_sum]
    exact axis_two h₂
  change u^2 * |g x * (f.σ p * D db J x * f.mass p z z + ∑ i, r i)| ≤ _
  rw [abs_mul, mul_left_comm]
  refine (mul_le_mul_of_nonneg_right d.bound.lapse
    (mul_nonneg (sq_nonneg _) (abs_nonneg _))).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (abs_add_le _ _) (sq_nonneg _)) hB).trans ?_
  rw [mul_add (u^2)]
  refine (mul_le_mul_of_nonneg_left (add_le_add h₁ h₃) hB).trans_eq ?_
  unfold spacingCost μ
  ring

theorem TransportData.qWork_at (d : TransportData q t d₀ g cut ν x m ε P A B K)
    (weight : w ∈ Set.Ioc 0 1)
    (α : Word) (N : ℕ) (hα : 0 < α.length) (hN : α.length ≤ N) :
    let G := PressureEnergy.Solution.graph q cut ν
    let F := affineClock t d₀ g
    let p := F x
    let f := G.fields
    let W := entranceWordColumn q t d₀ g α
    let a := lowerClockSlope t g x
    let u := w ^ power α
    let S := plainSize q F ε N w x
    (∀ i : Axis, PressureEnergy.axis (f.U p) i.succ ≤ 7/4) →
    |f.m p| * PressureEnergy.bound (f.U p) (f.K p) (f.Λ p) ≤ 1/2 →
    u^2 * |qWork G W p a (g x)| ≤ qWorkCost A P B * ε * S^2 +
      qLoadCost A P * S * totalLoad G W p (g x) u := by
  intro G F p f W a u S hs hm
  let E := qInput G W p
  let Z := G.Z W p
  let J := f.J p
  have hJ : 0 ≤ J := d.weight.le.trans d.spacing
  have hP := zero_le_one.trans d.coeff.one
  have hA : ‖f.A p‖ ≤ A := d.metric
  have hA₀ := (norm_nonneg (f.A p)).trans hA
  have hu : 0 ≤ u := (Real.rpow_pos_of_pos weight.1 _).le
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hZ₀ : 0 ≤ zCost P := by unfold zCost yCost; positivity
  obtain ⟨hw,hz,hZ⟩ := plain_column q t d₀ g cut ν x α N d.positive.le d.small weight.1
    d.tm d.inv d.coeff hα hN hJ d.upper
  have hQ := qInput_weighted G W p hu d.bound.lapse d.positive.le hP hS hz
    (qInput_norm G W p hw d.coeff.C d.coeff.D (sigma_le d.small d.coeff))
  have hW : |lowerWork G W p a E| ≤ 8 * A * ‖Z‖ * ‖E‖ :=
    (lowerWork_norm G W p a E d.frame.state hs d.slope hm).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hA (by norm_num)) (norm_nonneg _)) (norm_nonneg _))
  change u^2 * |g x * (J * lowerWork G W p a E)| ≤ _
  rw [abs_mul, abs_mul J, abs_of_nonneg hJ]
  calc
    _ ≤ u^2 * (|g x| * (J * (8 * A * ‖Z‖ * ‖E‖))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hW hJ) (abs_nonneg _)) (sq_nonneg _)
    _ = 8 * A * weightedNorm J u Z * (|g x| * weightedNorm J u E) := by
      unfold weightedNorm
      linear_combination -8 * A * u^2 * |g x| * ‖Z‖ * ‖E‖ * Real.sq_sqrt hJ
    _ ≤ 8 * A * (zCost P * S) * (P * totalLoad G W p (g x) u + B * qInputCost P * ε * S) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hZ (by positivity)) hQ
        (mul_nonneg (abs_nonneg _) (weightedNorm_nonneg hu _)) (by positivity)
    _ = _ := by unfold qWorkCost qLoadCost; ring

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.TransportData.regularJ_at
#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.TransportData.spacing_at
#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.TransportData.qWork_at
