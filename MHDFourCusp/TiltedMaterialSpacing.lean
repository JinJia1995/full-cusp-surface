import MHDFourCusp.TiltedMaterialBackground

/-!
# Spatial derivatives of the spacing in the longitudinal part

Both spatial gradients are gradients on the pulled cut. Combining the
square root of J from the gradient with the lower spatial loss restores
one full factor of J for the pairing.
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

def spacingWork (G : Graph) (W : Point → Col) (t : Point →L[ℝ] ℝ)
    (d₀ : Point) (g : Point → ℝ) (x : Point) : ℝ :=
  let F := affineClock t d₀ g
  let p := F x
  let f := G.fields
  let z := G.Z W p
  let J := f.J ∘ F
  g x * (f.σ p * D db J x * f.mass p z z + ∑ i, D (dy i) J x * f.AD i p z z)

def spacingCost (A P B : ℝ) := B * (P * B * (A + A*P) + 2 * (B * (A*P))) * (zCost P)^2

theorem compose_bound {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {C : F →L[ℝ] H} {D : E →L[ℝ] F} {A P : ℝ}
    (hA : ‖C‖ ≤ A) (hP : ‖D‖ ≤ P) : ‖C.comp D‖ ≤ A * P :=
  (C.opNorm_comp_le D).trans (mul_le_mul hA hP (norm_nonneg D) ((norm_nonneg C).trans hA))

theorem mass_bound {f : Fields} {p : Point} {A P : ℝ}
    (hA : ‖f.A p‖ ≤ A) (hP : ‖f.M p‖ ≤ P) (hm : |f.m p| ≤ 1) :
    ‖f.mass p‖ ≤ A + A * P := by
  unfold Fields.mass
  refine (norm_sub_le (f.A p) (f.m p • f.B p)).trans (add_le_add hA ?_)
  exact (scalar_le (E := LocalEnergy.Form State) hm (compose_bound hA hP)).trans_eq (one_mul _)

variable {q : Chart} {t : Point →L[ℝ] ℝ} {d₀ : Point} {g : Point → ℝ}
    {cut : ℝ → ℝ} {ν : ℝ} {x : Point} {m ε P A B K : ℝ}

theorem TransportData.spacing_bound (d : TransportData q t d₀ g cut ν x m ε P A B K)
    (α : Word) (N : ℕ) (hα : 0 < α.length) (hN : α.length ≤ N) :
    let G := PressureEnergy.Solution.graph q cut ν
    let F := affineClock t d₀ g
    let p := F x
    let W := entranceWordColumn q t d₀ g α
    let u := m ^ power α
    let S := pulledScaledSize q F ε N m x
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
  have hu : 0 ≤ u := (Real.rpow_pos_of_pos d.weight _).le
  have hμ : 0 ≤ μ := zero_le_one.trans (spatialLoss_one d.weight (d.spacing.trans d.upper))
  have hj : 0 ≤ j := d.weight.le.trans d.spacing
  have hJ : Real.sqrt j ≤ μ * j := spatialLoss_sqrt d.weight d.spacing d.upper
  have hZ : weightedNorm j u z ≤ zCost P * S := (entrance_column q t d₀ g cut ν x α N
    d.positive.le d.small d.weight d.tm d.inv d.coeff hα hN hj d.upper).2.2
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

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
end
