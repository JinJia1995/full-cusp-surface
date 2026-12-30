import MHDFourCusp.TiltedMaterialCut

/-!
# The same clock bounds for the row and the transport

The derivative of the parameter triple controls the derivative of
every component of the tilt. The spatial derivatives of J are the
ones used in the time slots of the native equation.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 150000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
open Cusp Filter Topology
open PressureEnergy (Graph Coeff)
open PressureRows (Chart Axis D HasD dy db clockChange Eigen)
open Divergence (dt)
open Recovery.Product
open scoped ContDiff

def slopeCost (P G B : ℝ) := 2 * B + G * (P * B + 2 * (2 * B))
def geometryCost (P G B H : ℝ) := G + slopeCost P G B + H

theorem direction_derivative {c : Coeff} {a : Axis → ℝ} {g P G B : ℝ} {x : Point}
    (hσ : |c.σ| ≤ P) (hd : ∀ i, |c.d i| ≤ (7/4 : ℝ))
    (ha : ∑ i, |a i| ≤ (1/4 : ℝ)) (hg : |g| ≤ G)
    (f : Point → ℝ) (h : ∀ j, |step j f x| ≤ B) :
    |D (direction c a g) f x| ≤ slopeCost P G B := by
  have ht : |D dt f x| ≤ B := h none
  have hb : |D db f x| ≤ B := h normalIndex
  have hy (i : Axis) : |D (dy i) f x| ≤ B := h (sideIndex i)
  have hs : |∑ i, c.d i * D (dy i) f x| ≤ 2 * (2 * B) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (axis_two fun i => ?_)
    rw [abs_mul]
    exact mul_le_mul ((hd i).trans (by norm_num)) (hy i) (abs_nonneg _) (by norm_num)
  have h₀ : |c.σ * D db f x - ∑ i, c.d i * D (dy i) f x| ≤ P*B + 2*(2*B) := by
    refine (abs_sub _ _).trans (add_le_add ?_ hs)
    rw [abs_mul]
    exact mul_le_mul hσ hb (abs_nonneg _) ((abs_nonneg _).trans hσ)
  simp only [D,direction,map_add,map_smul,map_sub,map_sum,smul_eq_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul g]
  exact add_le_add (mul_le_mul (rho_small hd ha) ht (abs_nonneg _) (by norm_num))
    (mul_le_mul hg h₀ (abs_nonneg _) ((abs_nonneg _).trans hg))

theorem slope_derivative {θ : Point → Q × ℝ × (Axis → ℝ)} {x : Point} {B : ℝ}
    (hs : DifferentiableAt ℝ θ x) (hθ : ∀ j, ‖step j θ x‖ ≤ B) (i : Axis) (j : Index) :
    |step j (fun y => (θ y).2.2 i) x| ≤ B := by
  let L := (ContinuousLinearMap.proj i : (Axis → ℝ) →L[ℝ] ℝ).comp
    ((ContinuousLinearMap.snd ℝ ℝ (Axis → ℝ)).comp (ContinuousLinearMap.snd ℝ Q (ℝ × (Axis → ℝ))))
  have h := (HasD.eval hs (Cartesian.e j)).linear L
  let u := step j θ x
  have hi : ‖u.2.2 i‖ ≤ B :=
    (norm_le_pi_norm u.2.2 i).trans ((norm_snd_le u.2).trans ((norm_snd_le u).trans (hθ j)))
  change |D (Cartesian.e j) (fun y => L (θ y)) x| ≤ _
  rw [h.value,← Real.norm_eq_abs]
  exact hi

theorem cut_geometry {q : Chart} {t : Point →L[ℝ] ℝ} {d₀ : Point}
    {g : Point → ℝ} {x : Point} {ε P G B H : ℝ} (z : Point → Q)
    (he₁ : ε ≤ 1) (hc : SmallChange.Bounds q (affineClock t d₀ g x) ε P)
    (hd : ∀ i, |(c q (affineClock t d₀ g x)).d i| ≤ (7/4 : ℝ))
    (ha : ∑ i, |lowerClockSlope t g x i| ≤ (1/4 : ℝ)) (hg : |g x| ≤ G)
    (hH : 0 ≤ H) (hJ : ∀ j : Index, j ≠ none →
      |step j (q.J ∘ affineClock t d₀ g) x| ≤ H*Real.sqrt (q.J (affineClock t d₀ g x))) :
    let θ := fun y => (z y,g y,lowerClockSlope t g y)
    DifferentiableAt ℝ θ x → (∀ j, ‖step j θ x‖ ≤ B) →
    CutGeometry q t d₀ g x (geometryCost P G B H) := by
  intro θ hs hθ
  have hP := zero_le_one.trans hc.one
  have hB := (norm_nonneg _).trans (hθ none)
  have hG := (abs_nonneg _).trans hg
  have hD : 0 ≤ slopeCost P G B := by unfold slopeCost; positivity
  have hl : H ≤ geometryCost P G B H := le_add_of_nonneg_left (add_nonneg hG hD)
  have hw := mul_le_mul_of_nonneg_right hl (Real.sqrt_nonneg (q.J (affineClock t d₀ g x)))
  refine ⟨hg.trans ((le_add_of_nonneg_right hD).trans (le_add_of_nonneg_right hH)),
    ?_,(hJ normalIndex (by nofun)).trans hw,fun i => (hJ (sideIndex i) (by nofun)).trans hw⟩
  intro i
  exact (direction_derivative (sigma_le he₁ hc) hd ha hg (fun y => (θ y).2.2 i)
    (slope_derivative hs hθ i)).trans
      ((le_add_of_nonneg_left hG).trans (le_add_of_nonneg_right hH))

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
end
