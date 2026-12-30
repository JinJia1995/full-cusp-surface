import MHDFourCusp.EntranceCell
import MHDFourCusp.LowerMatrixEntrance
import MHDFourCusp.PressureCriterion

/-!
# A fixed regular collar on the four entrance strips

The pressure cutoff is one on the middle half of the label interval.
The lower spacing bound on the transition region is fixed before ε,
even though the central minimum is of order ε^51.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (Selection)
open MHD.CartesianEnergy (perturbedProblem)
open ClockVariation
open MHD.PressureEnergy (Box)
open MHD.PressureEnergy.Solution (Bounds)
open MHD.PressureWord.Top (Tube)
open MHD.PressureWord
open scoped ContDiff

variable {ε D r R ρ L F ζ δ κ : ℝ} {N q p₀ P : ℕ} {C τ a x : Family → ℝ} {T : ℝ → ℝ}
  {U : PlaneRays.Profile} {i : Family} {d : Development (planeProblem ε)}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i} {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}
  {M H K G A S Λ ν₀ Δ : ℝ} {B : Box}
open MHD.PressureWord.Hierarchy (energy augmented direct sliceSup damping)
open MHD.PressureWord.Closing (Constants)
open MHD.PressureEnergy (event)
open MHD.PressureWord.Top (μ)
variable {n n₀ : ℕ} {A₀ G₀ Y₀ Z₀ E I X Y Z O J S₀ : ℝ}


def collarFloor (i : Family) (δ : ℝ) := lower i * (δ/2)^2

theorem collarFloor_pos (i : Family) (hδ : 0 < δ) : 0 < collarFloor i δ :=
  mul_pos (lower_pos i) (pow_pos (half_pos hδ) _)

theorem off_center (hδ : 0 < δ) (hχ : B.χ = cutoff δ)
    (z : PressureEnergy.Space) (hz : B.weight z < 1 ∨ B.slope z ≠ 0) :
    δ/2 ≤ |z 0| := by
  by_contra! ht
  have hd : deriv B.χ (z 0) = 0 := by
    have h : B.χ =ᶠ[𝓝 (z 0)] fun _ => (1:ℝ) := by
      filter_upwards [continuousAt_id.abs.eventually_lt continuousAt_const ht] with s hs
      rw [hχ]
      exact cutoff_one hδ hs.le
    rw [h.deriv_eq,deriv_const]
  rcases hz with hw|hs
  · simp only [Box.weight,hχ,cutoff_one hδ ht.le,one_pow,lt_self_iff_false] at hw
  · exact hs (by simp only [Box.slope,hd,mul_zero])

def Edge (B : Box) (f : PressureRows.Chart) (δ : ℝ) (n : ℕ) (A : ℝ) :=
  ∀ s ∈ Icc B.start B.stop, ∀ z ∈ Icc B.lo B.hi, δ/2 ≤ |z 0| →
    ∀ α ∈ Hierarchy.positive n, ‖PressureWord.jet α (state f) (event s z)‖ ≤ A

theorem edge_of_slice {f : PressureRows.Chart}
    (h : ∀ s ∈ Icc B.start B.stop, Hierarchy.sliceBound B f n A s) (δ : ℝ) :
    Edge B f δ n A :=
  fun s hs z hz _ α hα => (h s hs α hα z hz).1

theorem entrance_width (hd : 0 < δ) (hf : Fits ε (τ i) δ B) : B.lo 0 < B.hi 0 := by
  rw [hf.left,hf.right]
  change -δ < δ
  linarith

theorem entrance_collar (h : FourEntrances N q ε D r R ρ L ζ F p₀ P C T U τ a x d)
    (g : EntranceStrip N q ρ u d w t) (hg : PlaneGap ε 1 R ρ L U τ a x i w)
    (hd : δ ≤ ρ/4) (hf : Fits ε (τ i) δ B) (hδ : 0 < δ)
    (hχ : B.χ = cutoff δ) (he : Edge B (chart u w ρ) δ n A) :
    Closing.Collar B (chart u w ρ) n (collarFloor i δ) A := by
  intro s hs z hz hw
  have hl := off_center hδ hχ z hw
  have hj := label_floor h g hg hd hf s hs z hz
  dsimp only at hj
  rw [LowerMatrix.label] at hj
  refine ⟨?_,he s hs z hz hl⟩
  have h₂ := pow_le_pow_left₀ (half_pos hδ).le hl 2
  rw [sq_abs] at h₂
  exact (mul_le_mul_of_nonneg_left h₂ (lower_pos i).le).trans hj

end MHDFourCusp.Terminal.EntranceCell
end
