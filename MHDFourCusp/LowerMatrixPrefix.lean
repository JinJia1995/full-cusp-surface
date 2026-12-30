import MHDFourCusp.LowerMatrixCompression
import MHDFourCusp.LowerMatrixTransport
import MHDFourCusp.LowerMatrixSelection

/-!
# From physical first and second derivatives to the two pressure scales

We first estimate the transverse curvature from second derivatives
of the packed state. We then transport the normalized variables
from the initial face. Both arguments apply to any regular chart
on a longer prefix with the specified time length.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (Selection)
open MHD.CartesianEnergy (Arrival perturbedProblem)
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

variable {E D₁ : ℝ}

open MHD.PressureWord.LowerMatrix
variable {f : PressureRows.Chart} {v : ℝ → ℝ} {D₂ c : ℝ}


def Second (B : Box) (f : PressureRows.Chart) (C : ℝ) :=
  B.On (fun z => ∀ i j, ‖jet [i,j] (state f) z‖ ≤ C)

private def spacing : Q →L[ℝ] ℝ :=
  let r := ContinuousLinearMap.snd ℝ State (Normal.Geometry (Fin 2) × Normal.State (Fin 2) State)
  (ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.fst ℝ _ _).comp r)

theorem Second.curvature (h : Strip B f v) (hd : Second B f D₂) :
    B.On (fun z => ∀ i, transverseCurvature f i z ≤ D₂) := by
  intro s hs z hz j
  let y := PressureEnergy.event s z
  let w := jet [sideIndex j,sideIndex j] (state f) y
  have e : transverseCurvature f j y = w.2.1.1 :=
    jet_linear (h.smooth s hs z hz).packed spacing [sideIndex j,sideIndex j]
  refine e.le.trans ((le_abs_self _).trans ?_)
  rw [← Real.norm_eq_abs]
  exact (norm_fst_le _).trans ((norm_fst_le _).trans ((norm_snd_le w).trans
    (hd s hs z hz _ _)))

theorem LowRadius.geometry (hr : LowRadius i κ H) (he : 0 < ε) (hf : f.e = branch i ε)
    (ht : Tube B f v rest κ R D c) (hd : Second B f D₂) :
    Geometry B f D₂ (fraction i * ε) := by
  refine ⟨fun s hs z hz => hr.speed _ (ht.close s hs z hz),?_,
    fun s hs z hz => hr.scaled_sign he hf (ht.close s hs z hz),hd.curvature ht.toStrip⟩
  intro s hs z hz j
  have hv := ht.close s hs z hz
  dsimp only at hv
  rw [Prod.dist_eq,max_le_iff,dist_zero_right] at hv
  simpa only [Real.norm_eq_abs] using (norm_le_pi_norm _ j).trans (hv.2.trans hr.slope)

structure NormalFace (B : Box) (f : PressureRows.Chart) (ε R A : ℝ) : Prop where
  state_bound : ∀ z ∈ Icc B.lo B.hi,
    ‖normalized ε (state f (PressureEnergy.event B.start z))‖ ≤ R
  derivative : ∀ z ∈ Icc B.lo B.hi, ∀ j,
    ‖PressureWord.gradient (normalized ε ∘ state f) (PressureEnergy.event B.start z) j‖ ≤ A

theorem NormalFace.propagate (h : NormalFace B f ε R A) (ht : Tube B f v rest κ R D c)
    (hd : Second B f D₂) (he : 0 < ε) (hu : ε ≤ 1) (hD : 0 < D₂)
    (hs : 2 * max D D₂ * ε^49 ≤ 1) (hl : B.stop-B.start ≤ 2*ε^50) :
    Normalized B f (rangeSet κ (R+1)) (max D (A+1)) ε := by
  have hm := (hD.trans_le (le_max_right D _)).le
  have h₀ := transport ht.toStrip he hu hm hs hl []
    (fun s ht' z hz => (ht.derivative s ht' z hz none).trans (le_max_left _ _)) h.state_bound
  have h₁ (j : PressureWord.Index) := transport (A := A) ht.toStrip he hu hm hs hl [j]
    (fun s ht' z hz => (hd s ht' z hz j none).trans (le_max_right _ _))
    (fun z hz => h.derivative z hz j)
  intro s ht' z hz
  refine ⟨in_range (ht.close s ht' z hz) ((ht.bounded s ht' z hz).trans
      (le_add_of_nonneg_right zero_le_one)),⟨Metric.mem_closedBall.mpr ?_,ht.close s ht' z hz⟩,
    fun j => (h₁ j s ht' z hz).trans (le_max_right _ _)⟩
  rw [dist_zero_right]
  exact h₀ s ht' z hz

end MHDFourCusp.Terminal.EntranceCell
end
