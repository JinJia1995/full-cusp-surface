import MHDFourCusp.EntranceCenter

/-!
# The graphs of the points of strongest compression

All functions here are constant in the unused label coordinate. Their
restrictions to label zero therefore give smooth functions of time
and the two periodic variables.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Linearized MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (weighted jetAt Selection)
open MHD.CartesianEnergy (Arrival perturbedProblem openRoof clock spaceJet Word)
open RegularCost (lowered)
open scoped ContDiff

variable {ε D r R ρ L F ζ s b : ℝ} {N q p P : ℕ} {C τ a x : Family → ℝ} {T : ℝ → ℝ}
  {U : PlaneRays.Profile} {i : Family} {d : Development (planeProblem ε)}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i} {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}

open MHD.PressureRows (pressureX forward db label)
variable {y : Y 2} {l : ℝ}


def ridge (f : PressureRows.Chart) (ρ : ℝ) (z : Space 2) :=
  Classical.epsilon (Peak f ρ (time 2 z) (FullAtlas.transverse z))

def centerMap (f : PressureRows.Chart) (ρ : ℝ) (z : Space 2) :=
  z + (ridge f ρ z - label z) • db

def compression (f : PressureRows.Chart) (ρ : ℝ) := f.J ∘ centerMap f ρ
def centerX (f : PressureRows.Chart) (ρ : ℝ) := f.Φ ∘ centerMap f ρ

theorem center_event (f : PressureRows.Chart) (ρ s b : ℝ) (y : Y 2) :
    centerMap f ρ (event s b y) = event s (ridge f ρ (event s b y)) y := by
  rw [centerMap,PressureRows.label,long_event]
  unfold event db Divergence.dx
  module

namespace Reading
variable (h : FourEntrances N q ε D r R ρ L ζ F p P C T U τ a x d)
  (g : EntranceStrip N q ρ u d w t) (hg : PlaneGap ε 1 R ρ L U τ a x i w)
include h g hg

theorem chosen (hs : s ∈ interior (Times ε τ i)) (y : Y 2) :
    let f := actualChart u w ρ t
    Peak f ρ s y (ridge f ρ (event s 0 y)) := by
  simp only [ridge,time_event,transverse_event]
  exact Classical.epsilon_spec (h.peak_exists g hg hs y)

theorem chosen_periodic (hn : Narrow ε ρ L) (hs : s ∈ interior (Times ε τ i))
    (y : Y 2) (j : Fin 2) :
    let f := actualChart u w ρ t
    let z := event s 0 y
    let v := event s 0 (turn j y)
    ridge f ρ v = ridge f ρ z ∧ compression f ρ v = compression f ρ z ∧
      centerX f ρ v = centerX f ρ z := by
  intro f z v
  have hm := chosen h g hg hs y
  have hl := inner_label g.size.1 hm.1
  have he : ridge f ρ v = ridge f ρ z := (unique h g hg hn hs y).unique
    ((g.peak_periodic hs y j).mp (chosen h g hg hs _)) hm
  have hp := g.periodic hs hl y j
  refine ⟨he,?_⟩
  change f.J (centerMap f ρ v) = f.J (centerMap f ρ z) ∧
    f.Φ (centerMap f ρ v) = f.Φ (centerMap f ρ z)
  unfold v z at he ⊢
  rw [center_event,center_event,he]
  exact ⟨hp.2.2,hp.1⟩

theorem smooth (hn : Narrow ε ρ L) (hs : s ∈ interior (Times ε τ i)) (y : Y 2) :
    let f := actualChart u w ρ t
    let z := event s 0 y
    ContDiffAt ℝ ∞ (ridge f ρ) z ∧ ContDiffAt ℝ ∞ (compression f ρ) z ∧
      ContDiffAt ℝ ∞ (centerX f ρ) z := by
  intro f z
  let m := ridge f ρ z
  have hm : Peak f ρ s y m := chosen h g hg hs y
  have hl := inner_label g.size.1 hm.1
  have hf : ContDiffAt ℝ ∞ f.Φ (event s m y) := (g.at_level hs hl y).2.2.1
  have hv := (stationary h g hg hn hs hl y).mpr hm
  have hc := curvature h g hg hn hs hm
  have hx := (div_pos (timingData i).curvature_pos (by norm_num : (0:ℝ) < 32)).trans hc
  obtain ⟨a,ha,he,hp⟩ := implicit_label (smooth_first hf) hv hx.ne'
  have ht : ∀ᶠ v in 𝓝 z, time 2 v ∈ interior (Times ε τ i) :=
    (time 2).continuous.continuousAt (isOpen_interior.mem_nhds (by
      change time 2 (event s 0 y) ∈ _
      rw [time_event]
      exact hs))
  have hb : ∀ᶠ v in 𝓝 z, |a v| < ρ/2 :=
    ha.continuousAt.abs.eventually_lt continuousAt_const (by rw [he]; exact hl)
  have heq : ridge f ρ =ᶠ[𝓝 z] a := by
    filter_upwards [ht,hb,hp] with v hv' hb' hz'
    have hw := (stationary h g hg hn hv' hb' _).mp hz'
    exact (unique h g hg hn hv' _).unique
      (Classical.epsilon_spec (h.peak_exists g hg hv' _)) hw
  have hr : ContDiffAt ℝ ∞ (ridge f ρ) z := ha.congr_of_eventuallyEq heq
  have hmap : ContDiffAt ℝ ∞ (centerMap f ρ) z :=
    contDiffAt_id.add ((hr.sub label.contDiff.contDiffAt).smul contDiffAt_const)
  have hΦ : ContDiffAt ℝ ∞ f.Φ (centerMap f ρ z) := by
    unfold z
    rw [center_event]
    exact hf
  exact ⟨hr,(smooth_D hΦ).comp z hmap,hΦ.comp z hmap⟩

end Reading
end MHDFourCusp.Terminal
end
