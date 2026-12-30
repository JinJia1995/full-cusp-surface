import MHDFourCusp.EntranceInterval
import MHDFourCusp.PressureGerm

/-!
# One smooth pressure inverse on the open entrance strip

At a given point the local inverse has its value strictly between
the two ends of the physical interval. The same is true in a full
space-time neighborhood. Uniqueness on the interval then identifies
it there with the single function selected by the old label.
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

theorem graph_coordinates (g : PressureRows.Chart) (z : Space 2) :
    event (time 2 z) (g.Φ z) (FullAtlas.transverse z) = g.graph z := by
  rw [PressureRows.Chart.graph]
  conv_rhs => lhs; rw [← event_coordinates z]
  unfold event PressureRows.label db Divergence.dx
  module

def actualChart (u : Development (perturbedProblem ε ξ))
    (w : Reference ε 1 R U τ a x i) (ρ : ℝ)
    (t : Selection i (w.ch.state (τ i,a i)) (denom i ε)) : PressureRows.Chart :=
  ⟨u.sol,actualPosition u w ρ,t.e⟩

namespace EntranceStrip

variable (g : EntranceStrip N q ρ u d w t)
include g

theorem germ {φ : Divergence.Scalar} (hs : s ∈ interior (Times ε τ i))
    (hl : |l| < ρ/2) (y : Y 2) (hc : ContinuousAt φ (event s l y))
    (hb : |b| < ρ) (he : φ (event s l y) = w.Φ (s,b))
    (hp : ∀ᶠ z in 𝓝 (event s l y),
      t.e.ℓ ((PressureRows.Chart.mk u.sol φ t.e).U z) = PressureRows.label z + w.origin) :
    actualPosition u w ρ =ᶠ[𝓝 (event s l y)] φ := by
  have hs' : s ∈ Times ε τ i := interior_subset hs
  have ht : time 2 (event s l y) = s := time_event _ _ _
  have hv := g.interior_position hs' hb
  rw [← he] at hv
  have r₁ := g.ends_cont hs' (b := -ρ) (by simp [abs_of_pos g.size.1])
  have r₂ := g.ends_cont hs' (b := ρ) (by simp [abs_of_pos g.size.1])
  have at_time : Tendsto (time 2) (𝓝 (event s l y)) (𝓝 s) :=
    by simpa only [ht] using (time 2).continuous.continuousAt.tendsto (x := event s l y)
  have lo : ∀ᶠ z in 𝓝 (event s l y), w.Φ (time 2 z,-ρ) < φ z :=
    (r₁.tendsto.comp at_time).eventually_lt hc.tendsto hv.1
  have hi : ∀ᶠ z in 𝓝 (event s l y), φ z < w.Φ (time 2 z,ρ) :=
    hc.tendsto.eventually_lt (r₂.tendsto.comp at_time) hv.2
  have lab : ∀ᶠ z in 𝓝 (event s l y), |PressureRows.label z| < ρ/2 :=
    PressureRows.label.continuous.abs.continuousAt.eventually_lt continuousAt_const
      (by rw [PressureRows.label,long_event]; exact hl)
  filter_upwards [at_time (mem_interior_iff_mem_nhds.mp hs),lo,hi,lab,hp] with z hz h₁ h₂ h₃ h₄
  have eq := g.pin hz h₃.le (FullAtlas.transverse z) ⟨h₁.le,h₂.le⟩
    (by rw [graph_coordinates (PressureRows.Chart.mk u.sol φ t.e)]; exact h₄)
  rw [PressureRows.label,event_coordinates] at eq
  exact eq

theorem at_level (hs : s ∈ interior (Times ε τ i)) (hl : |l| < ρ/2) (y : Y 2) :
    let a := oldLabel u w ρ s l y
    let f := actualChart u w ρ t
    f.WithGap w.origin (w.base (s,a) y) t.δ ∧
    forward u.sol t.e.ℓ w.origin (w.base (s,a) y) = event s l y ∧
    ContDiffAt ℝ ∞ f.Φ (event s l y) ∧
    w.J (s,a)/2 < f.J (event s l y) ∧ f.J (event s l y) < 2*w.J (s,a) := by
  let a := oldLabel u w ρ s l y
  have hs' : s ∈ Times ε τ i := interior_subset hs
  have hv := g.old hs' hl.le y
  have hw := g.points s hs' a hv.1.le y
  obtain ⟨φ,hφ,hc,h₁,h₂⟩ := hw.inverse
  have hx : pressureLevel u w s y a = l := hv.2.1
  rw [hx] at hc h₁ h₂
  have eq := level_eq u w t s a y
  rw [hx] at eq
  have hg : φ (event s l y) = w.Φ (s,a) := by
    rw [← eq]
    exact hφ.anchor.trans (long_event _ _ _)
  have hp : ∀ᶠ z in 𝓝 (event s l y),
      t.e.ℓ ((PressureRows.Chart.mk u.sol φ t.e).U z) = PressureRows.label z + w.origin := by
    rw [← eq]
    exact hφ.coordinate
  have heq := g.germ hs hl y hc.continuousAt hv.1 hg hp
  have hf : (actualChart u w ρ t).J (event s l y) = PressureRows.D db φ (event s l y) :=
    DFunLike.congr_fun (heq.fderiv_eq (𝕜 := ℝ)) db
  have hgap : (actualChart u w ρ t).WithGap w.origin (w.base (s,a) y) t.δ :=
    hφ.transport (by rw [eq]; exact heq)
  exact ⟨hgap,eq,hc.congr_of_eventuallyEq heq,h₁.trans_eq hf.symm,hf.trans_lt h₂⟩

end EntranceStrip
end MHDFourCusp.Terminal
end
