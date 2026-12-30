import MHDFourCusp.GeneralEntranceLocate

/-!
# The pressure inverse agrees with the unique physical position on a neighborhood
-/
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 9000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology
open PlaneRays (Background X α Profile)
open PlaneEquations (Point pulled amplitude)
open Regional (Attained)
open Interaction (spacing graph)
open scoped ContDiff
variable {c : PlaneBounds} {b ε ρ l B w t a x u y v : ℝ} {φ : ℝ → State}
    {R : ℝ → ℝ} {U : Profile} {d : Localization.Profile} {i : Family}
    {N : ℕ} {z : State} {vel : Family → ℝ}

variable {r J : ℝ}

variable {m : ℝ} {q : Point}

open Cusp FullBoundary FullAtlas Regional
open CartesianEnergy (clock)
open PressureRows (db)
open Divergence (Field)
open Comparison (NearFaces Cylinder)
open MHDFourCusp.Terminal (LevelMap)
variable {V : Field} {k n : ℕ} {θ : FullCover.Angles}

open PressureRows (pressureX jetAt)

open Cusp.Cartesian
open PressureRows (forward)
open MHDFourCusp.Terminal (graph_coordinates)

open PressureRows (Eigen)


def sectionChart (i : Family) (b ε a r ρ : ℝ) (d : Localization.Profile) (U : Profile)
    (z : State) (V : Field) (E : Eigen) : PressureRows.Chart :=
  ⟨V,locate i b ε a r ρ d U z V,E⟩

theorem level_forward (i : Family) (b ε a r : ℝ) (d : Localization.Profile) (U : Profile)
    (z : State) (V : Field) (E : Eigen) (signed : E.ℓ = Pressure.row (ε*gauge i b))
    (θ : FullCover.Angles) (u m : ℝ) :
    forward V E.ℓ (E.ℓ z) (surfacePoint i b ε a r d U z θ (u,m)) =
      event u (physicalLevel i b ε a r d U z V θ u m) θ := by
  unfold physicalLevel
  rw [forward,signed,map_sub,PressureRows.label]
  simp only [surfacePoint,long_event]
  unfold event db Divergence.dx
  module

theorem chart_move {E : Eigen} {φ ψ : Divergence.Scalar} {X : Divergence.Point}
    (h : (PressureRows.Chart.mk V φ E).InverseAt l X) (hv : ContinuousAt V X)
    (eq : ψ =ᶠ[𝓝 (forward V E.ℓ l X)] φ) :
    (PressureRows.Chart.mk V ψ E).InverseAt l X := by
  have hg := PressureRows.Chart.same_graph V E eq
  have ht : ContinuousAt (forward V E.ℓ l) X := by
    exact continuousAt_id.add ((((E.ℓ.continuous.continuousAt.comp hv).sub
      continuousAt_const).sub PressureRows.label.continuous.continuousAt).smul continuousAt_const)
  refine ⟨h.smooth.congr_of_eventuallyEq eq,?_,?_⟩
  · filter_upwards [ht.tendsto.eventually hg,h.left] with y hy h₁
    exact hy.trans h₁
  · filter_upwards [hg,h.right] with y hy h₁
    rw [hy]; exact h₁

variable (h : Prepared c i b ε w r ρ B J t a x d R U z V N k n)
include h

theorem Prepared.germ {ψ : Divergence.Scalar} (hu : u ∈ outerTimes t ε r)
    (hl : |l| < ρ/2) (θ : FullCover.Angles) (hc : ContinuousAt ψ (event u l θ))
    (hm : |m| < ρ) (he : ψ (event u l θ) = planePosition i b ε a r d U z (u,m))
    (E : Eigen) (signed : E.ℓ = Pressure.row (ε*gauge i b))
    (hp : ∀ᶠ X in 𝓝 (event u l θ),
      E.ℓ ((PressureRows.Chart.mk V ψ E).U X) = PressureRows.label X + E.ℓ z) :
    General.locate i b ε a r ρ d U z V =ᶠ[𝓝 (event u l θ)] ψ := by
  let f := planePosition i b ε a r d U z
  have ht : time 2 (event u l θ) = u := time_event _ _ _
  have hv : f (u,m) ∈ Ioo (f (u,-ρ)) (f (u,ρ)) := h.inner hu hm
  change ψ _ = f _ at he
  rw [← he] at hv
  have r₁ := h.ends hu (m := -ρ) (by simp [abs_of_pos h.width.1])
  have r₂ := h.ends hu (m := ρ) (by simp [abs_of_pos h.width.1])
  have at_time : Tendsto (time 2) (𝓝 (event u l θ)) (𝓝 u) :=
    by simpa only [ht] using (time 2).continuous.continuousAt.tendsto (x := event u l θ)
  have lo : ∀ᶠ X in 𝓝 (event u l θ), f (time 2 X,-ρ) < ψ X :=
    (r₁.tendsto.comp at_time).eventually_lt hc.tendsto hv.1
  have hi : ∀ᶠ X in 𝓝 (event u l θ), ψ X < f (time 2 X,ρ) :=
    hc.tendsto.eventually_lt (r₂.tendsto.comp at_time) hv.2
  have lab : ∀ᶠ X in 𝓝 (event u l θ), |PressureRows.label X| < ρ/2 :=
    PressureRows.label.continuous.abs.continuousAt.eventually_lt continuousAt_const
      (by rw [PressureRows.label,long_event]; exact hl)
  filter_upwards [at_time (isOpen_Ioo.mem_nhds hu),lo,hi,lab,hp] with X hX h₁ h₂ h₃ h₄
  have eq := h.pin hX h₃.le (FullAtlas.transverse X) (y := ψ X) ⟨h₁.le,h₂.le⟩
    (by rw [graph_coordinates (PressureRows.Chart.mk V ψ E),← signed,map_sub]
        exact sub_eq_iff_eq_add.mpr h₄)
  rw [PressureRows.label,event_coordinates] at eq
  exact eq

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.level_forward
#print axioms MHDFourCusp.MHD.General.chart_move
#print axioms MHDFourCusp.MHD.General.Prepared.germ
