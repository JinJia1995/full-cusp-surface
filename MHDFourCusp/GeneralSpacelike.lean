import MHDFourCusp.GeneralSlab
import MHDFourCusp.TiltedContactSpacelike

/-!
# One spacelike constant for the whole background interval

The three fluxes are paired with the same functional on spacetime.
The thermodynamic weights at the reference state are independent of
the longitudinal magnetic field. Compactness makes the radius common.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7300
noncomputable section
namespace MHDFourCusp.MHD.General
open Cusp FullBoundary Set Filter Topology
open MHDFourCusp.Cauchy (Height Admissible top)
open Divergence (dx)
open scoped ContDiff

def Spacelike (W : Set State) : Prop :=
  ∀ R : Height, Admissible R → ∀ z (u : State), u ∈ W →
    ∀ v : State, 1/128*‖v‖^2 ≤ metric u v v -
      ∑ j : Fin 3, fderiv ℝ (top R) z (dx j) * metric u (symbol j u v) v

theorem weight_background (b : ℝ) (l : Slot) : weight (background b) l = 1 := by
  rcases l with _ | j | k
  · norm_num [weight,gamma]
  · exact background_rho b
  · rfl

theorem spacelike_of_zone {W : Set State} (hz : W ⊆ zone)
    (hw : ∀ u ∈ W, ∀ l, 1/2 ≤ weight u l) : Spacelike W := by
  intro R h p u hu v
  have lo := CartesianEnergy.metric_lower (hw u hu) v
  have ok := (hz hu).1.1
  have hp := ConeSpeed.metric_nonneg ok v
  have price := h.flux p (fun j => metric u (symbol j u v) v)
    (show 0 ≤ 7/4*metric u v v by positivity)
    (fun j => (ConeSpeed.symbol_bound j ok v).trans
      (mul_le_mul_of_nonneg_right ((hz hu).2.1 j).le hp))
  linarith only [lo,(le_abs_self _).trans price]

theorem spacelike_radius :
    ∃ r₀ > (0:ℝ), ∀ r ∈ Ioc (0:ℝ) r₀, Slab.Safe r ∧ ∀ b ∈ fields,
      Cauchy.Neighborhood (Metric.ball (background b) r) ∧
      Spacelike (Metric.ball (background b) r) := by
  let V := {u : State | u ∈ zone ∧ ∀ l, 1/2 < weight u l}
  have op : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro u hu
    have costs : ∀ᶠ w in 𝓝 u, ∀ l, 1/2 < weight w l := by
      apply eventually_all.mpr
      intro l
      exact continuousAt_const.eventually_lt (weight_smooth hu.1.1.1 l).continuousAt (hu.2 l)
    exact Filter.inter_mem (zone_open.mem_nhds hu.1) costs
  have sub : background '' fields ⊆ V := by
    rintro _ ⟨b,hb,rfl⟩
    exact ⟨background_mem hb,fun l => by rw [weight_background]; norm_num⟩
  obtain ⟨r₀,hr₀,small⟩ := backgrounds_compact.exists_cthickening_subset_open op sub
  refine ⟨r₀,hr₀,?_⟩
  intro r hr
  have good (b) (hb : b ∈ fields) : Metric.closedBall (background b) r ⊆ V :=
    (Metric.closedBall_subset_closedBall hr.2).trans
      ((Metric.closedBall_subset_cthickening (mem_image_of_mem background hb) r₀).trans small)
  have safe : Slab.Safe r := fun b hb _ hu => (good b hb hu).1
  refine ⟨safe,?_⟩
  intro b hb
  exact ⟨(safe.cone hb).1,spacelike_of_zone (Metric.ball_subset_closedBall.trans (safe b hb))
    (fun _ hu l => ((good b hb (Metric.ball_subset_closedBall hu)).2 l).le)⟩

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.weight_background
#print axioms MHDFourCusp.MHD.General.spacelike_of_zone
#print axioms MHDFourCusp.MHD.General.spacelike_radius
