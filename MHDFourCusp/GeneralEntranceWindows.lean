import MHDFourCusp.GeneralArrivalPrecision

/-!
# Four actual physical windows around the plane tips
-/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 9000
noncomputable section
namespace MHDFourCusp.MHD.General.Comparison
open Cusp PressureEnergy Set Filter Topology MeasureTheory Regional RegularCost
open Divergence (Field SolvesAt)
open CartesianEnergy
open scoped ContDiff
variable {R G T : ℝ → ℝ} {θ β ε r D B m L s F c : ℝ} {n N p P q k : ℕ}
  {τ : Family → ℝ} {U : PlaneRays.Profile} {V W : Field} {g ξ : Space → State}
  {d : PlaneBounds} {φ : ℝ → State}
open Cusp.FullBoundary
open CartesianEnergy.FiniteLimit (lowerDomain along finite_sub)
open PressureWord (step)
open CartesianEnergy.Sobolev (H embed representative open_ball)
variable {ρ l A : ℝ} {t x : Family → ℝ} {S K : Set State}
variable {a : Family → ℝ} {d₀ : Family → Localization.Profile}
  {W₀ : PlaneRays.Profile} {i : Family} {z : Point}

/-- A vertical time interval over an entire plateau, with enough room
to take actual derivatives of both planes and the perturbed solution. -/
def Cylinder (W ε t x : ℝ) : Set Point :=
  {z | 0 < clock z ∧ clock z < t-ε^50/2 ∧ |axis z-x| ≤ W}

theorem cylinder_inside (plane : PlaneResult β φ ε ρ d d₀ t a x l R G U)
    (hz : z ∈ Cylinder d.W ε (t i) (x i)) : z ∈ lowerDomain G ε := by
  refine ⟨hz.1.le,?_⟩
  change clock z < G (axis z)-ε^50/2
  rw [plane.envelope.graph.plateau i _ hz.2.2]
  exact hz.2.1

theorem common_germ (plane : PlaneResult β φ ε ρ d d₀ t a x l R G U)
    (ref : General.Reference N n β φ ε B L d t G T W₀)
    (hz : z ∈ Cylinder d.W ε (t i) (x i)) : planeLift U =ᶠ[𝓝 z] planeLift W₀ := by
  have pos := half_pos (pow_pos ref.amplitude.1 50)
  have left : PlaneFlow.Below R (planeProj z) :=
    ⟨hz.1.le,(hz.2.1.trans (sub_lt_self _ pos)).trans_le ((plane.actual.face i).wall _ hz.2.2)⟩
  have right := ref.present (planeProj z) (below_closed (cylinder_inside plane hz))
  have stay : ∀ᶠ y in 𝓝 (planeProj z), y.1 < T y.2 :=
    continuousAt_fst.eventually_lt
      ((slope_continuous ref.regular.1).comp continuous_snd).continuousAt right.2
  have up := plane.actual.background.open_below left hz.1
  have coincide : U =ᶠ[𝓝 (planeProj z)] W₀ := by
    filter_upwards [up,stay] with v hv hs
    exact plane.actual.background.agree_of_physical ref.regular.1 ref.regular.2.2.2.1 hv
      ⟨hv.1,hs⟩ (fun y _ => (plane.actual.patch.2.2.1 y).trans (ref.regular.2.2.1 y).symm)
  exact coincide.comp_tendsto (planeProj.continuous.tendsto z)

def NearFaces (k q : ℕ) (ε W : ℝ) (t x : Family → ℝ) (U : PlaneRays.Profile) (V : Field) :=
  ∀ i, ∀ z ∈ Cylinder W ε (t i) (x i), ContDiffAt ℝ k V z ∧
    ∀ α : PressureWord.Word, α.length ≤ k → ‖PressureWord.jet α (V-planeLift U) z‖ ≤ ε^q

theorem near_faces (plane : PlaneResult β φ ε ρ d d₀ t a x l R G U)
    (ref : General.Reference N n β φ ε B L d t G T W₀)
    (close : MixedClose k q ε G W₀ V)
    (sm : ∀ z ∈ lowerDomain G ε, 0 < clock z → ContDiffAt ℝ k V z) :
    NearFaces k q ε d.W t x U V := by
  intro i z hz
  have live := cylinder_inside plane hz
  refine ⟨sm _ live hz.1,?_⟩
  intro α len
  have eq : V-planeLift U =ᶠ[𝓝 z] V-planeLift W₀ :=
    (Filter.EventuallyEq.rfl : V =ᶠ[𝓝 z] V).sub (common_germ plane ref hz)
  rw [(PressureWord.jet_congr eq α).eq_of_nhds]
  exact close _ live hz.1 α len

/-- The entry time has an open time margin on each side, even if the
limiting times of two different families coincide. -/
theorem entry_times (plane : PlaneResult β φ ε ρ d d₀ t a x l R G U)
    (he : 0 < ε) (hl : ε^50 < l) {y : ℝ} (hy : |y-x i| ≤ d.W)
    (v : FullCover.Angles) :
    ∀ᶠ s in 𝓝 (t i-ε^50), FullAtlas.event s y v ∈ Cylinder d.W ε (t i) (x i) := by
  have open₁ := sub_pos.mpr (hl.trans_le (plane.envelope.minimum.1 i))
  have open₂ := sub_lt_sub_left (half_lt_self (pow_pos he 50)) (t i)
  filter_upwards [Ioo_mem_nhds open₁ open₂] with s hs
  change 0 < Cartesian.time 2 _ ∧ Cartesian.time 2 _ < t i-ε^50/2 ∧
    |Cartesian.longitudinal 2 _-x i| ≤ d.W
  simp only [FullAtlas.time_event,FullAtlas.long_event]
  exact ⟨hs.1,hs.2,hy⟩

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.cylinder_inside
#print axioms MHDFourCusp.MHD.General.Comparison.common_germ
#print axioms MHDFourCusp.MHD.General.Comparison.near_faces
#print axioms MHDFourCusp.MHD.General.Comparison.entry_times
