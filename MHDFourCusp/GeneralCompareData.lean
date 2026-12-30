import MHDFourCusp.GeneralCompareStability
import MHDFourCusp.RegularFromData

/-!
# Polynomial data smallness uniform over the general reference family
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
variable {N P k j n : ℕ} {β ε θ r B L c A C : ℝ} {K : Set State}
  {φ : ℝ → State} {d : PlaneBounds} {R G T : ℝ → ℝ} {τ : Family → ℝ}
  {U : PlaneRays.Profile} {V W : Field} {z : Point} {w : PlaneRays.Profile}
variable {p q : ℕ} {F : ℝ}

def Starts (β : ℝ) (φ : ℝ → State) (ε : ℝ) (V : Field) (ξ : Space → State) :=
  ∀ z, V (event 0 z) = General.data β φ ε (z 0) + ξ z

theorem Starts.initial_eq {ξ : Space → State} (hv : Starts β φ ε V ξ)
    (hu : Patch β φ ε T U) : initial (V-planeLift U) = ξ := by
  funext z
  have he : planeProj (event 0 z) = (0,z 0) := by
    change (clock _,CartesianEnergy.axis _) = _
    rw [clock_event,axis_event]
  rw [initial,Pi.sub_apply,hv,planeLift,Function.comp_apply,he,hu.2.2.1,
    add_sub_cancel_left]

def FromData (N q : ℕ) (ε F : ℝ) (p P : ℕ) (β : ℝ) (φ : ℝ → State) (G : ℝ → ℝ) (U : PlaneRays.Profile) :=
  ∀ {R θ V ξ}, Interior ε G R → ContDiff ℝ ∞ R → Attained N R θ V (planeLift U) →
    Starts β φ ε V ξ → SmallData N P ε ξ →
    (∀ s ∈ Icc 0 θ, IntegrableOn (squares R s (raw N (V-planeLift U))) cylinder ∧
      energy R s (raw N (V-planeLift U)) ≤ F*(ε^p)⁻¹*datumEnergy N ξ) ∧
    ∀ s ∈ Icc 0 θ, ∀ k, k+3 ≤ N → ∀ α : Word k, ∀ z,
      ‖spaceJet α (V-planeLift U) (push R (event s z))‖ ≤ ε^q/2

theorem from_data (h : Stability N q ε F p P G U) (hu : Patch β φ ε T U) :
    FromData N q ε F p P β φ G U := by
  intro R θ V ξ hi hr b hv small
  have he := hv.initial_eq hu
  rw [← he] at small
  have hw := h hi hr b small.1 small.2
  exact ⟨fun s hs => ⟨hw.integral s hs,by rw [← he]; exact hw.bound s hs⟩,hw.small⟩


theorem FromData.raise (e : FromData N q ε F p P β φ G U)
    (he : 0 < ε) (hu : ε ≤ 1) : FromData N q ε F p (P+1) β φ G U := by
  intro R θ V ξ hr hR a v sm
  exact e hr hR a v ⟨sm.1,sm.2.trans (pow_le_pow_of_le_one he.le hu (by omega))⟩

theorem uniform_data (hN : 6 ≤ N) (hq : 2 ≤ q) (d : PlaneBounds)
    (hB : 0 < B) (hL : 0 < L) :
    ∃ (F : ℝ) (p P : ℕ), 0 < F ∧ 0 < P ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ {β φ n τ G T U}, β ∈ fields → (∀ y, G y ≤ d.L/ε) →
        General.Reference N n β φ ε B L d τ G T U → FromData N q ε F p P β φ G U := by
  obtain ⟨A,l,k,ha,h⟩ := uniform_stability hN hq d hB hL
  refine ⟨A,l,k+1,ha,Nat.succ_pos _,?_⟩
  filter_upwards [h] with ε h β φ n τ G T U hβ hG g
  exact FromData.raise (from_data (h hβ hG g) g.regular) g.amplitude.1 g.amplitude.2.le

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.Starts.initial_eq
#print axioms MHDFourCusp.MHD.General.Comparison.from_data
#print axioms MHDFourCusp.MHD.General.Comparison.FromData.raise
#print axioms MHDFourCusp.MHD.General.Comparison.uniform_data
