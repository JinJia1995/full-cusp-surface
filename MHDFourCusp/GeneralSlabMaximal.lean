import MHDFourCusp.GeneralSlabGlue
import MHDFourCusp.MaterialC1

/-!
# The uniform slab inside the actual greatest development

The state domain can be the small open ball itself or a larger
open positive-pressure region. The constraint propagates throughout
that domain even where the solution is only classical.
-/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8200
noncomputable section
namespace MHDFourCusp.MHD.General.Slab
open Cusp FullBoundary Set Filter Topology
open PressureEnergy (Point Space)
open Divergence (Field SolvesAt)
open CartesianEnergy (asDatum)
open Cartesian (spaceProj time)
open scoped ContDiff

variable {g : Cauchy.Datum} {W W₀ : Set State} {b r T σ C : ℝ} {m : ℕ} {u : Field}

/-- The propagation cone uses the values of the physical system at
the given point, independently of the enclosing state domain. -/
def enlarge (sub : W₀ ⊆ W) (v : Development (Cauchy.problem W₀ g)) :
    Development (Cauchy.problem W g) where
  dom := v.dom
  sol := v.sol
  nonneg := v.nonneg
  relative := v.relative
  initial := v.initial
  segment := v.segment
  periodic := v.periodic
  shift := v.shift
  safe := fun _ hx => sub (v.safe hx)
  trace := v.trace
  smooth := v.smooth
  solves := v.solves
  complete := v.complete

def Physical (d : Development (Cauchy.problem W g)) : Prop :=
  ∀ z ∈ d.dom, MaterialPath.physicalDiv d z = 0 ∧ (0 < time 2 z →
    ContDiffAt ℝ 1 d.sol z ∧ SolvesAt d.sol z ∧ Divergence.divB d.sol z = 0 ∧
    (∀ k, MHD.physical (d.sol z) (fderiv ℝ d.sol z Divergence.dt)
      (Divergence.spatial d.sol z) k = 0) ∧
    (∀ i : Fin 3, Divergence.D Divergence.dt (Divergence.field d.sol (mag i)) z +
      Divergence.fluxDiv d.sol i z = 0))

def Uniform (g : Cauchy.Datum) (b r T σ C : ℝ) (m : ℕ) : Prop :=
  ∀ W : Set State, IsOpen W → W ⊆ Ω → Metric.ball (background b) r ⊆ W →
  ∃ d : Development (Cauchy.problem W g),
    Greatest d ∧ d.dom = unionDom (Cauchy.problem W g) ∧ Physical d ∧
    Cauchy.under (fun _ _ => T) ⊆ d.dom ∧
    ∀ p ∈ Cauchy.under (fun _ _ => T), d.sol p ∈ Metric.ball (background b) r ∧
      d.sol p ∈ zone ∧ (0 < time 2 p → ContDiffAt ℝ ∞ d.sol p ∧
        ∀ α : PressureWord.Word, 1 ≤ α.length → α.length ≤ m →
          ‖PressureWord.jet α d.sol p‖ ≤ (σ⁻¹)^α.length*C)

theorem maximal (hood : Cauchy.Neighborhood (Metric.ball (background b) r))
    (good : Metric.ball (background b) r ⊆ zone)
    (div : ∀ x, Divergence.datumDiv (MaterialPath.datum g) x = 0)
    (hT : 0 < T)
    (h : Cauchy.Regular (Metric.ball (background b) r) g (fun _ _ => T) u)
    (fee : ∀ p ∈ Cauchy.under (fun _ _ => T), 0 < time 2 p →
        ContDiffAt ℝ ∞ u p ∧ ∀ α : PressureWord.Word, 1 ≤ α.length → α.length ≤ m →
          ‖PressureWord.jet α u p‖ ≤ (σ⁻¹)^α.length*C) :
    Uniform g b r T σ C m := by
  intro W hW hp sub
  let v := enlarge sub (h.development hood (Cauchy.Admissible.flat hT))
  obtain ⟨d,hg,dom,_⟩ := Cauchy.maximal hW hp v
  obtain ⟨incl,eq⟩ := hg v
  refine ⟨d,hg,dom,MaterialPath.physical_C1 d hp div,incl,?_⟩
  intro p hy
  have safe : d.sol p ∈ Metric.ball (background b) r := by rw [eq hy]; exact h.safe hy
  refine ⟨safe,good safe,?_⟩
  intro ht
  have germ : d.sol =ᶠ[𝓝 p] u :=
    eventually_of_mem (v.nhds_of_pos hy ht) (fun _ hz => eq hz)
  refine ⟨(fee p hy ht).1.congr_of_eventuallyEq germ,?_⟩
  intro α ha hn
  rw [(PressureWord.jet_congr germ α).eq_of_nhds]
  exact (fee p hy ht).2 α ha hn

end MHDFourCusp.MHD.General.Slab
end
#print axioms MHDFourCusp.MHD.General.Slab.maximal
