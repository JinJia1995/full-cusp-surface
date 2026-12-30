import MHDFourCusp.GeneralEntrancePeriods

/-!
# Physical pressure charts of a classical development on the full incoming strip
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

open MHDFourCusp.Terminal (turn turn_event event_graph event_label locationLine)
open MHDFourCusp.Cauchy (shift)

variable {S : Set State} {g : Cauchy.Datum} {v₀ : Development (Cauchy.problem S g)}
    {E : Eigen} {X Y : Divergence.Point} {G : ℝ} {f : PressureRows.Chart}


theorem PhysicalInverse.smooth_pull (h : PhysicalInverse f z X Y G k) :
    ContDiffAt ℝ k f.graph Y ∧ ContDiffAt ℝ k f.U Y := by
  have gr : ContDiffAt ℝ k f.graph Y :=
    contDiffAt_id.add ((h.smooth.sub PressureRows.label.contDiff.contDiffAt).smul contDiffAt_const)
  have hu := h.solution
  rw [← h.left] at hu
  exact ⟨gr,hu.comp Y gr⟩

/-- All fields refer to a single development and the same plane reference. -/
structure Access (c : PlaneBounds) (i : Family) (b ε w r ρ B J t a x : ℝ)
    (d : Localization.Profile) (R : ℝ → ℝ) (U : Profile) (z : State)
    (v₀ : Development (Cauchy.problem S g)) (N k n : ℕ) : Prop where
  ready : Prepared c i b ε w r ρ B J t a x d R U z v₀.sol N k n
  second : 2 ≤ k
  accurate : Accurate B J ε ρ n
  physical : Slab.Physical v₀
  inside : Cylinder c.W ε t x ⊆ v₀.dom

/-- A regular open pressure chart in the physical solution on both sides
of the incoming time. The spacing is estimated in the new pressure label. -/
structure PhysicalChart (v₀ : Development (Cauchy.problem S g)) (f : PressureRows.Chart)
    (ε r ρ t W x C : ℝ) (z : State) (k : ℕ) : Prop where
  same : f.u = v₀.sol
  cost : 0 < C
  entry : t-ε^50 ∈ outerTimes t ε r
  positions : ∀ u ∈ outerTimes t ε r, ∀ l, |l| < ρ/2 → Cyclic f u l ∧
    ∀ θ, let Y := event u l θ
         let X := f.graph Y
         let M := ε*(t-u)+l^2
         X ∈ Cylinder W ε t x ∧ X ∈ v₀.dom ∧
         ContDiffAt ℝ k f.Φ Y ∧ ContDiffAt ℝ k f.U Y ∧
         f.InverseAt (f.e.ℓ z) X ∧ forward f.u f.e.ℓ (f.e.ℓ z) X = Y ∧
         f.e.ℓ (f.U Y-z) = l ∧ 0 < pressureX f.e.ℓ (jetAt f.u X) ∧
         f.J Y = (pressureX f.e.ℓ (jetAt f.u X))⁻¹ ∧
         M/C ≤ f.J Y ∧ f.J Y ≤ C*M ∧
         (∀ᶠ y in 𝓝 X, Divergence.SolvesAt f.u y ∧ Divergence.divB f.u y = 0)
  initial : ∀ l, |l| < ρ/2 → ∀ θ, let Y := event (t-ε^50) l θ
      (ε^51+l^2)/C ≤ f.J Y ∧ f.J Y ≤ C*(ε^51+l^2)

variable (h : Access c i b ε w r ρ B J t a x d R U z v₀ N k n)
include h

theorem Access.chart (signed : E.ℓ = Pressure.row (ε*gauge i b)) :
    PhysicalChart v₀ (sectionChart i b ε a r ρ d U z v₀.sol E) ε r ρ t c.W x (trueCost B J) z k := by
  let f := sectionChart i b ε a r ρ d U z v₀.sol E
  have rep : Repeats v₀.sol c.W ε t x := fun j X hX => v₀.shift j X (h.inside hX)
  refine ⟨rfl,mul_pos (by norm_num) h.ready.inlet.cost_pos,h.ready.entry,?_,
    fun _ hl θ => h.ready.first_spacing h.second h.accurate hl θ E signed⟩
  intro u hu l hl
  refine ⟨h.ready.periodic h.second rep hu hl E signed,?_⟩
  intro θ Y X M
  have hx : X ∈ Cylinder c.W ε t x := h.ready.member h.second hu hl θ E signed
  have dom := h.inside hx
  have inv := h.ready.inverse h.second hu hl θ E signed
  have actual := h.ready.actual_spacing h.second h.accurate hu hl θ E signed
  have eq : f.graph Y = _ := inv.left
  have hf : forward f.u f.e.ℓ (f.e.ℓ z) X = Y :=
    (congrArg (forward f.u f.e.ℓ (f.e.ℓ z)) eq).trans inv.right
  refine ⟨hx,dom,inv.smooth,inv.smooth_pull.2,?_,hf,?_,?_,?_,actual.1,actual.2,?_⟩
  · dsimp only [X]
    rw [eq]
    exact inv.atPoint
  · change f.e.ℓ (f.u X-z) = _
    rw [map_sub,← PressureRows.forward_label,hf]
    exact long_event _ _ _
  · dsimp only [X]
    rw [eq]
    exact inv.positive
  · dsimp only [X]
    rw [eq]
    exact inv.spacing
  · have pos : 0 < time 2 X := hx.1
    filter_upwards [v₀.nhds_of_pos dom pos,
      continuousAt_const.eventually_lt (time 2).continuous.continuousAt pos] with y hy ht
    have ok := (h.physical y hy).2 ht
    exact ⟨ok.2.1,ok.2.2.1⟩

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.PhysicalInverse.smooth_pull
#print axioms MHDFourCusp.MHD.General.Access.chart
