import MHDFourCusp.TiltedJointCellGeometry
import MHDFourCusp.EntranceCell
import MHDFourCusp.PressureLabelSlope

/-!
# The two entrance inequalities for a cubic contact

The time change preserves normal derivatives, not just the label.  The
quadratic floor comes from the pressure trace, whereas the strict
curvature estimate comes from the longitudinal bending of the incoming
cell.  Both statements concern the original physical entrance.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp Set Filter Topology
open PressureEnergy (Box event Space)
open PressureRows (Axis dy db D HasD)
open Divergence (dt)
open MHDFourCusp.Terminal (lower)
open MHDFourCusp.Terminal.EntranceCell (PressureTrace)
open MHDFourCusp.Terminal.EntranceCell.Compression (ReadyFace)
open scoped ContDiff

variable {k : Cut} {B : Box} {i : Family} {δ d T ε K R A : ℝ}

/-- The normal differential of the clock is the identity in a germ,
so the second normal word needs no lapse or time-derivative error. -/
theorem Germs.normal_curvature {x : Point} (h : k.Germs x) (hb : k.t db = 0) :
    jet [some 0,some 0] (k.q.J ∘ k.F) x = Hierarchy.curvature k.q (k.F x) := by
  have hf : ∀ᶠ y in 𝓝 x, HasD y db k.F db := by
    have hg : ContDiffAt ℝ 1 k.g x := h.lapse.of_le (by simp)
    filter_upwards [hg.eventually (by simp),h.normal] with y hy hz
    simpa only [F,affineClock,hz,mul_zero,zero_smul,add_zero] using
      (PressureRows.clockChange_side k.t dt k.g y db (hy.differentiableAt le_rfl) hb).add
        (HasD.const y db k.d₀)
  have hj : ContDiffAt ℝ 2 k.q.J (k.F x) :=
    (step_smooth h.smooth.graph normalIndex).of_le (by decide)
  have he : D db (k.q.J ∘ k.F) =ᶠ[𝓝 x] D db k.q.J ∘ k.F := by
    filter_upwards [hf,hf.self_of_nhds.diff.continuousAt.tendsto.eventually
      (hj.eventually (by simp))] with y hy hs
    exact ((HasD.eval (hs.differentiableAt (by decide)) db).comp hy).value
  change D db (D db (k.q.J ∘ k.F)) x = D db (D db k.q.J) (k.F x)
  exact (DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) db).trans
    ((HasD.mixed hj db db).comp hf.self_of_nhds).value

theorem canonical_entry_point (hb : k.t db = 0) (hy : ∀ j : Axis, k.t (dy j) = 0)
    (ho : k.d₀ = B.start • dt) (z : Space) : k.F (event 0 z) = event B.start z := by
  have hz : (∑ j : Fin 3, z j • (Pi.single j 1 : Space)) = z := by
    funext l
    simp [Finset.sum_apply,Pi.single_apply,mul_ite]
  have ht (j : Fin 3) : k.t (Cartesian.e (some j)) = 0 := by
    cases j using Fin.cases with
    | zero => exact hb
    | succ j => exact hy j
  have zero : k.t (event 0 z) = 0 := by
    rw [event,zero_smul,zero_add,← hz,map_sum,map_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [map_smul,Cartesian.spatial_single,map_smul,ht,smul_zero]
  rw [F,affineClock,PressureRows.clockChange,zero,zero_mul,zero_smul,add_zero,ho]
  change (0:ℝ) • dt + Cartesian.spatial 2 z + B.start • dt = B.start • dt + Cartesian.spatial 2 z
  rw [zero_smul,zero_add,add_comm]

/-- The strict inequality is needed only on the shrinking cell. -/
theorem canonical_entry_on_cell (hr : 0 < δ) (hT : 0 ≤ T)
    (hb : k.t db = 0) (hy : ∀ j : Axis, k.t (dy j) = 0) (ho : k.d₀ = B.start • dt)
    (hg : ∀ z : Cell (entryBox hr hT), k.Germs (event 0 z))
    (floor : ∀ z ∈ CartesianEnergy.cell δ, d*(z 0)^2 ≤ k.q.J (event B.start z))
    (curve : ∀ z ∈ CartesianEnergy.cell δ, ε^5 < Hierarchy.curvature k.q (event B.start z)) :
    (∀ z : Cell (entryBox hr hT), d*(z.val 0)^2 ≤ k.q.J (k.F (event 0 z))) ∧
    ∀ z : Cell (entryBox hr hT), ε^5 < jet [some 0,some 0] (k.q.J ∘ k.F) (event 0 z) := by
  constructor
  · intro z
    rw [canonical_entry_point hb hy ho]
    exact floor z z.property
  · intro z
    rw [(hg z).normal_curvature hb,canonical_entry_point hb hy ho]
    exact curve z z.property

/-- Restrict the original pressure face without reducing its floor
constant or its longitudinal curvature. -/
theorem canonical_entry_curvature (hr : 0 < δ) (hT : 0 ≤ T) (hw : δ ≤ d)
    (hb : k.t db = 0) (hy : ∀ j : Axis, k.t (dy j) = 0) (ho : k.d₀ = B.start • dt)
    (ready : ReadyFace i B k.q d ε K) (tr : PressureTrace i B k.q ε R A)
    (hg : ∀ z : Cell (entryBox hr hT), k.Germs (event 0 z))
    (curve : ∀ z ∈ Icc B.lo B.hi, ε^5 < Hierarchy.curvature k.q (event B.start z)) :
    (∀ z : Cell (entryBox hr hT), lower i*(z.val 0)^2 ≤ k.q.J (k.F (event 0 z))) ∧
    ∀ z : Cell (entryBox hr hT), ε^5 < jet [some 0,some 0] (k.q.J ∘ k.F) (event 0 z) := by
  have sub : CartesianEnergy.cell δ ⊆ Icc B.lo B.hi := by
    rw [ready.left,ready.right]
    exact CartesianEnergy.cells hw
  exact canonical_entry_on_cell hr hT hb hy ho hg (fun z hz => tr.floor z (sub hz))
    (fun z hz => curve z (sub hz))

end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut

namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Cusp.FullBoundary Set Filter Topology
open MHD MHD.Pressure MHD.PressureWord
open MHD.PressureEnergy (Box event)
open MHD.CartesianEnergy (perturbedProblem)
open MHD.Linearized (timingData)

variable {i : Family} {ε R ρ δ L κ M K H A G Y Z σ : ℝ} {q n₀ : ℕ}
  {B b : Box} {f g : PressureRows.Chart}

/-- No agreement of second derivatives is needed as an extra
hypothesis: agreement of the given pressure state germs suffices. -/
theorem MatchesFace.curvature (h : MatchesFace B f b g)
    (hc : ∀ z ∈ Icc B.lo B.hi, σ ≤ Hierarchy.curvature f (event B.start z)) :
    ∀ z ∈ Icc b.lo b.hi, σ ≤ Hierarchy.curvature g (event b.start z) := by
  rw [h.time,h.cell]
  intro z hz
  have eq : g.J =ᶠ[𝓝 (event B.start z)] f.J :=
    (h.state_germ z hz).mono fun _ he => congrArg (fun v : Q => v.2.1.1) he
  change σ ≤ jet [normalIndex,normalIndex] g.J (event B.start z)
  rw [(jet_congr eq [normalIndex,normalIndex]).eq_of_nhds]
  exact hc z hz

theorem incoming_curvature_margin :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i : Family, ε^5 < (timingData i).curvature/2 := by
  apply eventually_all.mpr
  intro i
  apply eventually_nhdsWithin_of_eventually_nhds
  exact (show ContinuousAt (fun x : ℝ => x^5) 0 by fun_prop).eventually_lt
    continuousAt_const (by simpa using half_pos (timingData i).curvature_pos)

variable {U : PlaneRays.Profile} {τ a x : Family → ℝ}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i}

/-- The fixed incoming solution already supplies the curvature bound,
including for a chart matched at the entrance of the tilted extension. -/
theorem Incoming.matched_curvature
    (h : Incoming q ρ δ L κ M K H A G Y Z n₀ B u w)
    (m : MatchesFace B (chart u w ρ) b g) (he : ε^5 < (timingData i).curvature/2) :
    ∀ z ∈ Icc b.lo b.hi, ε^5 < Hierarchy.curvature g (event b.start z) :=
  fun z hz => he.trans_le (m.curvature (h.curvature B.start (left_mem_Icc.mpr B.time)) z hz)

end MHDFourCusp.Terminal.EntranceCell
end

#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.canonical_entry_curvature
#print axioms MHDFourCusp.Terminal.EntranceCell.Incoming.matched_curvature
