import MHDFourCusp.GeneralPhysicalGeometry
import MHDFourCusp.GeneralEntranceGaugePatch

/-!
# One set of quantitative constants for compact families
-/
set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.Comparison
open Cusp Set Filter Topology MeasureTheory
open FullBoundary (Problem Development)
open FullCover (Angles)
open FullAtlas (event)
open PressureEnergy (Point Space)
open MHDFourCusp.Cauchy (SurfaceData Height TorusPeriodic)
open PressureWord.Top.Joint.Fiber (PencilBounds coreWidth coreWidth_pos)
open CartesianEnergy.Sobolev (H embed representative lift surface)
open scoped ContDiff
variable {S : Set State} {g : Cauchy.Datum} {v : Development (Cauchy.problem S g)}
    {d : PlaneBounds} {d₀ : Family → Localization.Profile} {β ε ρ l : ℝ}
    {τ x : Family → ℝ} {T Y : SurfaceData} {R : Height} {i j : Family}
    {φ : ℝ → State} {C : Set (PencilBounds × IncomingBounds)} {m N P : ℕ}
    {prior : Family → Family → Prop}
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1100

/-- Common numerical bounds for all four families, all centers in the
compact parameter set and every perturbation of each center. -/
structure UniformBounds (C : Set (PencilBounds × IncomingBounds)) (A : ℝ) : Prop where
  large : 1 ≤ A
  row : ∀ (i : Family) (β : ℝ), β ∈ fields → ‖Pressure.row (gauge i β)‖ ≤ A
  estimates : ∀ (i : Family) (b : PencilBounds) (c : IncomingBounds), (b,c) ∈ C →
    1/A ≤ coreWidth i b.k b.w.Δ/64 ∧ 1/A ≤ b.k/6 ∧ (b.w.B₀+2)/6 ≤ A ∧
    c.trace ≤ A ∧ c.ray ≤ A ∧ c.modulus ≤ A ∧ 1/A ≤ c.lower ∧
    c.upper ≤ A ∧ c.drift ≤ A

theorem pressure_row_bound :
    ∃ A : ℝ, ∀ (i : Family) (β : ℝ), β ∈ fields → ‖Pressure.row (gauge i β)‖ ≤ A := by
  letI : CompactSpace fields := isCompact_iff_compactSpace.mp isCompact_Icc
  have cont (i : Family) : Continuous (fun b : fields => Pressure.row (gauge i b)) := by
    have w : Continuous (fun b : fields => gauge i b) :=
      continuous_const.div (genuine_continuous (fun b : fields => b.property)
        continuous_subtype_val i) (fun b => genuine_ne i (background_oblique b.property))
    exact (w.inv₀ (fun b => gauge_ne i b.property)).smul continuous_const
  choose B hB using fun i => isCompact_univ.exists_bound_of_continuousOn (cont i).continuousOn
  obtain ⟨A,hA⟩ := (Set.finite_range B).bddAbove
  exact ⟨A,fun i β hβ => (hB i ⟨β,hβ⟩ (mem_univ _)).trans (hA (mem_range_self i))⟩

theorem uniform_bounds (finite : C.Finite) : ∃ A, UniformBounds C A := by
  obtain ⟨B,row⟩ := pressure_row_bound
  let cost := fun (x : Family × (PencilBounds × IncomingBounds)) =>
    let b := x.2.1
    let c := x.2.2
    max (1/(coreWidth x.1 b.k b.w.Δ/64)) (max (1/(b.k/6)) (max ((b.w.B₀+2)/6)
      (max c.trace (max c.ray (max c.modulus (max (1/c.lower) (max c.upper c.drift)))))))
  obtain ⟨D,paid⟩ := ((Set.finite_univ.prod finite).image cost).bddAbove
  let A := max 1 (max B D)
  have pos : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  have lower {x : ℝ} (hx : 0 < x) (fee : 1/x ≤ A) : 1/A ≤ x :=
    (div_le_iff₀ pos).mpr (((div_le_iff₀ hx).mp fee).trans_eq (mul_comm _ _))
  refine ⟨A,le_max_left _ _,fun i β hβ =>
    (row i β hβ).trans (le_max_of_le_right (le_max_left _ _)),?_⟩
  intro i b c hc
  have h : cost (i,b,c) ≤ A :=
    (paid (mem_image_of_mem cost (show (i,b,c) ∈ univ ×ˢ C from ⟨mem_univ _,hc⟩))).trans
      (le_max_of_le_right (le_max_right _ _))
  simp only [cost,max_le_iff] at h
  obtain ⟨width,curv,high,trace,ray,modulus,low,up,drift⟩ := h
  exact ⟨lower (div_pos (coreWidth_pos i b.curve b.w.hΔ) (by norm_num)) width,
    lower (div_pos b.curve (by norm_num)) curv,high,trace,ray,modulus,
    lower c.positive.2.2.2.1 low,up,drift⟩

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.pressure_row_bound
#print axioms MHDFourCusp.MHD.General.Comparison.uniform_bounds
