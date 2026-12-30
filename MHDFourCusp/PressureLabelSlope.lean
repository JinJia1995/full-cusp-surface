import MHDFourCusp.PressureRoot
import MHDFourCusp.PressureTopWeight

/-!
# The square-root bound on a pressure chart

Apply the segment estimate on each longitudinal fibre. Endpoints are
the two faces of the actual integration cell.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Hierarchy
open Cusp Set Filter Topology
open PressureRows (Chart)
open PressureEnergy (Box event)
open PressureEnergy.Solution (graph Bounds)
open PressureEnergy (line vec Space)
open scoped ContDiff
open Cusp.Equivalence (Compare)
open Top (Tube μ)

variable {q : Chart} {b : Box} {cut : ℝ → ℝ} {u : State} {r R D c₀ t : ℝ}
  {ν δ c L : ℝ} {N : ℕ} {α : Word} {x : Point} {K : Set Q} {M H : ℝ}

def slope (q : Chart) := step normalIndex q.J
def curvature (q : Chart) := step normalIndex (slope q)

/-- Only an upper bound on curvature is required for this estimate. -/
structure EndSigns (b : Box) (q : Chart) (B : ℝ) : Prop where
  pos : 0 < B
  upper : b.On (fun x => curvature q x ≤ B)
  left : ∀ t ∈ Icc b.start b.stop, ∀ z ∈ Icc b.lo b.hi, z 0 = b.lo 0 →
    slope q (event t z) ≤ 0
  right : ∀ t ∈ Icc b.start b.stop, ∀ z ∈ Icc b.lo b.hi, z 0 = b.hi 0 →
    0 ≤ slope q (event t z)

def translate (z : Space) (s : ℝ) : Space := z + s • (Pi.single 0 (1:ℝ) : Space)

theorem at_zero (z : Space) (s : ℝ) : translate z s 0 = z 0 + s := by
  simp [translate]

theorem translate_eq (t : ℝ) (z : Space) (s : ℝ) :
    event t (translate z s) = line (event t z) .a s := by
  simp only [translate,event,line,map_add,map_smul,Cartesian.spatial_single,vec,add_assoc]

theorem in_cell {z : Space} (hz : z ∈ Icc b.lo b.hi) {s : ℝ}
    (hs : s ∈ Icc (b.lo 0 - z 0) (b.hi 0 - z 0)) :
    translate z s ∈ Icc b.lo b.hi := by
  constructor
  · intro i
    by_cases hi : i = 0
    · rw [hi,at_zero]; linarith only [hs.1]
    · simpa [translate,Pi.single_apply,hi] using hz.1 i
  · intro i
    by_cases hi : i = 0
    · rw [hi,at_zero]; linarith only [hs.2]
    · simpa [translate,Pi.single_apply,hi] using hz.2 i

theorem on_line {f : Point → ℝ} {s : ℝ} (hf : DifferentiableAt ℝ f (line x .a s)) :
    HasDerivAt (fun y => f (line x .a y)) (step normalIndex f (line x .a s)) s := by
  have ht : HasDerivAt (line x .a) (vec .a) s := by
    simpa only [one_smul] using ((hasDerivAt_id' s).smul_const (vec .a)).const_add x
  exact hf.hasFDerivAt.comp_hasDerivAt s ht

theorem slope_bound (h : Tube b q cut u r R D c₀) {B : ℝ} (e : EndSigns b q B) :
    b.On (fun x => |Top.dJ q x .a| ≤ Real.sqrt (2 * B) * Real.sqrt (q.J x)) := by
  intro t ht z hz
  let x := event t z
  let l := b.lo 0 - z 0
  let p := b.hi 0 - z 0
  have hl : l ≤ 0 := sub_nonpos.mpr (hz.1 0)
  have hp : 0 ≤ p := sub_nonneg.mpr (hz.2 0)
  have hw := hl.trans hp
  have hs (s) (hs : s ∈ Icc l p) : Smooth q (line x .a s) := by
    rw [← translate_eq]
    exact h.smooth t ht _ (in_cell hz hs)
  have hj (s) (hs' : s ∈ Icc l p) : ContDiffAt ℝ ∞ q.J (line x .a s) :=
    step_smooth (hs s hs').graph normalIndex
  have hd := PressureAlgebra.label_gradient (f := fun s => q.J (line x .a s))
    (g := fun s => slope q (line x .a s)) (k := fun s => curvature q (line x .a s))
    hl hp e.pos (by
      dsimp only [x]
      rw [← translate_eq]
      exact e.left t ht _ (in_cell hz (left_mem_Icc.mpr hw)) (by rw [at_zero]; unfold l; ring))
    (by
      dsimp only [x]
      rw [← translate_eq]
      exact e.right t ht _ (in_cell hz (right_mem_Icc.mpr hw)) (by rw [at_zero]; unfold p; ring))
    (fun s h' => (hs s h').valid.positive.le)
    (fun s h' => on_line ((hj s h').differentiableAt (by simp)))
    (fun s h' => on_line ((step_smooth (hj s h') normalIndex).differentiableAt (by simp)))
    (fun s h' => by
      dsimp only [x]
      rw [← translate_eq]
      exact e.upper t ht _ (in_cell hz h'))
  rw [Top.dJ,PressureEnergy.partial_eq (F := q.J) ((h.smooth t ht z hz).frame.J.differentiableAt le_rfl)]
  simpa only [PressureEnergy.line_zero] using hd

end MHDFourCusp.MHD.PressureWord.Hierarchy
end
