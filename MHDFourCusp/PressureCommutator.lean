import MHDFourCusp.PressureOperator
import PeriodicData

/-!
# Commuted pressure columns from a Cartesian solution

A word specifies arbitrary ordered derivatives in time, pressure and
the two periodic variables. Its column and source are explicit functions
of the solution. Commuting the gradient identities gives the three
compatibility conditions needed for the multiplier. The transverse
gauge persists at every order.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord
open Cusp Filter Topology
open PressureRows (Chart)
open PressureEnergy (Col Errors Graph Box)
open PressureEnergy.Solution (Commuted Slab Bounds graph)
open scoped ContDiff

def field (q : Chart) (α : Word) (x : Point) : Col := StripNorm.column (jet α (state q) x)

/-- Only derivatives up to order |α| enter this expression for positive
orders. No derivative of the commuted column is used to define it. -/
def source (q : Chart) (α : Word) (x : Point) : Errors :=
  extract (error α (operator q.e) (forcing q.e) (state q) x)

def spacing : Q →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ PressureRows.Slopes).comp (Frame.G (Fin 2) State)

def slope (i : Fin 2) : Q →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.snd ℝ ℝ PressureRows.Slopes).comp (Frame.G (Fin 2) State))

def transverseState (i : Fin 2) : Q →L[ℝ] State :=
  (ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.snd ℝ State PressureRows.Bundle).comp (Frame.H (Fin 2) State))

variable {q : Chart} {x : Point}

namespace Smooth
variable (h : Smooth q x)
include h

theorem regular_column (α : Word) : PressureEnergy.Graph.ColumnC1 (field q α) x := by
  have hs := (jet_smooth h.packed α).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  exact ⟨hs.snd.fst.fst, fun i => contDiffAt_pi.mp hs.snd.fst.snd i, hs.snd.snd.fst,
    fun i => contDiffAt_pi.mp hs.snd.snd.snd i⟩

theorem diff (α : Word) (j : PressureEnergy.Dir) :
    PressureEnergy.Graph.diff (field q α) x j = StripNorm.column (gradient (jet α (state q)) x (index j)) :=
  column_diff ((jet_smooth h.packed α).differentiableAt (by simp)) j

theorem source_eq (α : Word) :
    source q α x = StripNorm.rowError (PressureEnergy.coeff (q.frame x))
      (PressureEnergy.Graph.diff (field q α) x) := by
  rw [source, ← h.commute_rows, operator_apply, extract_assemble, funext (h.diff α)]
  rfl

theorem entry {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Q →L[ℝ] E) (α : Word) (i : Index) :
    L (gradient (jet α (state q)) x i) = jet α (step i (fun z => L (state q z))) x := by
  unfold gradient
  rw [← commute h.packed]
  exact (jet_linear h.packed L (i::α)).symm

theorem raw (α : Word) :
    Column.Raw (PressureEnergy.coeff (q.frame x)) (PressureEnergy.Graph.diff (field q α) x) (source q α x) := by
  rw [h.source_eq, funext (h.diff α)]
  refine ⟨rfl,fun _ => rfl,rfl,fun _ => rfl,fun _ => rfl,?_,?_,?_⟩
  · intro i
    refine (h.entry (slope i) α normalIndex).trans (Eq.trans ?_
      (h.entry spacing α (sideIndex i)).symm)
    exact (jet_congr (swap h.graph normalIndex (sideIndex i)) α).self_of_nhds
  · intro i j
    refine (h.entry (slope j) α (sideIndex i)).trans (Eq.trans ?_
      (h.entry (slope i) α (sideIndex j)).symm)
    exact (jet_congr (swap h.graph (sideIndex i) (sideIndex j)) α).self_of_nhds
  · intro i j
    refine (h.entry (transverseState j) α (sideIndex i)).trans (Eq.trans ?_
      (h.entry (transverseState i) α (sideIndex j)).symm)
    exact (jet_congr (swap h.U (sideIndex i) (sideIndex j)) α).self_of_nhds

theorem gauge (α : Word) (i j : Fin 2) :
    q.e.ℓ ((PressureEnergy.Graph.diff (field q α) x (.y i)).w j) = 0 := by
  rw [h.diff]
  let L := q.e.ℓ.comp (transverseState j)
  have hw : (fun z => L (state q z)) =ᶠ[𝓝 x] fun _ =>
      PressureRows.label (PressureRows.dy j) := h.valid.gauge (PressureRows.dy j)
  have hd : step (sideIndex i) (fun z => L (state q z)) =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
    filter_upwards [hw.fderiv (𝕜 := ℝ)] with z hz
    simp only [step, Chain.directional, hz, fderiv_const_apply, ContinuousLinearMap.zero_apply]
  exact (h.entry L α (sideIndex i)).trans
    ((jet_congr hd α).self_of_nhds.trans (jet_zero α))

end Smooth


/-- The input is the original chart, the smoothness of its physical
solution and eigenpair, and periodicity of the solution and coordinate.
No commuted rows or periodicity of derivatives are assumed. -/
structure Strip (b : Box) (q : Chart) (cut : ℝ → ℝ) : Prop where
  smooth : b.On (Smooth q)
  cutoff : b.On (fun x => ContDiffAt ℝ 1 cut (x (some 0)))
  solution : ∀ i, Function.Periodic q.u (b.shift i)
  coordinate : ∀ i, Function.Periodic q.Φ (b.shift i)

namespace Strip
variable {b : Box} {cut : ℝ → ℝ} {ν δ c L : ℝ} (h : Strip b q cut)
include h

theorem slab : Slab b q cut where
  valid t ht z hz := (h.smooth t ht z hz).valid
  cutoff := h.cutoff
  speed t ht z hz := (h.smooth t ht z hz).speed.of_le (by decide)
  vector t ht z hz := (h.smooth t ht z hz).vector.of_le (by simp)
  solution := h.solution
  coordinate := h.coordinate

theorem periodic (α : Word) (i : Fin 2) : Function.Periodic (field q α) (b.shift i) := by
  intro z
  have hp : (fun x => state q (x + b.shift i)) = state q :=
    funext fun x => congrArg pack (h.slab.periodic_data i x)
  have he := StripNorm.mixed_translate Cartesian.e α (state q) (b.shift i)
  rw [hp] at he
  exact congrArg StripNorm.column (congrFun he.symm z)

theorem column (α : Word) : Commuted b q cut (field q α) (source q α) where
  toSlab := h.slab
  regular t ht z hz := (h.smooth t ht z hz).regular_column α
  periodic := h.periodic α
  equation t ht z hz := (h.smooth t ht z hz).raw α
  gauge t ht z hz := (h.smooth t ht z hz).gauge α

/-- The lower-order multiplier inequality for every word in the
Cartesian solution. The energy uses the actual MHD symmetrizer. -/
theorem estimate (a : Bounds b q cut ν δ c L) (α : Word) :
    let g := graph q cut ν
    let v := field q α
    1/2 * b.mass (g.reference v) b.stop + b.volume (g.damping v c) ≤
      3/2 * b.mass (g.reference v) b.start +
      b.volume (g.errors v (source q α)) +
      b.volume (g.cost v) + b.volume (g.compensation v L) + b.edge (g.current v) :=
  (h.column α).reference a

end Strip

end MHDFourCusp.MHD.PressureWord
end
