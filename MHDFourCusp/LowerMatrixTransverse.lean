import MHDFourCusp.LowerMatrixPeriodic

/-!
# Square-root bound in the periodic directions

The integration cell already contains a full period in each
transverse direction. Its two values at a seam and all derivatives
agree by periodicity of the pressure graph. No sign of a derivative
on a transverse face is prescribed.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.LowerMatrix
open Cusp Filter Topology Set
open PressureRows (Chart Eigen)
open PressureEnergy (Fields partialD Graph line along_line CoefficientBounds)
open PressureEnergy.Solution (graph)
open LocalEnergy (Form sliceDeriv)
open scoped ContDiff

variable {q : Chart} {x : Point} {cut : ℝ → ℝ} {ν L : ℝ}


open PressureEnergy (Box event Space vec)

variable {b : Box} {B : ℝ} {i : Fin 2}

private def move (i : Fin 2) (z : Space) (s : ℝ) :=
  z + s • (Pi.single i.succ (1:ℝ) : Space)

private theorem move_eq (i : Fin 2) (t : ℝ) (z : Space) (s : ℝ) :
    event t (move i z s) = line (event t z) (.y i) s := by
  simp only [move,event,line,map_add,map_smul,Cartesian.spatial_single,vec,add_assoc]

private theorem inside {z : Space} (hz : z ∈ Icc b.lo b.hi) {s : ℝ}
    (hs : s ∈ Icc (b.lo i.succ - z i.succ)
      (b.lo i.succ - z i.succ + (b.hi i.succ-b.lo i.succ))) :
    move i z s ∈ Icc b.lo b.hi := by
  constructor
  · intro j
    by_cases he : j = i.succ
    · rw [he]
      simp [move]
      linarith only [hs.1]
    · simpa [move,Pi.single_apply,he] using hz.1 j
  · intro j
    by_cases he : j = i.succ
    · rw [he]
      simp [move]
      linarith only [hs.2]
    · simpa [move,Pi.single_apply,he] using hz.2 j

private theorem curve {f : Point → ℝ} {s : ℝ}
    (hf : DifferentiableAt ℝ f (line x (.y i) s)) :
    HasDerivAt (fun y => f (line x (.y i) y)) (step (sideIndex i) f (line x (.y i) s)) s := by
  have ht : HasDerivAt (line x (.y i)) (vec (.y i)) s := by
    simpa only [one_smul] using ((hasDerivAt_id' s).smul_const (vec (.y i))).const_add x
  exact hf.hasFDerivAt.comp_hasDerivAt s ht

private theorem periodic (h : Strip b q cut) (i : Fin 2) (x : Point) (α : Word) :
    Function.Periodic (fun s => jet α q.J (line x (.y i) s)) (b.hi i.succ-b.lo i.succ) := by
  have h₁ : (fun z => q.J (z + b.shift i)) = q.J :=
    funext (fun z => congrArg PressureRows.Data.J (h.slab.periodic_data i z))
  have h₂ := StripNorm.mixed_translate Cartesian.e α q.J (b.shift i)
  rw [h₁] at h₂
  intro s
  dsimp only
  rw [show line x (.y i) (s+(b.hi i.succ-b.lo i.succ)) =
    line x (.y i) s + b.shift i by rw [line,line,Box.shift,add_smul,add_assoc]]
  exact (congrFun h₂ _).symm

def transverseCurvature (q : Chart) (i : Fin 2) := step (sideIndex i) (step (sideIndex i) q.J)

theorem transverse_slope (h : Strip b q cut) (hB : 0 < B)
    (hc : b.On (fun x => ∀ i, transverseCurvature q i x ≤ B)) :
    b.On (fun x => ∀ i, |partialD (.y i) q.J x| ≤ Real.sqrt (2*B) * Real.sqrt (q.J x)) := by
  intro t ht z hz i
  let x := event t z
  let a := b.lo i.succ-z i.succ
  let p := b.hi i.succ-b.lo i.succ
  have hp : 0 < p := sub_pos.mpr (b.period i)
  have hs (s) (hs : s ∈ Icc a (a+p)) : Smooth q (line x (.y i) s) := by
    rw [← move_eq]
    exact h.smooth t ht _ (inside hz hs)
  have hj (s) (hs' : s ∈ Icc a (a+p)) : ContDiffAt ℝ ∞ q.J (line x (.y i) s) :=
    step_smooth (hs s hs').graph normalIndex
  have hh := line_gradient (a := a) (f := fun s => q.J (line x (.y i) s))
    (g := fun s => step (sideIndex i) q.J (line x (.y i) s))
    (k := fun s => transverseCurvature q i (line x (.y i) s))
    hp hB (periodic h i x []) (periodic h i x [sideIndex i])
    (periodic h i x [sideIndex i,sideIndex i])
    (fun s h' => (hs s h').valid.positive.le)
    (fun s h' => curve ((hj s h').differentiableAt (by simp)))
    (fun s h' => curve ((step_smooth (hj s h') (sideIndex i)).differentiableAt (by simp)))
    (fun s h' => by
      dsimp only [x]
      rw [← move_eq]
      exact hc t ht _ (inside hz h') i)
  rw [PressureEnergy.partial_eq (F := q.J) ((h.smooth t ht z hz).frame.J.differentiableAt le_rfl)]
  simpa only [PressureEnergy.line_zero] using hh

end MHDFourCusp.MHD.PressureWord.LowerMatrix
end
