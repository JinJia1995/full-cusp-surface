import SmoothSolve
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smooth coefficients of the solved normal equation

The inverse acts only on the V row. We first differentiate each of the
three right hand sides, including the dependence of the source on W.
Fixed injections then isolate time and individual transverse directions.
All coefficients are defined on the ambient parameter space. The gap
is used only at the point where smoothness is asserted.
-/

namespace Cusp.Normal

open Cusp.Column
open scoped ContDiff
noncomputable section

variable {X ι E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
  {c : X → Coeff ι E} {q : X → Model ι E} {x : X}

theorem SmoothAt.slope (h : SmoothAt c q x) (k : ι → ℝ) :
    ContDiffAt ℝ ∞ (fun z => Normal.slope (c z) k) x := by
  unfold Normal.slope
  exact ContDiffAt.sum fun i _ => contDiffAt_const.smul (h.Ri i)

theorem SmoothAt.sigmaH (h : SmoothAt c q x) (v : State ι E) :
    ContDiffAt ℝ ∞ (fun z => Normal.sigmaH (c z) v) x := by
  unfold Normal.sigmaH
  refine (h.ℓ.clm_apply ((h.M.clm_apply contDiffAt_const).add ?_)).neg
  exact ContDiffAt.sum fun i _ => (h.D i).clm_apply contDiffAt_const

theorem SmoothAt.sigmaK (h : SmoothAt c q x) (k : ι → ℝ) :
    ContDiffAt ℝ ∞ (fun z => Normal.sigmaK (c z) k) x := by
  unfold Normal.sigmaK
  exact h.ℓ.clm_apply (ContDiffAt.sum fun i _ =>
    contDiffAt_const.smul ((h.transverse i).clm_apply h.V))

/-- In the undifferentiated source the argument of σ_U is itself Wᵢ. -/
theorem SmoothAt.sigmaU (h : SmoothAt c q x) (i : ι) :
    ContDiffAt ℝ ∞ (fun z => Normal.sigmaU (c z) (q z) ((q z).W i)) x := by
  unfold Normal.sigmaU
  refine (h.ℓ.clm_apply (((h.MU.clm_apply (h.W i)).clm_apply h.V).add ?_)).neg
  exact ContDiffAt.sum fun j _ => ((h.DU j).clm_apply (h.W i)).clm_apply (h.W j)

theorem SmoothAt.statePart (h : SmoothAt c q x) (v : Tangent ι E) :
    ContDiffAt ℝ ∞ (fun z => Normal.statePart (c z) v) x := by
  unfold Normal.statePart
  refine (contDiffAt_const.sub ?_).add ?_
  · exact ContDiffAt.sum fun i _ => h.proj.clm_apply ((h.D i).clm_apply contDiffAt_const)
  · exact ContDiffAt.sum fun i _ => (h.sigmaH (v.2 i)).smul (h.Ri i)

theorem SmoothAt.geometryPart (h : SmoothAt c q x) (g : ι → Geometry ι) :
    ContDiffAt ℝ ∞ (fun z => Normal.geometryPart (c z) g) x := by
  unfold Normal.geometryPart
  refine ContDiffAt.add (ContDiffAt.neg ?_) (h.J.smul ?_)
  · exact ContDiffAt.sum fun i _ =>
      h.proj.clm_apply ((h.transverse i).clm_apply (h.slope (g i).2))
  · exact ContDiffAt.sum fun i _ => (h.sigmaK (g i).2).smul (h.Ri i)

theorem SmoothAt.sourceV (h : SmoothAt c q x) :
    ContDiffAt ℝ ∞ (fun z => Normal.sourceV (c z) (q z)) x := by
  have hF := h.R.add (h.J.smul h.V)
  have hG : ContDiffAt ℝ ∞ (fun z => (c z).M (c z).V + ∑ i, (c z).D i ((q z).W i)) x :=
    (h.M.clm_apply h.V).add (ContDiffAt.sum fun i _ => (h.D i).clm_apply (h.W i))
  unfold Normal.sourceV
  refine (((((h.RU.clm_apply hG).sub ?_).sub ((h.L.clm_apply hF).smul h.V)).sub
    ((h.MU.clm_apply hF).clm_apply h.V)).sub ?_).sub ?_
  · exact ContDiffAt.sum fun i _ => (h.L.clm_apply (h.W i)).smul (h.Ri i)
  · exact ContDiffAt.sum fun i _ => ((h.DU i).clm_apply hF).clm_apply (h.W i)
  · exact ContDiffAt.sum fun i _ => (h.D i).clm_apply (h.RU.clm_apply (h.W i))

theorem SmoothAt.sourcePart (h : SmoothAt c q x) :
    ContDiffAt ℝ ∞ (fun z => Normal.sourcePart (c z) (q z)) x := by
  unfold Normal.sourcePart
  exact (h.J.smul (ContDiffAt.sum fun i _ => (h.sigmaU i).smul (h.Ri i))).add
    (h.proj.clm_apply h.sourceV)

variable [FiniteDimensional ℝ E]

theorem SmoothAt.stateMap (h : SmoothAt c q x) (hh : Gap (c x)) (v : Tangent ι E) :
    ContDiffAt ℝ ∞ (fun z =>
      Normal.stateMap (c z) (Normal.extended (c z)).toLinearMap v) x := by
  change ContDiffAt ℝ ∞ (fun z =>
    (Normal.extended (c z) (Normal.statePart (c z) v), fun i => (v.2 i).1)) x
  exact ((h.extended hh).clm_apply (h.statePart v)).prodMk contDiffAt_const

theorem SmoothAt.geometryMap (h : SmoothAt c q x) (hh : Gap (c x)) (g : ι → Geometry ι) :
    ContDiffAt ℝ ∞ (fun z =>
      Normal.geometryMap (c z) (Normal.extended (c z)).toLinearMap g) x := by
  change ContDiffAt ℝ ∞ (fun z =>
    (Normal.extended (c z) (Normal.geometryPart (c z) g),
      fun i => Normal.slope (c z) (g i).2 + (g i).1 • (c z).V)) x
  refine ((h.extended hh).clm_apply (h.geometryPart g)).prodMk (contDiffAt_pi.mpr ?_)
  exact fun i => (h.slope (g i).2).add (contDiffAt_const.smul h.V)

theorem SmoothAt.source (h : SmoothAt c q x) (hh : Gap (c x)) :
    ContDiffAt ℝ ∞ (fun z =>
      Normal.source (c z) (q z) (Normal.extended (c z)).toLinearMap) x := by
  unfold Normal.source
  refine ((h.extended hh).clm_apply h.sourcePart).prodMk (contDiffAt_pi.mpr ?_)
  exact fun i => h.RU.clm_apply (h.W i)

section Directions

variable [DecidableEq ι]

def timeOp (b : Coeff ι E) : State ι E →L[ℝ] State ι E :=
  LinearMap.toContinuousLinearMap ((stateMap b (extended b).toLinearMap).comp
    (LinearMap.inl ℝ (State ι E) (ι → State ι E)))

def spaceOp (b : Coeff ι E) (i : ι) : State ι E →L[ℝ] State ι E :=
  direction ((stateMap b (extended b).toLinearMap).comp
    (LinearMap.inr ℝ (State ι E) (ι → State ι E))) i

def geomOp (b : Coeff ι E) (i : ι) : Geometry ι →L[ℝ] State ι E :=
  direction (geometryMap b (extended b).toLinearMap) i

variable {b : Coeff ι E}

omit [DecidableEq ι] in
theorem timeOp_eq (h : Gap b) : timeOp b = timeMap h := by
  rw [timeOp, timeMap, h.extended_eq]

theorem spaceOp_eq (h : Gap b) (i : ι) : spaceOp b i = transverseMap h i := by
  rw [spaceOp, transverseMap, h.extended_eq]

theorem geomOp_eq (h : Gap b) (i : ι) : geomOp b i = slopeMap h i := by
  rw [geomOp, slopeMap, h.extended_eq]

omit [DecidableEq ι] in
theorem SmoothAt.timeOp (h : SmoothAt c q x) (hh : Gap (c x)) (v : State ι E) :
    ContDiffAt ℝ ∞ (fun z => Normal.timeOp (c z) v) x :=
  h.stateMap hh (v,0)

theorem SmoothAt.spaceOp (h : SmoothAt c q x) (hh : Gap (c x)) (i : ι) (v : State ι E) :
    ContDiffAt ℝ ∞ (fun z => Normal.spaceOp (c z) i v) x :=
  h.stateMap hh (0,Pi.single i v)

theorem SmoothAt.geomOp (h : SmoothAt c q x) (hh : Gap (c x)) (i : ι) (g : Geometry ι) :
    ContDiffAt ℝ ∞ (fun z => Normal.geomOp (c z) i g) x :=
  h.geometryMap hh (Pi.single i g)

end Directions

/-- Smooth evaluation on a basis gives smoothness in operator norm.
The argument also applies when the input space has dimension zero. -/
theorem smooth_operator {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {M : X → V →L[ℝ] W} (hm : ∀ v, ContDiffAt ℝ ∞ (fun z => M z v) x) :
    ContDiffAt ℝ ∞ M x := by
  let b := Module.finBasis ℝ V
  have he : M = fun z => ∑ i, (b.coord i).toContinuousLinearMap.smulRight (M z (b i)) := by
    funext z
    apply ContinuousLinearMap.ext
    intro v
    rw [ContinuousLinearMap.sum_apply]
    change M z v = ∑ i, b.repr v i • M z (b i)
    simpa only [map_sum, map_smul] using (congrArg (M z) (b.sum_repr v)).symm
  rw [he]
  exact ContDiffAt.sum fun i _ =>
    (contDiffAt_const (c := (b.coord i).toContinuousLinearMap)).smulRight (hm (b i))

theorem SmoothAt.timeOperator (h : SmoothAt c q x) (hh : Gap (c x)) :
    ContDiffAt ℝ ∞ (fun z => Normal.timeOp (c z)) x :=
  smooth_operator (h.timeOp hh)

variable [DecidableEq ι]

theorem SmoothAt.spaceOperator (h : SmoothAt c q x) (hh : Gap (c x)) (i : ι) :
    ContDiffAt ℝ ∞ (fun z => Normal.spaceOp (c z) i) x :=
  smooth_operator (h.spaceOp hh i)

theorem SmoothAt.geomOperator (h : SmoothAt c q x) (hh : Gap (c x)) (i : ι) :
    ContDiffAt ℝ ∞ (fun z => Normal.geomOp (c z) i) x :=
  smooth_operator (h.geomOp hh i)

end
end Cusp.Normal
