import SmoothRows
import BasisRows

/-!
# An open domain for the solved coefficients

The gap gives invertibility of the lifted normal operator at the states
under consideration. Invertibility persists on an open neighborhood.
There we can differentiate the projected inverse and each solved row
without extending a chosen lower bound or the normalization identity.
-/

namespace Cusp.Normal

open Cusp.Column
open scoped ContDiff Topology

variable {X ι E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {c : X → Coeff ι E} {m : X → Model ι E} {x : X}

theorem isOpen_invertible (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : IsOpen {A : E →L[ℝ] E | A.IsInvertible} := by
  letI := FiniteDimensional.complete ℝ E
  have he : {A : E →L[ℝ] E | A.IsInvertible} = {A : E →L[ℝ] E | IsUnit A} := by
    ext A
    constructor
    · rintro ⟨e, rfl⟩
      exact ⟨e.toUnit, rfl⟩
    · rintro ⟨e, rfl⟩
      exact ⟨ContinuousLinearEquiv.ofUnit e, rfl⟩
  rw [he]
  exact Units.isOpen

/-- The same open set works for all the rows. Compactness is needed
only later, to extend the coefficients or obtain uniform estimates. -/
theorem openGap {K U : Set X} (hU : IsOpen U) (hKU : K ⊆ U)
    (hs : ∀ z ∈ U, SmoothAt c m z) (hg : ∀ z ∈ K, Gap (c z)) :
    ∃ V, IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧ ∀ z ∈ V, (lift (c z)).IsInvertible := by
  refine ⟨U ∩ {z | (lift (c z)).IsInvertible}, ?_, fun z hz =>
    ⟨hKU hz, (hg z hz).lift_invertible⟩, Set.inter_subset_left, fun _ hz => hz.2⟩
  refine isOpen_iff_mem_nhds.mpr fun z hz => Filter.inter_mem (hU.mem_nhds hz.1) ?_
  exact (hs z hz.1).lift.continuousAt.preimage_mem_nhds
    ((isOpen_invertible E).mem_nhds hz.2)

theorem SmoothAt.extended_of_invertible (h : SmoothAt c m x)
    (hi : (Normal.lift (c x)).IsInvertible) :
    ContDiffAt ℝ ∞ (fun z => Normal.extended (c z)) x :=
  (h.inv hi).clm_comp h.proj

variable [Fintype ι]

theorem SmoothAt.stateMap_of_invertible (h : SmoothAt c m x)
    (hi : (Normal.lift (c x)).IsInvertible) (v : Tangent ι E) :
    ContDiffAt ℝ ∞ (fun z =>
      Normal.stateMap (c z) (Normal.extended (c z)).toLinearMap v) x := by
  change ContDiffAt ℝ ∞ (fun z =>
    (Normal.extended (c z) (Normal.statePart (c z) v), fun i => (v.2 i).1)) x
  exact ((h.extended_of_invertible hi).clm_apply (h.statePart v)).prodMk contDiffAt_const

theorem SmoothAt.geometryMap_of_invertible (h : SmoothAt c m x)
    (hi : (Normal.lift (c x)).IsInvertible) (g : ι → Geometry ι) :
    ContDiffAt ℝ ∞ (fun z =>
      Normal.geometryMap (c z) (Normal.extended (c z)).toLinearMap g) x := by
  change ContDiffAt ℝ ∞ (fun z =>
    (Normal.extended (c z) (Normal.geometryPart (c z) g),
      fun i => Normal.slope (c z) (g i).2 + (g i).1 • (c z).V)) x
  refine ((h.extended_of_invertible hi).clm_apply (h.geometryPart g)).prodMk (contDiffAt_pi.mpr ?_)
  exact fun i => (h.slope (g i).2).add (contDiffAt_const.smul h.V)

theorem SmoothAt.source_of_invertible (h : SmoothAt c m x)
    (hi : (Normal.lift (c x)).IsInvertible) :
    ContDiffAt ℝ ∞ (fun z =>
      Normal.source (c z) (m z) (Normal.extended (c z)).toLinearMap) x := by
  unfold Normal.source
  refine ((h.extended_of_invertible hi).clm_apply h.sourcePart).prodMk (contDiffAt_pi.mpr ?_)
  exact fun i => h.RU.clm_apply (h.W i)

theorem SmoothAt.timeOp_of_invertible (h : SmoothAt c m x)
    (hi : (Normal.lift (c x)).IsInvertible) (v : State ι E) :
    ContDiffAt ℝ ∞ (fun z => Normal.timeOp (c z) v) x :=
  h.stateMap_of_invertible hi (v, 0)

theorem SmoothAt.timeOperator_of_invertible (h : SmoothAt c m x)
    (hi : (Normal.lift (c x)).IsInvertible) :
    ContDiffAt ℝ ∞ (fun z => Normal.timeOp (c z)) x :=
  smooth_operator (h.timeOp_of_invertible hi)

variable [DecidableEq ι]

theorem SmoothAt.spaceOp_of_invertible (h : SmoothAt c m x)
    (hi : (Normal.lift (c x)).IsInvertible) (i : ι) (v : State ι E) :
    ContDiffAt ℝ ∞ (fun z => Normal.spaceOp (c z) i v) x :=
  h.stateMap_of_invertible hi (0, Pi.single i v)

theorem SmoothAt.geomOp_of_invertible (h : SmoothAt c m x)
    (hi : (Normal.lift (c x)).IsInvertible) (i : ι) (g : Geometry ι) :
    ContDiffAt ℝ ∞ (fun z => Normal.geomOp (c z) i g) x :=
  h.geometryMap_of_invertible hi (Pi.single i g)

theorem SmoothAt.spaceOperator_of_invertible (h : SmoothAt c m x)
    (hi : (Normal.lift (c x)).IsInvertible) (i : ι) :
    ContDiffAt ℝ ∞ (fun z => Normal.spaceOp (c z) i) x :=
  smooth_operator (h.spaceOp_of_invertible hi i)

theorem SmoothAt.geomOperator_of_invertible (h : SmoothAt c m x)
    (hi : (Normal.lift (c x)).IsInvertible) (i : ι) :
    ContDiffAt ℝ ∞ (fun z => Normal.geomOp (c z) i) x :=
  smooth_operator (h.geomOp_of_invertible hi i)

end Cusp.Normal

namespace Cusp.NormalRows

open Column Normal Frame
open scoped ContDiff

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {c : Q ι E → Coeff ι E} {m : Q ι E → Model ι E}
  {V : Set (Q ι E)} (L : State ι E →L[ℝ] ℝ)

theorem forcing_on (hs : ∀ z ∈ V, SmoothAt c m z)
    (hi : ∀ z ∈ V, (lift (c z)).IsInvertible) :
    ContDiffOn ℝ ∞ (forcing c m L) V := by
  intro z hz
  exact (L.contDiff.contDiffAt.comp z
    ((hs z hz).source_of_invertible (hi z hz))).contDiffWithinAt

variable [DecidableEq ι]

theorem base_on (hs : ∀ z ∈ V, SmoothAt c m z)
    (hi : ∀ z ∈ V, (lift (c z)).IsInvertible) (j : Index ι E) :
    ContDiffOn ℝ ∞ (base c L j) V := by
  intro z hz
  have h := hs z hz
  have g := hi z hz
  rcases j with k | (j | j)
  · exact (L.contDiff.contDiffAt.comp z
      (h.timeOp_of_invertible g (hvec ι E k))).contDiffWithinAt
  · exact (L.contDiff.contDiffAt.comp z
      (h.spaceOp_of_invertible g j.1 (hvec ι E j.2))).contDiffWithinAt
  · exact (L.contDiff.contDiffAt.comp z
      (h.geomOp_of_invertible g j.1 (gvec ι j.2))).contDiffWithinAt

theorem entry_on (hs : ∀ z ∈ V, SmoothAt c m z)
    (hi : ∀ z ∈ V, (lift (c z)).IsInvertible) (j : Index ι E) :
    ContDiffOn ℝ ∞ (entry c L j) V := by
  have hJ : ContDiffOn ℝ ∞ (fun z => (c z).J) V :=
    fun z hz => (hs z hz).J.contDiffWithinAt
  rcases j with k | (j | j)
  · exact hJ.mul (base_on L hs hi (.inl k))
  · exact hJ.mul (base_on L hs hi (.inr (.inl j)))
  · exact base_on L hs hi (.inr (.inr j))

end Cusp.NormalRows
