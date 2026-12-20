import Normal
import Attachment
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Fixed coordinates for the normal equation

The full variable is Q = (U, (J,K), (V,W)). The normal equation acts on
two different vector spaces. We choose their bases once, independently
of the solution and the point. A row in the scalar estimates then uses
one fixed coordinate functional, preceded by the appropriate projection.
-/

namespace Cusp.Frame

noncomputable section
open Normal
open scoped ContDiff

abbrev Q (ι E : Type*) := E × Geometry ι × State ι E

section Projections

variable (ι E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The state derivatives V and W. -/
def H : Q ι E →L[ℝ] State ι E :=
  (ContinuousLinearMap.snd ℝ (Geometry ι) (State ι E)).comp
    (ContinuousLinearMap.snd ℝ E (Geometry ι × State ι E))

/-- The spacing J and the slopes K. -/
def G : Q ι E →L[ℝ] Geometry ι :=
  (ContinuousLinearMap.fst ℝ (Geometry ι) (State ι E)).comp
    (ContinuousLinearMap.snd ℝ E (Geometry ι × State ι E))

def embed : State ι E →L[ℝ] Q ι E :=
  (ContinuousLinearMap.inr ℝ E (Geometry ι × State ι E)).comp
    (ContinuousLinearMap.inr ℝ (Geometry ι) (State ι E))

/-- Project onto H and regard the result as a full graph increment. -/
def πH : Q ι E →L[ℝ] Q ι E := (embed ι E).comp (H ι E)

end Projections

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem H_apply (v : Q ι E) : H ι E v = v.2.2 := rfl

theorem G_apply (v : Q ι E) : G ι E v = v.2.1 := rfl

theorem embed_apply (v : State ι E) : embed ι E v = (0, 0, v) := rfl

theorem πH_apply (v : Q ι E) : πH ι E v = (0, 0, v.2.2) := rfl

@[simp]
theorem H_embed (v : State ι E) : H ι E (embed ι E v) = v := rfl

@[simp]
theorem G_embed (v : State ι E) : G ι E (embed ι E v) = 0 := rfl

@[simp]
theorem πH_idempotent (v : Q ι E) : πH ι E (πH ι E v) = πH ι E v := rfl

@[simp]
theorem H_πH (v : Q ι E) : H ι E (πH ι E v) = H ι E v := rfl

@[simp]
theorem G_πH (v : Q ι E) : G ι E (πH ι E v) = 0 := rfl

theorem complement (v : Q ι E) : v - πH ι E v = (v.1, v.2.1, 0) := by
  ext <;> simp [πH_apply]

/-! ## The two finite coordinate families -/

abbrev HIndex (ι E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  Fin (Module.finrank ℝ (State ι E))

abbrev GIndex (ι : Type*) := Fin (Module.finrank ℝ (Geometry ι))

/-- One scalar spacing and one slope for each transverse direction. -/
theorem cardG (ι : Type*) [Fintype ι] :
    Fintype.card (GIndex ι) = 1 + Fintype.card ι := by
  simp [GIndex, Geometry]

/-- V and each Wᵢ have the same state dimension. This includes the
zero-dimensional case and does not require a nonempty transverse set. -/
theorem cardH (ι E : Type*) [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    Fintype.card (HIndex ι E) = (1 + Fintype.card ι) * Module.finrank ℝ E := by
  simp [HIndex, State, Module.finrank_pi_fintype ℝ (M := fun _ : ι => E), add_mul]

section Coordinates

variable (ι E : Type*) [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

def hvec (i : HIndex ι E) : State ι E :=
  Module.finBasis ℝ (State ι E) i

def gvec (i : GIndex ι) : Geometry ι :=
  Module.finBasis ℝ (Geometry ι) i

def hcoord (i : HIndex ι E) : State ι E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ((Module.finBasis ℝ (State ι E)).coord i)

def gcoord (i : GIndex ι) : Geometry ι →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ((Module.finBasis ℝ (Geometry ι)).coord i)

def hrow (i : HIndex ι E) : Q ι E →L[ℝ] ℝ :=
  (hcoord ι E i).comp (H ι E)

def grow (i : GIndex ι) : Q ι E →L[ℝ] ℝ :=
  (gcoord ι i).comp (G ι E)

end Coordinates

variable [Fintype ι]

@[simp]
theorem grow_πH (i : GIndex ι) (v : Q ι E) :
    grow ι E i (πH ι E v) = 0 :=
  map_zero (gcoord ι i)

theorem reconstructG (v : Geometry ι) :
    v = ∑ i, gcoord ι i v • gvec ι i :=
  ((Module.finBasis ℝ (Geometry ι)).sum_repr v).symm

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem mapG (L : Geometry ι →L[ℝ] F) (v : Geometry ι) :
    L v = ∑ i, gcoord ι i v • L (gvec ι i) := by
  simpa only [map_sum, map_smul] using congrArg L (reconstructG v)

theorem scalarG (L : Geometry ι →L[ℝ] ℝ) (v : Q ι E) :
    L (G ι E v) = ∑ i, L (gvec ι i) * grow ι E i v := by
  rw [mapG L]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

section StateCoordinates

variable [FiniteDimensional ℝ E]

@[simp]
theorem hrow_πH (i : HIndex ι E) (v : Q ι E) :
    hrow ι E i (πH ι E v) = hrow ι E i v := rfl

theorem reconstructH (v : State ι E) :
    v = ∑ i, hcoord ι E i v • hvec ι E i :=
  ((Module.finBasis ℝ (State ι E)).sum_repr v).symm

theorem mapH (L : State ι E →L[ℝ] F) (v : State ι E) :
    L v = ∑ i, hcoord ι E i v • L (hvec ι E i) := by
  simpa only [map_sum, map_smul] using congrArg L (reconstructH v)

theorem scalarH (L : State ι E →L[ℝ] ℝ) (v : Q ι E) :
    L (H ι E v) = ∑ i, L (hvec ι E i) * hrow ι E i v := by
  rw [mapH L]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end StateCoordinates

/-! ## Mixed derivatives in fixed coordinates -/

variable {D σ : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {q r : D → Q ι E}

theorem mixedG (e : σ → D) (α : List σ) (hq : ContDiff ℝ ∞ q)
    (x : D) (L : Geometry ι →L[ℝ] ℝ) :
    L (G ι E (Chain.mixed e α q x)) =
      ∑ i, L (gvec ι i) * Chain.mixed e α (grow ι E i ∘ q) x := by
  rw [scalarG L]
  simp only [fun i => Composition.mixed_projection e α hq (grow ι E i) x]

theorem mixedG_sub (e : σ → D) (α : List σ)
    (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r)
    (x : D) (L : Geometry ι →L[ℝ] ℝ) :
    L (G ι E (Chain.mixed e α (q - r) x)) =
      ∑ i, L (gvec ι i) * Chain.mixed e α ((grow ι E i ∘ q) - (grow ι E i ∘ r)) x := by
  have hd : ContDiff ℝ ∞ (q - r) := hq.sub hr
  have he (i : GIndex ι) : (grow ι E i ∘ q) - (grow ι E i ∘ r) = grow ι E i ∘ (q - r) :=
    funext fun y => (map_sub (grow ι E i) (q y) (r y)).symm
  simp only [he, mixedG e α hd x L]

variable [FiniteDimensional ℝ E]

theorem mixedH (e : σ → D) (α : List σ) (hq : ContDiff ℝ ∞ q)
    (x : D) (L : State ι E →L[ℝ] ℝ) :
    L (H ι E (Chain.mixed e α q x)) =
      ∑ i, L (hvec ι E i) * Chain.mixed e α (hrow ι E i ∘ q) x := by
  rw [scalarH L]
  simp only [fun i => Composition.mixed_projection e α hq (hrow ι E i) x]

theorem mixedH_sub (e : σ → D) (α : List σ)
    (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r)
    (x : D) (L : State ι E →L[ℝ] ℝ) :
    L (H ι E (Chain.mixed e α (q - r) x)) =
      ∑ i, L (hvec ι E i) * Chain.mixed e α ((hrow ι E i ∘ q) - (hrow ι E i ∘ r)) x := by
  have hd : ContDiff ℝ ∞ (q - r) := hq.sub hr
  have he (i : HIndex ι E) : (hrow ι E i ∘ q) - (hrow ι E i ∘ r) = hrow ι E i ∘ (q - r) :=
    funext fun y => (map_sub (hrow ι E i) (q y) (r y)).symm
  simp only [he, mixedH e α hd x L]

end
end Cusp.Frame
