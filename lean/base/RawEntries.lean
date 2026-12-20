import RawOperator

/-!
# Fixed scalar entries of the principal operator

The principal operator acts on the derivatives of J, K, V and W.
There is one copy of the state and geometry bases for each derivative
direction. Evaluating a row on these vectors leaves only scalar inputs
in the commutator formula.
-/

namespace Cusp.StripNorm.Frozen
open Frame Normal
open scoped ContDiff
noncomputable section

abbrev Index (κ ι E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  κ × (HIndex ι E ⊕ GIndex ι)

variable {κ ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

def component (i : Index κ ι E) : Q ι E →L[ℝ] ℝ :=
  Sum.elim (hrow ι E) (grow ι E) i.2

variable [DecidableEq κ]

def basisSlot (i : Index κ ι E) : κ → Q ι E :=
  Pi.single i.1 (Sum.elim (fun j => (0, 0, hvec ι E j)) (fun j => (0, gvec ι j, 0)) i.2)

/-- Decompose one derivative into its two blocks, leaving its U component zero. -/
theorem expand_slot (P : (κ → Q ι E) →L[ℝ] ℝ) (k : κ) (w : Q ι E) :
    P (Pi.single k (0,w.2.1,w.2.2)) =
      ∑ i : HIndex ι E ⊕ GIndex ι, P (basisSlot (k,i)) * component (k,i) w := by
  let L := P.comp (ContinuousLinearMap.single ℝ (fun _ : κ => Q ι E) k)
  let g := (ContinuousLinearMap.inr ℝ E (Geometry ι × State ι E)).comp
    (ContinuousLinearMap.inl ℝ (Geometry ι) (State ι E))
  have he : ((0 : E),w.2.1,w.2.2) = embed ι E (H ι E w) + g (G ι E w) := by
    change ((0 : E),w.2.1,w.2.2) = (0 + 0, 0 + w.2.1, w.2.2 + 0)
    simp
  change L (0,w.2.1,w.2.2) = _
  rw [he, map_add, Fintype.sum_sum_type]
  exact congrArg₂ (· + ·) (scalarH (L.comp (embed ι E)) w) (scalarG (L.comp g) w)

variable [Fintype κ] [DecidableEq ι]

def entry (b : Symbols ι E) (t a : κ) (y : ι → κ) (L : Output ι E →L[ℝ] ℝ)
    (i : Index κ ι E) (z : Q ι E) : ℝ :=
  L (op b t a y z (basisSlot i))

theorem expand (b : Symbols ι E) (t a : κ) (y : ι → κ) (L : Output ι E →L[ℝ] ℝ)
    (z : Q ι E) (ξ : κ → Q ι E) :
    L (principal b t a y (z,ξ)) =
      ∑ i : Index κ ι E, entry b t a y L i z * component i (ξ i.1) := by
  let P := L.comp (op b t a y z)
  let v := fun k => ((0 : E),(ξ k).2.1,(ξ k).2.2)
  rw [← op_apply, ← op_drop b t a y z ξ]
  change P v = _
  rw [← Finset.univ_sum_single v, map_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun k _ => expand_slot P k (ξ k)

theorem entry_smooth {b : Symbols ι E} (t a : κ) (y : ι → κ)
    (L : Output ι E →L[ℝ] ℝ) (i : Index κ ι E) {z : Q ι E} (hb : b.RegularAt z) :
    ContDiffAt ℝ ∞ (entry b t a y L i) z := by
  have hp : ContDiffAt ℝ ∞ (fun u : Q ι E => (u,basisSlot i)) z :=
    contDiffAt_id.prodMk contDiffAt_const
  have h := principal_smooth (w := (z,basisSlot i)) hb t a y
  have he : entry b t a y L i = fun u => L (principal b t a y (u,basisSlot i)) := by
    funext u
    rw [entry, op_apply]
  rw [he]
  have hh := h.comp (f := fun u : Q ι E => (u,basisSlot i)) z hp
  change ContDiffAt ℝ ∞ (L ∘ (principal b t a y ∘ fun u => (u,basisSlot i))) z
  exact L.contDiff.contDiffAt.comp z hh

end
end Cusp.StripNorm.Frozen
