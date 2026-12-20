import RawEntries

/-!
# Principal rows for the direct estimates of W and K

The direct estimates use the evolution of W instead of the compatibility
row. Keeping a zero first component lets us use the same coordinate
functionals as for the normal and compatibility equations. The K row is
unchanged, so its linearity and smoothness follow from the earlier proofs.
-/
namespace Cusp.StripNorm.Frozen
open Frame Normal Column
open scoped ContDiff
noncomputable section

variable {κ ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

def roughPart (c : Coeff ι E) (t a : κ) (y : ι → κ) (ξ : κ → Q ι E) : Output ι E :=
  let g := rowError c (fun d => column (ξ (direction t a y d)))
  (0, g.w, g.k)

theorem rough_add (c : Coeff ι E) (t a : κ) (y : ι → κ) (ξ ζ : κ → Q ι E) :
    roughPart c t a y (ξ + ζ) = roughPart c t a y ξ + roughPart c t a y ζ := by
  refine Prod.ext (zero_add (0 : E)).symm (Prod.ext ?_ ?_)
  · funext i
    simp only [roughPart, rowError, Coeff.along, Pi.add_apply, scalar_add]
    simp only [column, Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add,
      Finset.sum_add_distrib, add_smul, smul_add]
    abel
  · have hk := congrArg (fun u : Output ι E => u.2.2) (raw_add c t a y ξ ζ)
    exact hk

theorem rough_smul (c : Coeff ι E) (t a : κ) (y : ι → κ) (r : ℝ) (ξ : κ → Q ι E) :
    roughPart c t a y (r • ξ) = r • roughPart c t a y ξ := by
  refine Prod.ext (smul_zero r : r • (0 : E) = 0).symm (Prod.ext ?_ ?_)
  · funext i
    simp only [roughPart, rowError, Coeff.along, Pi.smul_apply, scalar_smul]
    simp only [column, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul,
      smul_eq_mul, mul_smul, ← Finset.smul_sum, smul_comm c.σ r, smul_add, smul_sub]
  · have hk := congrArg (fun u : Output ι E => u.2.2) (raw_smul c t a y r ξ)
    exact hk

def roughLinear (c : Coeff ι E) (t a : κ) (y : ι → κ) :
    (κ → Q ι E) →ₗ[ℝ] Output ι E where
  toFun := roughPart c t a y
  map_add' := rough_add c t a y
  map_smul' r ξ := rough_smul c t a y r ξ

variable [DecidableEq ι]

def roughPrincipal (b : Symbols ι E) (t a : κ) (y : ι → κ) (w : Site κ ι E) :
    Output ι E :=
  let g := rowError (b.coeff w.1) (slopes t a y w)
  (0, g.w, g.k)

variable [Fintype κ]

set_option maxHeartbeats 650000 in
theorem roughPrincipal_smooth {b : Symbols ι E} {w : Site κ ι E}
    (hb : b.RegularAt w.1) (t a : κ) (y : ι → κ) :
    ContDiffAt ℝ ∞ (roughPrincipal b t a y) w := by
  have h := lift_smooth hb
  have v := slopes_smooth t a y w
  have hw (d) (i : ι) := contDiffAt_pi.mp (v d).snd.snd.snd i
  have hk (d) (i : ι) := contDiffAt_pi.mp (v d).snd.fst.snd i
  have hs := scalar_smooth hb t a y
  have hK := (principal_smooth hb t a y).snd.snd
  unfold roughPrincipal rowError Coeff.along
  dsimp only
  refine ContDiffAt.prodMk contDiffAt_const (ContDiffAt.prodMk (contDiffAt_pi.mpr ?_) hK)
  intro i
  refine (((((hw .t i).add (h.σ.smul (hw .a i))).add ?_).add
    (h.M.clm_apply (v (.y i)).snd.snd.fst)).add
      ((hs (.y i)).smul (h.R.add (h.J.smul h.V)))).sub ?_
  · exact ContDiffAt.sum fun j _ => (h.D j).clm_apply (hw (.y j) i)
  · exact ContDiffAt.sum fun j _ => (hk (.y j) i).smul ((h.transverse j).clm_apply h.V)

variable [FiniteDimensional ℝ E]

def roughOperator (b : Symbols ι E) (t a : κ) (y : ι → κ) (z : Q ι E) :
    (κ → Q ι E) →L[ℝ] Output ι E :=
  (roughLinear (b.coeff z) t a y).toContinuousLinearMap

theorem roughOperator_apply (b : Symbols ι E) (t a : κ) (y : ι → κ)
    (z : Q ι E) (ξ : κ → Q ι E) :
    roughOperator b t a y z ξ = roughPrincipal b t a y (z,ξ) := rfl

theorem roughOperator_drop (b : Symbols ι E) (t a : κ) (y : ι → κ)
    (z : Q ι E) (ξ : κ → Q ι E) :
    roughOperator b t a y z (fun k => (0, (ξ k).2.1, (ξ k).2.2)) =
      roughOperator b t a y z ξ := rfl

variable [DecidableEq κ]

def roughEntry (b : Symbols ι E) (t a : κ) (y : ι → κ) (L : Output ι E →L[ℝ] ℝ)
    (i : Index κ ι E) (z : Q ι E) : ℝ :=
  L (roughOperator b t a y z (basisSlot i))

theorem roughExpand (b : Symbols ι E) (t a : κ) (y : ι → κ) (L : Output ι E →L[ℝ] ℝ)
    (z : Q ι E) (ξ : κ → Q ι E) :
    L (roughPrincipal b t a y (z,ξ)) =
      ∑ i : Index κ ι E, roughEntry b t a y L i z * component i (ξ i.1) := by
  let P := L.comp (roughOperator b t a y z)
  let v := fun k => ((0 : E),(ξ k).2.1,(ξ k).2.2)
  rw [← roughOperator_apply, ← roughOperator_drop b t a y z ξ]
  change P v = _
  rw [← Finset.univ_sum_single v, map_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun k _ => expand_slot P k (ξ k)

theorem roughEntry_smooth {b : Symbols ι E} (t a : κ) (y : ι → κ)
    (L : Output ι E →L[ℝ] ℝ) (i : Index κ ι E) {z : Q ι E} (hb : b.RegularAt z) :
    ContDiffAt ℝ ∞ (roughEntry b t a y L i) z := by
  have hp : ContDiffAt ℝ ∞ (fun u : Q ι E => (u,basisSlot i)) z :=
    contDiffAt_id.prodMk contDiffAt_const
  have h := roughPrincipal_smooth (w := (z,basisSlot i)) hb t a y
  have hh := h.comp (f := fun u : Q ι E => (u,basisSlot i)) z hp
  change ContDiffAt ℝ ∞ (L ∘ (roughPrincipal b t a y ∘ fun u => (u,basisSlot i))) z
  exact L.contDiff.contDiffAt.comp z hh

end
end Cusp.StripNorm.Frozen
