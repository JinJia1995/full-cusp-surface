import RawEntries
import LocalRows

/-!
# The local term of a scalar equation

Keep the first derivatives fixed while varying the value. The differential
obtained by expanding the equation in coordinates agrees with the
projection of the vector differential defining the three local terms.
-/
namespace Cusp.StripNorm.Frozen
open Frame Normal Column Chain
open scoped ContDiff
noncomputable section

variable {κ ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq ι] {b : Symbols ι E} {t a : κ} {y : ι → κ}

variable [Fintype κ] [DecidableEq κ] [FiniteDimensional ℝ E]
  {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {q r : D → Q ι E} {x : D}
open Composition

theorem projected_derivative (t a : κ) (y : ι → κ)
    (L : Output ι E →L[ℝ] ℝ) {z : Q ι E} (hb : b.RegularAt z) (ξ : κ → Q ι E) :
    HasFDerivAt (fun u => L (residual b t a y (u,ξ)))
      (rowFunctional (entry b t a y L) (L ∘ forcing b) z
        (fun i => component i (ξ i.1))) z := by
  have he : (fun u => L (residual b t a y (u,ξ))) = fun u =>
      (L ∘ forcing b) u - ∑ i : Index κ ι E, component i (ξ i.1) • entry b t a y L i u := by
    funext u
    simp only [residual, map_sub, expand, Function.comp_apply, smul_eq_mul, mul_comm]
  rw [he]
  have hf := (L.differentiableAt.comp z ((forcing_smooth hb).differentiableAt (by simp)))
  unfold rowFunctional
  apply hf.hasFDerivAt.sub
  apply HasFDerivAt.sum
  intro i _
  exact ((entry_smooth t a y L i hb).differentiableAt (by simp)).hasFDerivAt.const_smul _

theorem projected_linear (t a : κ) (y : ι → κ)
    (L : Output ι E →L[ℝ] ℝ) {z : Q ι E} (hb : b.RegularAt z) (ξ : κ → Q ι E)
    (v : State ι E) :
    rowFunctional (entry b t a y L) (L ∘ forcing b) z
      (fun i => component i (ξ i.1)) (embed ι E v) = L (linear b t a y (z,ξ) v) := by
  have hp := (hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_const ξ z)
  have hd := ((residual_smooth (w := (z,ξ)) hb t a y).differentiableAt (by simp)).hasFDerivAt
  have he := L.hasFDerivAt.comp z (hd.comp z hp)
  exact DFunLike.congr_fun ((projected_derivative t a y L hb ξ).unique he) (embed ι E v)

set_option maxHeartbeats 800000 in
theorem limited_eq (e : κ → D) (t a : κ) (y : ι → κ) (L : Output ι E →L[ℝ] ℝ)
    (hq : ContDiff ℝ ∞ q) (hb : b.RegularAt (q x)) (r : D → Q ι E) (α : List κ) :
    limited e Prod.fst α (entry b t a y L) component (L ∘ forcing b)
      (πH ι E) q r x = L (linear b t a y (site e q x) (mixed e α (q - r) x).2.2) := by
  have he : (fun i : Index κ ι E => directional e i.1 (component i ∘ q) x) =
      (fun i => component i (directional e i.1 q x)) := by
    funext i
    exact ValuePair.project e [i.1] hq (component i) x
  unfold limited
  rw [he]
  exact projected_linear t a y L hb (fun i => directional e i q x)
    (mixed e α (q-r) x).2.2

end
end Cusp.StripNorm.Frozen
