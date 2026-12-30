import MHDFourCusp.LowerRowForms
import MHDFourCusp.PressureTopUniform
import LowerCancel

/-!
# The source terms in the lower pressure energy

The projection in the Y equation cancels the derivative of the
coefficients in the transverse derivative of Z. The only next word
left in the source pairing carries the factor J.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.LowerRows
open Cusp StripNorm LocalOperator
open PressureRows (Chart)
open PressureEnergy (Coeff Col Errors Change Graph Dir)
open PressureEnergy.Solution (graph)
open scoped ContDiff

variable {q : Chart} {x : Point} {L ν : ℝ} {cut : ℝ → ℝ}

def material (q : Chart) (x : Point) :=
  (Top.c q x).D₀ (fun n => deriv ((Top.base q).S x n) 0)

def Bounds (q : Chart) (x : Point) (L : ℝ) :=
  LowerBounds (Top.c q x) (Top.A q x) (material q x) ((Top.base q).change x) L

def next (q : Chart) (α : Word) (x : Point) (i : Fin 2) :=
  jet (sideIndex i :: α) (state q) x

theorem restore (h : Smooth q x) (α : Word) (i : Fin 2) :
    TransportFlux.source (Top.c q x) (field q α x) (source q α x)
      ((Top.base q).change x) ((Top.base q).curve (field q α) x) i =
      rowY (Top.c q x) (field q α x)
        (fun j => StripNorm.column (next q α x j)) (source q α x) ((Top.base q).change x) i := by
  have hs := h.frame.smooth (h.regular_column α)
  have he : (fun i => Graph.diff (field q α) x (.y i)) =
      (fun i => StripNorm.column (next q α x i)) := by
    funext i
    rw [h.diff,next,jet_cons,commute h.packed]
    rfl
  rw [← he]
  exact rowY_restore hs.realizes (source q α x) i

set_option maxRecDepth 2048 in
theorem split (h : Smooth q x) (α : Word) (cut : ℝ → ℝ) (ν : ℝ) :
    let g := graph q cut ν
    g.sourceZ (field q α) x (source q α x) + g.sourceY (field q α) x (source q α x) +
      g.errorY (field q α) x =
    lowerMQ (Top.c q x) (Top.A q x) (g.fields.m x) (field q α x) (source q α x)
      ((Top.base q).change x) +
    q.J x * regular (Top.c q x) (Top.A q x) (material q x) (g.fields.m x) (field q α x)
      (fun i => StripNorm.column (next q α x i)) (source q α x) ((Top.base q).change x) := by
  let g := graph q cut ν
  let c := Top.c q x
  let A := Top.A q x
  let e := source q α x
  let u := field q α x
  let δ := (Top.base q).change x
  let m := g.fields.m x
  let z := c.Z u - m • c.M (c.Z u)
  have hz : g.sourceZ (field q α) x e =
      2 * A z (c.M (c.Q e u δ)) + 2 * q.J x * A z (c.Q₀ e u δ) := rfl
  have hy : g.sourceY (field q α) x e =
    (2 * q.J x * ∑ i, A (c.Y u i) (TransportFlux.source (Top.c q x) (field q α x)
      (source q α x) ((Top.base q).change x) ((Top.base q).curve (field q α) x) i)) := rfl
  have he : g.errorY (field q α) x =
    q.J x * ∑ i, material q x (c.Y u i) (c.Y u i) := rfl
  dsimp only
  rw [hz,hy,he]
  simp only [restore h α, lowerMQ, regular, z, c, A, u, e, δ]
  ring

theorem estimate (h : Smooth q x) (hb : Bounds q x L)
    (hm : |(graph q cut ν).fields.m x| ≤ 1/2) (α : Word) :
    let g := graph q cut ν
    let T := ‖jet α (state q) x‖
    let E := ‖error α (operator q.e) (forcing q.e) (state q) x‖
    let D := ∑ i : Fin 2, ‖jet (sideIndex i :: α) (state q) x‖
    |g.sourceZ (field q α) x (source q α x) + g.sourceY (field q α) x (source q α x) +
      g.errorY (field q α) x| ≤
      price L * ‖(Top.c q x).M (Top.Z q α x)‖ * (T + E) +
        price L * q.J x * T * (T + E + D) := by
  let w := jet α (state q) x
  let r := error α (operator q.e) (forcing q.e) (state q) x
  let v := next q α x
  let R := ‖w‖ + ‖r‖ + ∑ i, ‖v i‖
  have hw : ‖w‖ ≤ R := (le_add_of_nonneg_right (norm_nonneg r)).trans
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _))
  have hr : ‖r‖ ≤ R := (le_add_of_nonneg_left (norm_nonneg w)).trans
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _))
  have hv (i : Fin 2) : ‖v i‖ ≤ R :=
    (Finset.single_le_sum (f := fun j => ‖v j‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _)))
  have adj : ∀ u v, Top.A q x ((Top.c q x).M u) v = Top.A q x u ((Top.c q x).M v) :=
    fun u v => PressureEnergy.normal_adj h.valid.ambient u v
  dsimp only
  rw [split h]
  refine (abs_add_le _ _).trans (add_le_add (core_bound hb hm adj w r) ?_)
  rw [abs_mul,abs_of_pos h.valid.positive]
  refine (mul_le_mul_of_nonneg_left (regular_bound hb hm hw hr hv) h.valid.positive.le).trans_eq ?_
  change q.J x * (price L * ‖w‖ * R) = price L * q.J x * ‖w‖ * R
  ring

end MHDFourCusp.MHD.PressureWord.LowerRows
end
