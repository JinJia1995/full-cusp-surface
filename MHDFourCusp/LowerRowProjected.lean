import MHDFourCusp.LowerRows
import MHDFourCusp.PressureCoreProjection

/-! Row projection for the singular part of the lower pressure pairing. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.LowerRows
open Cusp StripNorm LocalOperator
open PressureEnergy (Coeff Change Dir)
open PressureRows (Chart)
open PressureEnergy.Solution (graph)

def coreRows (r : Rows) : Rows :=
  (0, ((extract r).v, (extract r).compat, 0), 0)

theorem coreRows_norm (r : Rows) :
    ‖coreRows r‖ = max ‖(extract r).v‖ ‖(extract r).compat‖ := by
  simp [coreRows, Prod.norm_def, max_eq_right, max_eq_left, norm_nonneg]

theorem coreRows_pairing (c : Coeff) (A : LocalEnergy.Form State) (m : ℝ)
    (w : Q) (δ : Dir → Change) (r : Rows) :
    lowerMQ c A m (StripNorm.column w) (extract r) δ =
      lowerMQ c A m (StripNorm.column w) (extract (coreRows r)) δ := rfl

theorem core_bound_projected {c : Coeff} {A B : LocalEnergy.Form State}
    {δ : Dir → Change} {L m : ℝ}
    (h : LowerBounds c A B δ L) (hm : |m| ≤ 1/2)
    (hadj : ∀ u v, A (c.M u) v = A u (c.M v)) (w : Q) (r : Rows) :
    |lowerMQ c A m (StripNorm.column w) (extract r) δ| ≤
      price L * ‖c.M (c.Z (StripNorm.column w))‖ * (‖w‖ + ‖coreRows r‖) := by
  rw [coreRows_pairing c A m w δ r]
  exact core_bound h hm hadj w (coreRows r)

theorem project_norm_le (r : Rows) : ‖CoreProjection.project r‖ ≤ ‖r‖ := by
  rw [CoreProjection.project_apply, Prod.norm_def]
  apply max_le
  · exact (norm_fst_le r.2.1).trans ((norm_fst_le r.2).trans (norm_snd_le r))
  · exact (norm_fst_le r.2.1.2).trans
      ((norm_snd_le r.2.1).trans ((norm_fst_le r.2).trans (norm_snd_le r)))

variable {q : Chart} {x : Point} {cut : ℝ → ℝ} {ν L : ℝ}

theorem estimate_projected (h : Smooth q x) (hb : Bounds q x L)
    (hm : |(graph q cut ν).fields.m x| ≤ 1/2) (α : Word) :
    let g := graph q cut ν
    let T := ‖jet α (state q) x‖
    let E := ‖error α (operator q.e) (forcing q.e) (state q) x‖
    let D := ∑ i : Fin 2, ‖jet (sideIndex i :: α) (state q) x‖
    |g.sourceZ (field q α) x (source q α x) + g.sourceY (field q α) x (source q α x) +
      g.errorY (field q α) x| ≤
      price L * ‖(Top.c q x).M (Top.Z q α x)‖ * (T + ‖CoreProjection.project (error α (operator q.e) (forcing q.e) (state q) x)‖) +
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
  have he := core_bound_projected hb hm adj w r
  have hn : ‖coreRows r‖ = ‖CoreProjection.project r‖ := by
    rw [coreRows_norm, CoreProjection.project_apply, Prod.norm_def]
  rw [hn] at he
  refine (abs_add_le _ _).trans (add_le_add he ?_)
  rw [abs_mul,abs_of_pos h.valid.positive]
  refine (mul_le_mul_of_nonneg_left (regular_bound hb hm hw hr hv) h.valid.positive.le).trans_eq ?_
  change q.J x * (price L * ‖w‖ * R) = price L * q.J x * ‖w‖ * R
  ring


end MHDFourCusp.MHD.PressureWord.LowerRows
