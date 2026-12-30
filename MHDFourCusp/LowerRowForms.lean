import MHDFourCusp.LowerRowBounds

/-!
# The normal and tangential pairings

Move the matrix M to the first argument of the normal pairing before
estimating it. No component in the null direction of M remains there.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.LowerRows
open Cusp StripNorm LocalOperator
open PressureRows (Chart)
open PressureEnergy (Coeff Col Errors Change Graph Dir)
open PressureEnergy.Solution (graph)
open scoped ContDiff

variable {c : Coeff} {A B : LocalEnergy.Form State} {δ : Dir → Change}
  {L R m : ℝ} {w : Q} {v : Fin 2 → Q} {r : Rows}

def normalPrice (L : ℝ) := 2 * L * (1 + L/2) * normQ L

def regularPrice (L : ℝ) :=
  2 * L * (1 + L/2) * lowerZCost (Fin 2) L * normQ₀ L +
    2 * (Fintype.card (Fin 2) : ℝ) * L * (1+L) * rowYCost (Fin 2) L +
    (Fintype.card (Fin 2) : ℝ) * L * (1+L) * (1+L)

def price (L : ℝ) := max (normalPrice L) (regularPrice L)

theorem price_nonneg (hl : 1 ≤ L) : 0 ≤ price L := by
  have hl' := zero_le_one.trans hl
  refine le_trans ?_ (le_max_left _ _)
  unfold normalPrice normQ changeCost
  positivity

theorem core_bound (h : LowerBounds c A B δ L) (hm : |m| ≤ 1/2)
    (hadj : ∀ u v, A (c.M u) v = A u (c.M v)) (w : Q) (r : Rows) :
    |lowerMQ c A m (StripNorm.column w) (extract r) δ| ≤
      price L * ‖c.M (c.Z (StripNorm.column w))‖ * (‖w‖ + ‖r‖) := by
  let z := c.Z (StripNorm.column w)
  have hu := source_Q h (le_add_of_nonneg_right (a := ‖w‖) (norm_nonneg r))
    (le_add_of_nonneg_left (norm_nonneg w))
  have hv := tested h hm (le_refl ‖c.M z‖)
  have he := lower_form_abs h.metric hv hu
  unfold lowerMQ
  rw [← hadj, map_sub, map_smul, abs_mul, abs_of_nonneg (zero_le_two : (0:ℝ) ≤ 2)]
  refine (mul_le_mul_of_nonneg_left he zero_le_two).trans ?_
  have hp : normalPrice L ≤ price L := le_max_left _ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hp (norm_nonneg _)) (add_nonneg (norm_nonneg _) (norm_nonneg _)))
  unfold normalPrice
  change 2 * (L * ((1 + L / 2) * ‖c.M z‖) * (normQ L * (‖w‖ + ‖r‖))) ≤
    2 * L * (1 + L / 2) * normQ L * ‖c.M z‖ * (‖w‖ + ‖r‖)
  exact le_of_eq (by ring)

def regular (c : Coeff) (A B : LocalEnergy.Form State) (m : ℝ) (u : Col)
    (du : Fin 2 → Col) (e : Errors) (δ : Dir → Change) :=
  2 * A (c.Z u - m • c.M (c.Z u)) (c.Q₀ e u δ) +
    2 * ∑ i, A (c.Y u i) (rowY c u du e δ i) +
      ∑ i, B (c.Y u i) (c.Y u i)

theorem regular_bound (h : LowerBounds c A B δ L) (hm : |m| ≤ 1/2)
    (hw : ‖w‖ ≤ R) (hr : ‖r‖ ≤ R) (hd : ∀ i, ‖v i‖ ≤ R) :
    |regular c A B m (StripNorm.column w) (fun i => StripNorm.column (v i)) (extract r) δ| ≤
      price L * ‖w‖ * R := by
  obtain ⟨hz,hy,_⟩ := h.columns w le_rfl
  have hz' := tested h hm hz
  have h₁ := lower_form_abs h.metric hz' (source_Q₀ h hw hr)
  have h₂ := lower_sum_abs fun i => lower_form_abs h.metric (hy i) (source_Y h hw hr hd i)
  have h₃ := lower_sum_abs fun i => lower_form_abs h.material (hy i) ((h.columns w hw).2.1 i)
  unfold regular
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul, abs_mul, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₁ zero_le_two)
    (mul_le_mul_of_nonneg_left h₂ zero_le_two)) h₃).trans ?_
  have hp : regularPrice L ≤ price L := le_max_right _ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hp (norm_nonneg _)) ((norm_nonneg _).trans hw))
  unfold regularPrice
  exact le_of_eq (by ring)

end MHDFourCusp.MHD.PressureWord.LowerRows
end
