import MHDFourCusp.PressureCommutator
import LowerProduct

/-!
# Estimates for the three sources of a lower column

We retain the two different orders of the normal source. Only the
part multiplied by J needs a derivative in a transverse direction.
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

def normQ (L : ℝ) := 1 + (Fintype.card (Fin 2) : ℝ) * L + changeCost (Fin 2) L

def normQ₀ (L : ℝ) :=
  (Fintype.card (Fin 2) : ℝ) * (L * (1 + L)) + changeCost (Fin 2) L +
    L * changeCost (Fin 2) L + (Fintype.card (Fin 2) : ℝ) * (L * changeCost (Fin 2) L)

theorem components (r : Rows) :
    ‖(extract r).v‖ ≤ ‖r‖ ∧ (∀ i, ‖(extract r).compat i‖ ≤ ‖r‖) ∧
      (∀ i, ‖(extract r).w i‖ ≤ ‖r‖) ∧ ∀ i, |(extract r).k i| ≤ ‖r‖ := by
  have hf := (norm_fst_le r.2).trans (norm_snd_le r)
  have hs := (norm_snd_le r.2).trans (norm_snd_le r)
  refine ⟨(norm_fst_le _).trans hf,fun i => ?_,fun i => ?_,fun i => ?_⟩
  · exact (norm_le_pi_norm r.2.1.2.1 i).trans ((norm_fst_le _).trans
      ((norm_snd_le _).trans hf))
  · exact (norm_le_pi_norm r.2.2.2.1 i).trans ((norm_fst_le _).trans
      ((norm_snd_le _).trans hs))
  · rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm r.2.1.2.2 i).trans ((norm_snd_le _).trans
      ((norm_snd_le _).trans hf))

theorem perp_error (h : LowerBounds c A B δ L) (hr : ‖r‖ ≤ R) (i : Fin 2) :
    ‖c.ehat (extract r) i‖ ≤ (1+L) * R := by
  obtain ⟨_,_,he,hk⟩ := components r
  have hw : ‖(extract r).w i‖ ≤ 1 * R := by rw [one_mul]; exact (he i).trans hr
  have ha : |(extract r).k i| ≤ 1 * R := by rw [one_mul]; exact (hk i).trans hr
  simpa only [Column.Coeff.ehat,mul_one] using sub_bound hw (scalar_bound h.slope ha)

theorem source_Q (h : LowerBounds c A B δ L) (hw : ‖w‖ ≤ R) (hr : ‖r‖ ≤ R) :
    ‖c.Q (extract r) (StripNorm.column w) δ‖ ≤ normQ L * R := by
  obtain ⟨he,hc,_⟩ := components r
  have hv : ‖(extract r).v‖ ≤ 1 * R := by rw [one_mul]; exact he.trans hr
  have hi (i) : ‖(extract r).compat i‖ ≤ 1 * R := by rw [one_mul]; exact (hc i).trans hr
  have ht := (h.columns w hw).2.2 .a
  simpa only [mul_one,Column.Coeff.Q,normQ] using
    add_bound (add_bound hv (sum_bound fun i => map_bound (h.shift i) (hi i))) ht

theorem source_Q₀ (h : LowerBounds c A B δ L) (hw : ‖w‖ ≤ R) (hr : ‖r‖ ≤ R) :
    ‖c.Q₀ (extract r) (StripNorm.column w) δ‖ ≤ normQ₀ L * R := by
  have ht := (h.columns w hw).2.2
  have hv := sum_bound fun i => map_bound (h.shift i) (perp_error h hr i)
  have hd := sum_bound fun i => map_bound (h.transverse i) (ht (.y i))
  exact add_bound (add_bound (add_bound hv (ht .t)) (smul_bound h.speed (ht .a))) hd

theorem source_Y (h : LowerBounds c A B δ L) (hw : ‖w‖ ≤ R) (hr : ‖r‖ ≤ R)
    (hd : ∀ i, ‖v i‖ ≤ R) (i : Fin 2) :
    ‖rowY c (StripNorm.column w) (fun j => StripNorm.column (v j)) (extract r) δ i‖ ≤
      rowYCost (Fin 2) L * R := by
  have hz := (h.columns (v i) (hd i)).1
  have hp : ‖-c.P (c.Z (StripNorm.column (v i)))‖ ≤ L * lowerZCost (Fin 2) L * R := by
    rw [norm_neg]
    exact map_bound h.proj hz
  simpa only [rowY, rowYCost, mul_one] using
    sub_bound (add_bound hp (perp_error h hr i)) (scalar_bound h.drift_norm (lower_k w hw i))

theorem tested {z : State} {X : ℝ} (h : LowerBounds c A B δ L)
    (hm : |m| ≤ 1/2) (hz : ‖z‖ ≤ X) :
    ‖z - m • c.M z‖ ≤ (1 + L / 2) * X := by
  have hs : ‖z‖ ≤ 1 * X := by rwa [one_mul]
  exact (sub_bound hs (smul_bound hm (map_bound h.normal hs))).trans_eq (by ring)

end MHDFourCusp.MHD.PressureWord.LowerRows
end
