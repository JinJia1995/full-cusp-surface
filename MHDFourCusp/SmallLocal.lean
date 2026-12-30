import MHDFourCusp.SmallBracket
import MHDFourCusp.SmallCoefficient

/-!
# The local terms in the corrected energy

The K component of the frozen source carries no small factor. In
the transverse equation this component multiplies R, which has size ε.
The remaining term in that equation contains the row of norm O(1/ε).
It acts on the corrected transverse column and multiplies the bracket
of size O(ε²). Both contributions therefore have size O(ε) times the
size of the tested variables.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.SmallLocal
open Cusp Top
open PressureRows (Chart)
open SmallBracket (act scale pair)

variable {q : Chart} {x : Point} {ε P F L d N : ℝ} {α : Word}

private def zCost (P F L N : ℝ) :=
  P*(F*L + 2*(P*(F*L))) + P*N + (N + P*N + 2*(P*N))

private theorem z_le (he : ε ≤ 1) (hε : 0 < ε)
    (h : Smooth q x) (hj : q.J x ≤ 1)
    (b : SmallChange.Bounds q x ε P) (f : SmallCoefficient.Pieces q x ε F)
    (hF : 0 ≤ F)
    (hw : ‖((field q α x).v,(field q α x).w)‖ ≤ L*d)
    (ht : ∀ j, ‖(c q x).T (field q α x) ((base q).change x j)‖ ≤ N*ε*d) :
    ‖localZ q α x‖ ≤ zCost P F L N*ε*d := by
  have hJ : |(c q x).J| ≤ 1 := by
    change |q.J x| ≤ 1
    rwa [abs_of_pos h.valid.positive]
  have hσ := b.sigma.trans (mul_le_of_le_one_right
    ((zero_le_one : (0:ℝ) ≤ 1).trans b.one) he)
  have hw' := mul_le_mul_of_nonneg_left hw (mul_nonneg hF hε.le)
  have hv := (f.v α).trans hw'
  have hc (i : Fin 2) := act (b.C i) ((f.compat α i).trans hw')
  have hz := act b.M (norm_add_le_of_le hv (pair hc))
  have hD (i : Fin 2) := act (b.D i) (ht (.y i))
  have ha := norm_add_le_of_le (ht .t) (scale hσ (ht .a))
  refine (norm_add_le_of_le (norm_add_le_of_le hz (act b.M (ht .a)))
    (scale hJ (norm_add_le_of_le ha (pair hD)))).trans_eq ?_
  unfold zCost
  ring

private def bCost (P F L N : ℝ) := P*(F*L) + F*L*P + P*N

private theorem b_le (hε : 0 < ε)
    (b : SmallChange.Bounds q x ε P) (f : SmallCoefficient.Pieces q x ε F)
    (hF : 0 ≤ F)
    (hw : ‖((field q α x).v,(field q α x).w)‖ ≤ L*d)
    (hbr : ‖bracket q x‖ ≤ N*ε^2) (i : Fin 2) (hB : ‖B q α i x‖ ≤ d) :
    ‖localB q α x i‖ ≤ bCost P F L N*ε*d := by
  have hc := (f.compat α i).trans (mul_le_mul_of_nonneg_left hw (mul_nonneg hF hε.le))
  have hk := (f.k α i).trans (mul_le_mul_of_nonneg_left hw hF)
  have hℓ : |(c q x).ℓ (B q α i x)| ≤ P/ε*d := by
    rw [← Real.norm_eq_abs]
    exact ((c q x).ℓ.le_of_opNorm_le b.ell _).trans
      (mul_le_mul_of_nonneg_left hB ((norm_nonneg _).trans b.ell))
  have hterm : ‖(c q x).ℓ (B q α i x) • bracket q x‖ ≤ P*N*ε*d := by
    refine (scale hℓ hbr).trans_eq ?_
    field_simp
    ring
  refine (norm_add_le_of_le (norm_sub_le_of_le (act b.M hc) (scale hk b.R))
    hterm).trans_eq ?_
  unfold bCost
  ring

/-- The same constant bounds the longitudinal and transverse local terms
for every commutation word. No lower bound for the spacing enters C. -/
theorem bounds (P L F : ℝ) (hP : 1 ≤ P) (hL : 0 ≤ L) (hF : 1 ≤ F) :
    ∃ C ≥ (1:ℝ), ∀ {q : Chart} {x : Point} {ε : ℝ},
      0 < ε → ε ≤ 1 → Smooth q x → q.J x ≤ 1 →
      SmallChange.Bounds q x ε P → SmallCoefficient.Pieces q x ε F →
      ∀ (α : Word) (d : ℝ), 0 ≤ d → (∀ i, ‖Top.B q α i x‖ ≤ d) →
      ‖((field q α x).v,(field q α x).w)‖ ≤ L*d →
      (∀ i, |(field q α x).k i| ≤ L/ε*d) →
      ‖Top.localZ q α x‖ ≤ C*ε*d ∧ ∀ i, ‖Top.localB q α x i‖ ≤ C*ε*d := by
  obtain ⟨N,_,hN⟩ := SmallBracket.bounds P L hL
  let C := max P (max (zCost P F L N) (bCost P F L N))
  have hC : max (zCost P F L N) (bCost P F L N) ≤ C := le_max_right _ _
  refine ⟨C,hP.trans (le_max_left _ _),?_⟩
  intro q x ε hε he h hj b f α d hd hB hw hk
  obtain ⟨hbr,ht⟩ := hN hε he h hj b
  have hf := (zero_le_one : (0:ℝ) ≤ 1).trans hF
  have hz := z_le he hε h hj b f hf hw (ht _ _ hd hw hk)
  refine ⟨hz.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hC) hε.le) hd),?_⟩
  intro i
  exact (b_le hε b f hf hw hbr i (hB i)).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hC) hε.le) hd)

end MHDFourCusp.MHD.PressureWord.SmallLocal
end
