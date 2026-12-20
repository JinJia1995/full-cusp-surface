import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace Cusp.LocalConstruction
open Set

/-- Integrating factor for the squared difference energy, with no
division by the energy at the initial slice. -/
theorem squared_comparison_forward
    (E : ℝ → ℝ) {x A F : ℝ} (hx : 0 ≤ x) (hA : 0 ≤ A) (hF : 0 ≤ F)
    (h0 : E 0 = 0)
    (hd : ∀ t ∈ Icc 0 x, DifferentiableAt ℝ E t)
    (hb : ∀ t ∈ Icc 0 x, deriv E t ≤ A*E t+F) :
    E x ≤ F*x*Real.exp (A*x) := by
  let G := fun t : ℝ => E t * Real.exp (-A*t)
  let G' := fun t : ℝ => deriv E t * Real.exp (-A*t) +
    E t * (Real.exp (-A*t)*(-A))
  have hG (t : ℝ) (ht : t ∈ Icc 0 x) : HasDerivAt G (G' t) t := by
    have he : HasDerivAt (fun s => Real.exp (-A*s)) (Real.exp (-A*t)*(-A)) t := by
      simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (-A)).exp
    exact (hd t ht).hasDerivAt.mul he
  have hGp (t : ℝ) (ht : t ∈ Icc 0 x) : G' t ≤ F := by
    have hp : 0 ≤ Real.exp (-A*t) := Real.exp_nonneg _
    have h1 : (deriv E t - A*E t) ≤ F := by linarith [hb t ht]
    have h2 : Real.exp (-A*t) ≤ 1 := Real.exp_le_one_iff.mpr
      (by nlinarith only [mul_nonneg hA ht.1])
    calc
      G' t = (deriv E t-A*E t) * Real.exp (-A*t) := by dsimp [G']; ring
      _ ≤ F * Real.exp (-A*t) := mul_le_mul_of_nonneg_right h1 hp
      _ ≤ F := by simpa only [mul_one] using mul_le_mul_of_nonneg_left h2 hF
  have hmono : MonotoneOn (fun t => F*t-G t) (Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact (continuousOn_const.mul continuousOn_id).sub (fun t ht => (hG t ht).continuousAt.continuousWithinAt)
    · intro t ht
      exact (((hasDerivAt_id' t).const_mul F).sub (hG t (interior_subset ht))).differentiableAt.differentiableWithinAt
    · intro t ht
      have hmem := interior_subset ht
      have h := ((hasDerivAt_id' t).const_mul F).sub (hG t hmem)
      rw [h.deriv]
      simpa only [mul_one,sub_nonneg] using hGp t hmem
  have hG0 : G 0 = 0 := by simp [G,h0]
  have hGx : G x ≤ F*x := by
    have h := hmono (show (0 : ℝ) ∈ Icc 0 x from ⟨le_rfl,hx⟩)
      (show x ∈ Icc 0 x from ⟨hx,le_rfl⟩) hx
    change F*0-G 0 ≤ F*x-G x at h
    rw [hG0,mul_zero,sub_zero] at h
    linarith
  have he := mul_le_mul_of_nonneg_right hGx (Real.exp_nonneg (A*x))
  change E x * Real.exp (-A*x) * Real.exp (A*x) ≤ _ at he
  rwa [mul_assoc, ← Real.exp_add, show -A*x + A*x = 0 by ring, Real.exp_zero, mul_one] at he

theorem squared_comparison_symmetric
    (E : ℝ → ℝ) {τ A F : ℝ} (hA : 0 ≤ A) (hF : 0 ≤ F) (h0 : E 0 = 0)
    (hd : ∀ t ∈ Ioo (-τ) τ, DifferentiableAt ℝ E t)
    (hb : ∀ t ∈ Ioo (-τ) τ, |deriv E t| ≤ A*E t+F)
    (t : ℝ) (ht : t ∈ Ioo (-τ) τ) :
    E t ≤ F * |t| * Real.exp (A * |t|) := by
  have hτ : 0 < τ := by linarith [ht.1, ht.2]
  rcases le_total 0 t with ht₀ | ht₀
  · rw [abs_of_nonneg ht₀]
    exact squared_comparison_forward E ht₀ hA hF h0
      (fun s hs => hd s ⟨by linarith [hs.1],hs.2.trans_lt ht.2⟩)
      (fun s hs => (le_abs_self _).trans (hb s ⟨by linarith [hs.1],hs.2.trans_lt ht.2⟩))
  · let E₁ := fun x : ℝ => E (-x)
    have hseg (s : ℝ) (hs : s ∈ Icc 0 (-t)) : -s ∈ Ioo (-τ) τ :=
      ⟨by linarith [hs.2, ht.1],by linarith [hs.1]⟩
    have hder (s : ℝ) (hs : s ∈ Icc 0 (-t)) : HasDerivAt E₁ (-deriv E (-s)) s := by
      simpa [E₁] using ((hd (-s) (hseg s hs)).hasDerivAt.comp s (hasDerivAt_id' s).neg)
    have hh := squared_comparison_forward E₁ (neg_nonneg.mpr ht₀) hA hF
      (by simpa [E₁] using h0) (fun s hs => (hder s hs).differentiableAt)
      (fun s hs => by rw [(hder s hs).deriv]; exact (neg_le_abs _).trans (hb _ (hseg s hs)))
    simpa only [E₁, neg_neg, abs_of_nonpos ht₀] using hh

end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.squared_comparison_symmetric
