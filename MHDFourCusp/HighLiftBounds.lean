import MHDFourCusp.HighLiftCenters

/-!
# A single comparison constant for all words of bounded length

At fixed order the set of derivative words is finite. Passing to
a single constant commutes with varying the physical sample and its
error scale. The zeroth word is included.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Dilation
open Cusp
open MHD MHD.PressureWord
open Cartesian (e)

theorem word_constant {κ : Type} [Fintype κ] {n : ℕ} {P : List κ → ℝ → Prop}
    (hp : ∀ α, α.length ≤ n → ∃ C : ℝ, 0 ≤ C ∧ P α C)
    (hm : ∀ α C D, C ≤ D → P α C → P α D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ α, α.length ≤ n → P α C := by
  let W := (k : Fin (n+1)) × (Fin k → κ)
  have hh (w : W) := hp (List.ofFn w.2) (by rw [List.length_ofFn]; omega)
  choose a ha hv using hh
  let C := ∑ w : W, a w
  refine ⟨C,Finset.sum_nonneg (fun w _ => ha w),?_⟩
  intro α hα
  let w : W := ⟨⟨α.length,by omega⟩,α.get⟩
  have hw : a w ≤ C := Finset.single_le_sum (fun y _ => ha y) (Finset.mem_univ w)
  exact hm _ _ _ hw (by simpa only [w,List.ofFn_get] using hv w)

private theorem word_controls {I κ X E : Type} [DecidableEq κ]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {e : κ → X} {t : κ} {n : ℕ} {δ : I → ℝ} {u v : I → X → E}
    (h : Entry.Jet e t (fun _ => 0) (fun _ => 0) δ n 0 n n u v)
    (α : List κ) (ha : α.length ≤ n) :
    Entry.Control δ n α.length
      (fun k => Chain.mixed e α (u k) 0) (fun k => Chain.mixed e α (v k) 0) := by
  simpa only [zero_add] using h.bound α ha (List.count_le_length.trans ha)

theorem jet_common {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {δ : I → ℝ} {u v : I → Point → E}
    (h : Entry.Jet e none (fun _ => 0) (fun _ => 0) δ n 0 n n u v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ α : Word, α.length ≤ n →
      ∀ k, ‖jet α (u k) 0 - jet α (v k) 0‖ ≤ C * |δ k| := by
  apply word_constant
  · intro α ha
    obtain ⟨C,hC,hb⟩ := word_controls h α ha
    exact ⟨C,hC,fun k => (hb k).2.2⟩
  exact fun _ _ _ hCD hv k => (hv k).trans (mul_le_mul_of_nonneg_right hCD (abs_nonneg _))

end MHDFourCusp.Terminal.EntranceCell.Dilation
end
