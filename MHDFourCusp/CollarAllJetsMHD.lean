import MHDFourCusp.CollarAllJets
import MHDFourCusp.CollarScaledSystem

/-! For the actual normalized MHD system, high physical spacetime
jets cost no extra factor of the amplitude when the same-order
spatial jets are bounded. The coefficients here are precisely the
normalized MHD matrices, not a separate surrogate system. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.CollarScaled
open Cusp Cusp.Cartesian Set Filter Topology
open PressureWord (step jet Word)
open PressureWord.Ordinary (all uniform_words)
open scoped ContDiff Topology
variable {S : Type} {Q : S → Space 2 → Aux} {z : S → Space 2} {J : Set Aux} {N : ℕ}

theorem uniform_normalized_jets (hJ : IsCompact J) (hsafe : J ⊆ domain)
    (hrange : ∀ p, Q p (z p) ∈ J)
    (hQ : ∀ p, ContDiffAt ℝ ∞ (Q p) (z p))
    (hEq : ∀ p, ∀ᶠ y in 𝓝 (z p), equation longitudinal transverse (Q p) y)
    (hsp : ∀ β : List (Fin 3), β.length ≤ N →
      ∃ C ≥ (0:ℝ), ∀ p, ‖jet (β.map some) (Q p) (z p)‖ ≤ C) :
    ∃ C ≥ (0:ℝ), ∀ α : Word, α.length ≤ N → ∀ p, ‖jet α (Q p) (z p)‖ ≤ C := by
  let A : Fin 3 → Aux → Aux →L[ℝ] Aux := Fin.cases longitudinal transverse
  have hA (i : Fin 3) (u : Aux) (hu : u ∈ J) : ContDiffAt ℝ ∞ (A i) u := by
    cases i using Fin.cases with
    | zero => exact symmetric.longitudinal _ (hsafe hu)
    | succ i => exact symmetric.transverse i _ (hsafe hu)
  have hstep (p : S) : step none (Q p) =ᶠ[𝓝 (z p)]
      fun y => -(∑ i, A i (Q p y) (step (some i) (Q p) y)) := by
    filter_upwards [hEq p] with y hy
    apply eq_neg_of_add_eq_zero_left
    rw [Fin.sum_univ_succ]
    change fderiv ℝ (Q p) y (e none) +
      (longitudinal (Q p y) (fderiv ℝ (Q p) y (e (some 0))) +
        ∑ i : Fin 2, transverse i (Q p y) (fderiv ℝ (Q p) y (e (some i.succ)))) = 0
    rw [← add_assoc]
    exact hy
  apply uniform_words (all hJ hrange hQ A hA hstep ?_)
  intro α hα hn
  have h (l : Word) (hl : none ∉ l) : ∃ β : List (Fin 3), β.map some = l := by
    induction l with
    | nil => exact ⟨[],rfl⟩
    | cons i l ih =>
      have h' : none ∉ l := fun h => hl (List.mem_cons_of_mem i h)
      obtain ⟨β,hβ⟩ := ih h'
      cases i with
      | none => exact (hl (List.mem_cons_self ..)).elim
      | some i => exact ⟨i::β,by simp [hβ]⟩
  obtain ⟨β,rfl⟩ := h α hα
  exact hsp β (by simpa using hn)

theorem uniform_normalized_from_pointwise (hJ : IsCompact J) (hsafe : J ⊆ domain)
    (C : ℝ) (N : ℕ) :
    ∃ C' ≥ (0:ℝ), ∀ (F : Space 2 → Aux) (x : Space 2), F x ∈ J →
      ContDiffAt ℝ ∞ F x → (∀ᶠ y in 𝓝 x, equation longitudinal transverse F y) →
      (∀ β : List (Fin 3), β.length ≤ N → ‖jet (β.map some) F x‖ ≤ C) →
      ∀ α : Word, α.length ≤ N → ‖jet α F x‖ ≤ C' := by
  let S := {p : (Space 2 → Aux) × Space 2 // p.1 p.2 ∈ J ∧
    ContDiffAt ℝ ∞ p.1 p.2 ∧ (∀ᶠ y in 𝓝 p.2, equation longitudinal transverse p.1 y) ∧
    ∀ β : List (Fin 3), β.length ≤ N → ‖jet (β.map some) p.1 p.2‖ ≤ C}
  let Q : S → Space 2 → Aux := fun p => p.1.1
  let z : S → Space 2 := fun p => p.1.2
  obtain ⟨C',hC',h⟩ := uniform_normalized_jets (Q := Q) (z := z) (N := N) hJ hsafe
    (fun p => p.2.1) (fun p => p.2.2.1) (fun p => p.2.2.2.1)
    (fun β hb => ⟨max 0 C,le_max_left _ _,fun p => (p.2.2.2.2 β hb).trans (le_max_right _ _)⟩)
  exact ⟨C',hC',fun F x hJ hF hEq hsp α hα => h α hα ⟨(F,x),hJ,hF,hEq,hsp⟩⟩

end MHDFourCusp.MHD.CollarScaled
end
#print axioms MHDFourCusp.MHD.CollarScaled.uniform_normalized_jets
#print axioms MHDFourCusp.MHD.CollarScaled.uniform_normalized_from_pointwise
