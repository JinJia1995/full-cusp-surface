import NormalRow
import NormalTerm
import GraphRows

/-!
# Recover one label derivative in the last order

The input is the undifferentiated, subtracted normal equation near the
points of each slice. The time and transverse terms acting on H carry J.
The remaining terms act in spatial directions on the geometry variables.
Their state projections vanish on the H subspace.
-/
namespace Cusp.Composition
open MeasureTheory Slice Chain Weights
open scoped ContDiff Topology
noncomputable section

variable {T Ω ι τ E F : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
  [CompactSpace Ω] [BorelSpace Ω] [DecidableEq ι] [Fintype τ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {m : Measure Ω} [IsFiniteMeasure m] {P : Family T Ω} {d N : ℕ} {e : ι → E} {t : ι}
  {X : T → Ω → E} {q r : T → E → F} {K : Set F} {C B : ℝ} {α : List ι}
  {ν : τ → ι} {A : τ → F → ℝ} {Z : τ → F →L[ℝ] ℝ} {f : F → ℝ}

/-- Estimate (normalbound). The index of the removed direction is arbitrary.
The allowed loss is measured with the original time count. -/
theorem Data.recovered (h : Data m P d N e t X q r K C) (a : ι) (W : F →L[ℝ] ℝ)
    (ν : τ → ι) (hA : ∀ j, ContDiff ℝ ∞ (A j)) (Z : τ → F →L[ℝ] ℝ)
    (hf : ContDiff ℝ ∞ f) (πH : F →L[ℝ] F) (hB : 0 ≤ B)
    (eq : ∀ s x, Commutator.directional e a ((W ∘ q s) - (W ∘ r s)) =ᶠ[𝓝 (X s x)]
      ((f ∘ q s) - (f ∘ r s)) + Difference.row e ν (entries A (q s))
        (components Z (q s) - components Z (r s)))
    (htop : 2*s₀ d ≤ (N : ℝ)) (hn : α.length = N)
    (hg : ∀ β : List ι, β.length = N → Geometry m P d e t X q r β πH)
    (hc : ∀ j, (∀ s z, ‖A j (q s (X s z))‖ ≤ B * P.J s z) ∨
      (ν j ≠ t ∧ (∀ s z, ‖A j (q s (X s z))‖ ≤ B) ∧ ∀ v, Z j (πH v) = 0)) :
    Recovered m P d e t a X q r α W := by
  intro i hi
  have hl : (α.erase i).length + 1 = N := by
    have hp := List.length_pos_of_mem hi
    rw [List.length_erase_of_mem hi]
    omega
  have hp : (α.erase i).count t ≤ α.count t := by
    by_cases hit : i = t
    · subst i
      simp only [List.count_erase_self]
      omega
    · rw [List.count_erase_of_ne (Ne.symm hit)]
  have hw (s : T) := (Selection.adjusted_pos P d N (α.count t) (-3/10) s).le
  have hr := (h.normal_error a W ν hA Z hf eq htop hl hp).relax
    (adjusted_order P d N (α.count t) (a := -3/10) (by norm_num))
  have hs := Control.sum (m := m) (P := Selection.flat P) Finset.univ
    (fun j s z => A j (q s (X s z)) * mixed e (ν j :: α.erase i)
      ((Z j ∘ q s) - (Z j ∘ r s)) (X s z)) hw (by
        intro j _
        refine h.normal_term (hA j) (Z j) hl hp hB ?_
        rcases hc j with hJ | ⟨hj,hA',hZ⟩
        · left
          intro s z
          have h0 := (P.pos s).le.trans (P.lo s z)
          exact (hJ s z).trans (mul_le_mul_of_nonneg_left
            (Singleton.spacing_le_root h0 (P.hi s z)) hB)
        · refine Or.inr ⟨hj,hA',?_⟩
          have hgeo := h.shift_geometry (ν j) (Z j) πH hZ hn hg i hi
          have hlen : (Exchange.shift i (ν j) α).length = N := hl
          rw [hlen] at hgeo
          exact hgeo)
  rw [hn]
  refine (hr.add hs hw).of_eq ?_
  intro s z
  exact (sub_add_cancel _ _).symm

theorem Recovered.estimate {a : ι} {W : F →L[ℝ] ℝ}
    (hr : Recovered m P d e t a X q r α W)
    (hx : ∀ s, Continuous (X s)) (hq : ∀ s, ContDiff ℝ ∞ (q s))
    (hb : ∀ s, ContDiff ℝ ∞ (r s)) (i : ι) (hi : i ∈ α) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s, Slice.weight P d α.length (α.count t) s *
      Exchange.size m 1 (fun z => mixed e (Exchange.shift i a α)
        ((W ∘ q s) - (W ∘ r s)) (X s z)) ≤ L * P.μ s ^ (-3/10 : ℝ) * P.F s :=
  measured (hr i hi) (fun s =>
    (smooth e _ ((W.contDiff.comp (hq s)).sub (W.contDiff.comp (hb s)))).continuous.comp (hx s))


/-- A variable coefficient multiplying the recovered derivative now fits
the same entry test as the other columns of the original row. -/
theorem Data.normal_entry (h : Data m P d N e t X q r K C) (a : ι) (ha : a ≠ t)
    (W : F →L[ℝ] ℝ) (ν : τ → ι) (hA : ∀ j, ContDiff ℝ ∞ (A j)) (Z : τ → F →L[ℝ] ℝ)
    (hf : ContDiff ℝ ∞ f) (πH : F →L[ℝ] F) (hB : 0 ≤ B)
    (eq : ∀ s x, Commutator.directional e a ((W ∘ q s) - (W ∘ r s)) =ᶠ[𝓝 (X s x)]
      ((f ∘ q s) - (f ∘ r s)) + Difference.row e ν (entries A (q s))
        (components Z (q s) - components Z (r s)))
    (htop : 2*s₀ d ≤ (N : ℝ)) (hn : α.length = N)
    (hg : ∀ β : List ι, β.length = N → Geometry m P d e t X q r β πH)
    (hc : ∀ j, (∀ s z, ‖A j (q s (X s z))‖ ≤ B * P.J s z) ∨
      (ν j ≠ t ∧ (∀ s z, ‖A j (q s (X s z))‖ ≤ B) ∧ ∀ v, Z j (πH v) = 0))
    (J M : F → ℝ) {D : ℝ}
    (hd : ∀ i ∈ α, ∀ s z, ‖Commutator.directional e i (M ∘ q s) (X s z)‖ ≤ D) :
    Entry m P d e t a X q r α J M W D :=
  Or.inr (Or.inr (Or.inr ⟨ha,hd,Or.inr (h.recovered a W ν hA Z hf πH hB eq htop hn hg hc)⟩))

end
end Cusp.Composition
