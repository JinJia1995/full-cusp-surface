import StripNorm

/-!
# The continuous maximum of the low derivatives

There are finitely many direction words below the threshold 7 sob(d).
For each word, compactness of the spatial slice gives an attained
maximum. Joint continuity makes this maximum continuous in time.
The maximizing label and the maximizing word may both change with time.
-/
namespace Cusp.StripNorm
open Set Chain Weights
open scoped ContDiff
noncomputable section

variable {κ D E Ω : Type*} [Fintype κ] [DecidableEq κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem low_words_nonempty (κ : Type*) [Fintype κ] [DecidableEq κ] (d : ℕ) :
    (words κ (7 * sob d - 1)).Nonempty :=
  ⟨[], mem_words.mpr (Nat.zero_le _)⟩

theorem low_word_iff (d : ℕ) (γ : List κ) :
    γ ∈ words κ (7 * sob d - 1) ↔ γ.length < 7 * sob d := by
  rw [mem_words]
  unfold sob
  omega

/-- Take the spatial maximum first and then the finite maximum over words.
The empty word includes the value of the field. -/
def envelope (d : ℕ) (e : κ → D) (v : D → E) (X : ℝ → Ω → D) (s : ℝ) : ℝ :=
  (words κ (7 * sob d - 1)).sup' (low_words_nonempty κ d)
    (fun γ => sSup ((fun z => ‖mixed e γ v (X s z)‖) '' univ))

variable [TopologicalSpace Ω] [CompactSpace Ω] {v : D → E} {X : ℝ → Ω → D}

theorem envelope_cont (d : ℕ) (e : κ → D) (hv : ContDiff ℝ ∞ v)
    (hX : Continuous (Function.uncurry X)) : Continuous (envelope d e v X) := by
  refine Continuous.finset_sup'_apply
    (f := fun γ s => sSup ((fun z => ‖mixed e γ v (X s z)‖) '' univ))
    (low_words_nonempty κ d) ?_
  intro γ _
  exact isCompact_univ.continuous_sSup (f := fun s z => ‖mixed e γ v (X s z)‖)
    (((Composition.smooth e γ hv).continuous.comp hX).norm)

variable [Nonempty Ω]

theorem envelope_attained (d : ℕ) (e : κ → D) (hv : ContDiff ℝ ∞ v)
    (hX : Continuous (Function.uncurry X)) (s : ℝ) :
    ∃ γ : List κ, γ.length < 7 * sob d ∧
      ∃ z, envelope d e v X s = ‖mixed e γ v (X s z)‖ := by
  obtain ⟨γ,hγ,he⟩ := Finset.exists_mem_eq_sup' (low_words_nonempty κ d)
    (fun γ => sSup ((fun z => ‖mixed e γ v (X s z)‖) '' univ))
  have hs : Continuous (X s) := hX.comp (continuous_const.prodMk continuous_id)
  obtain ⟨z,_,hz⟩ := isCompact_univ.exists_sSup_image_eq univ_nonempty
    (((Composition.smooth e γ hv).continuous.comp hs).norm.continuousOn)
  exact ⟨γ,(low_word_iff d γ).mp hγ,z,he.trans hz⟩

theorem envelope_le (d : ℕ) (e : κ → D) (hv : ContDiff ℝ ∞ v)
    (hX : Continuous (Function.uncurry X)) {s L : ℝ} :
    envelope d e v X s ≤ L ↔
      ∀ γ : List κ, γ.length < 7 * sob d → ∀ z, ‖mixed e γ v (X s z)‖ ≤ L := by
  constructor
  · intro h γ hγ z
    have hs : Continuous (X s) := hX.comp (continuous_const.prodMk continuous_id)
    have hb := isCompact_univ.bddAbove_image
      (((Composition.smooth e γ hv).continuous.comp hs).norm.continuousOn)
    rw [envelope, Finset.sup'_le_iff] at h
    exact (le_csSup hb (mem_image_of_mem _ (mem_univ z))).trans (h γ ((low_word_iff d γ).mpr hγ))
  · intro h
    obtain ⟨γ,hγ,z,he⟩ := envelope_attained d e hv hX s
    exact he.trans_le (h γ hγ z)

theorem envelope_nonneg (d : ℕ) (e : κ → D) (hv : ContDiff ℝ ∞ v)
    (hX : Continuous (Function.uncurry X)) (s : ℝ) : 0 ≤ envelope d e v X s := by
  obtain ⟨γ,_,z,he⟩ := envelope_attained d e hv hX s
  rw [he]
  exact norm_nonneg _

end
end Cusp.StripNorm
