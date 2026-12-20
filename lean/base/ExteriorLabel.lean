import JointEnergy

/-!
# Lower spacing bound outside the central labels

First take the minimum of the limiting reference spacing on a closed
set away from the central label. Allow half this minimum for the
variation of the reference and a further quarter for the perturbation.
-/
namespace Cusp.StripNorm
open Set MeasureTheory Frame Weights

variable {Ω : Type*} {δ jδ : ℝ}

/-- The minimum is taken over the closed set including the two labels
of absolute value δ. If this set is empty there is no exterior condition. -/
theorem label_separation [TopologicalSpace Ω] [CompactSpace Ω] {lab g : Ω → ℝ}
    (hl : Continuous lab) (hg : Continuous g)
    (hp : ∀ z, 0 < |lab z| → 0 < g z) (hd : 0 < δ) :
    ∃ jδ : ℝ, 0 < jδ ∧ ∀ z, δ < |lab z| → 4 * jδ ≤ g z := by
  let s : Set Ω := {z | δ ≤ |lab z|}
  have hs : IsCompact s := (isClosed_le continuous_const hl.abs).isCompact
  by_cases he : s.Nonempty
  · obtain ⟨w,hw,hm⟩ := hs.exists_isMinOn he hg.continuousOn
    have hpos := hp w (hd.trans_le hw)
    refine ⟨g w / 4,div_pos hpos (by norm_num),?_⟩
    intro z hz
    have h : g w ≤ g z := hm (show z ∈ s from hz.le)
    linarith only [h]
  exact ⟨1,zero_lt_one,fun z hz => (he ⟨z,hz.le⟩).elim⟩

variable {ι E D : Type*} {r : D → Q ι E} {X : ℝ → Ω → D} {t₀ t₁ : ℝ}

theorem exterior_reference {lab g : Ω → ℝ}
    (hsep : ∀ z, δ < |lab z| → 4 * jδ ≤ g z)
    (herror : ∀ τ ∈ Ico t₀ t₁, ∀ z, g z - (r (X τ z)).2.1.1 ≤ 2 * jδ) :
    ∀ τ ∈ Ico t₀ t₁, ∀ z, δ < |lab z| → 2 * jδ ≤ (r (X τ z)).2.1.1 := by
  intro τ ht z hz
  linarith only [hsep z hz, herror τ ht z]

namespace Window

variable [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {e : κ → D} {t a : κ} {y : ι → κ} {q : D → Q ι E} {φ ψ η : D → ℝ}
  {l : D →L[ℝ] ℝ} {U : D → E} {A : E → E →L[ℝ] E} {U₀ : E} {d N : ℕ}
  [TopologicalSpace Ω] [MeasurableSpace Ω] [CompactSpace Ω] [Nonempty Ω] {m : Measure Ω}
  {χ : Ω → ℝ} {J : ℝ → Ω → ℝ} {μ : ℝ → ℝ} {b : Normal.Symbols ι E}
  {S : Q ι E → LocalEnergy.Form E} {K : Set (Q ι E)}
  {B : Finset (List κ)} {C M H : ℝ}
  (w : Window m μ J d N e t a y X q r φ ψ b S η χ l U A U₀ B C t₀ t₁ K M H)
include w

/-- The empty word controls the difference of the two spacings. -/
theorem exterior_label (lab : Ω → ℝ) (_hδ : 0 < jδ)
    (href : ∀ τ ∈ Ico t₀ t₁, ∀ z, δ < |lab z| → 2 * jδ ≤ (r (X τ z)).2.1.1) :
    ∀ τ ∈ Ico t₀ t₁, envelope d e (join (q-r) (φ-ψ)) X τ ≤ jδ →
      ∀ z, z ∉ {u | |lab u| ≤ δ} → jδ ≤ J τ z := by
  intro τ ht henv z hz
  have hn : ([] : List κ).length < 7 * sob d := by simp only [List.length_nil,sob]; omega
  have hq : ‖q (X τ z) - r (X τ z)‖ ≤ jδ :=
    (norm_fst_le _).trans (w.slab.low_iff.mp henv [] hn z)
  let v := q (X τ z) - r (X τ z)
  have hd : |(q (X τ z)).2.1.1 - (r (X τ z)).2.1.1| ≤ jδ := by
    rw [← Real.norm_eq_abs]
    exact (norm_fst_le v.2.1).trans ((norm_fst_le v.2).trans ((norm_snd_le v).trans hq))
  rw [w.spacing τ ⟨ht.1,ht.2.le⟩ z] at hd
  have h := href τ ht z (lt_of_not_ge hz)
  linarith only [h, (abs_le.mp hd).1]

end Window
end Cusp.StripNorm
