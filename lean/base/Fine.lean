import FirstHit
import Sharp
import Restriction

/-!
# Fine estimate for a row at the last order

The only input that distinguishes coefficients in different rows is the
first-derivative alternative in First. The projection πH embeds the H
components back into the space of all state and geometry variables.
-/
namespace Cusp.Composition
open MeasureTheory Slice Chain Weights
open scoped ContDiff
noncomputable section

variable {T Ω ι τ E F : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
  [CompactSpace Ω] [BorelSpace Ω] [DecidableEq ι] [Fintype ι] [Fintype τ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {m : Measure Ω} [IsFiniteMeasure m] {P : Family T Ω} {d N : ℕ} {e : ι → E} {t : ι}
  {X : T → Ω → E} {q r : T → E → F} {K : Set F} {C B : ℝ} {α : List ι}
  {ν : τ → ι} {A : τ → F → ℝ} {Z : τ → F →L[ℝ] ℝ} {f : F → ℝ}

omit [MeasurableSpace Ω] [CompactSpace Ω] [BorelSpace Ω] in
theorem adjusted_order (P : Family T Ω) (d n p : ℕ) {a b : ℝ} (hab : a ≤ b) (s : T) :
    Selection.adjusted P d n p a s ≤ Selection.adjusted P d n p b s :=
  div_le_div_of_nonneg_left (Slice.positive P d n p s).le
    (Real.rpow_pos_of_pos (P.pos s) b) (Real.rpow_le_rpow_of_exponent_ge (P.pos s) (P.small s) hab)

def corrected (e : ι → E) (t : ι) (ν : τ → ι) (α : List ι)
    (A : τ → F → ℝ) (Z : τ → F →L[ℝ] ℝ) (f : F → ℝ) (πH : F →L[ℝ] F) (u v : E → F)
    (x : E) :=
  source e ν α A Z f u v x + timeTerm e t ν α A Z u v x - limited e ν α A Z f πH u v x

/-- The complementary component is estimated with no density. Only the
argument of the first differential is projected. -/
def Geometry (m : Measure Ω) (P : Family T Ω) (d : ℕ) (e : ι → E) (t : ι)
    (X : T → Ω → E) (q r : T → E → F) (α : List ι) (πH : F →L[ℝ] F) :=
  Control m (Selection.flat P) (Slice.weight P d α.length (α.count t))
    (fun s x => mixed e α (q s - r s) (X s x) - πH (mixed e α (q s - r s) (X s x)))

theorem Data.fine_control (h : Data m P d N e t X q r K C) (ν : τ → ι)
    (hA : ∀ j, ContDiff ℝ ∞ (A j)) (Z : τ → F →L[ℝ] ℝ)
    (hf : ContDiff ℝ ∞ f) (πH : F →L[ℝ] F) (hB : 0 ≤ B)
    (bg : ∀ j (β : List ι), β.length ≤ N+1 → ∀ s x, ‖mixed e β (Z j ∘ r s) (X s x)‖ ≤ B)
    (ba : ∀ j s x, ‖mixed e α (A j ∘ r s) (X s x)‖ ≤ B)
    (dz : ∀ j s x, ‖directional e (ν j) (Z j ∘ q s) (X s x)‖ ≤ B)
    (hn : α.length = N) (htop : 2*s₀ d ≤ (N : ℝ))
    (hs : First m P d e t X q r ν α A Z B) (hg : Geometry m P d e t X q r α πH) :
    Control m (Selection.flat P) (Selection.adjusted P d N (α.count t) (-3/10))
      (fun s x => corrected e t ν α A Z f πH (q s) (r s) (X s x)) := by
  have hw (s : T) := (Selection.adjusted_pos P d N (α.count t) (-3/10) s).le
  have main := (h.sharp ν hA Z hf hB bg ba dz hn htop).relax
    (adjusted_order P d N (α.count t) (a := -3/10) (by norm_num))
  have single : Control m (Selection.flat P) (Selection.adjusted P d N (α.count t) (-3/10))
      (fun s x => FineRow.single e ν α A Z (q s) (r s) (X s x) +
        timeTerm e t ν α A Z (q s) (r s) (X s x)) := by
    refine (h.first ν hA Z hn htop hB hs).of_eq ?_
    intro s x
    simp only [FineRow.single, Pi.neg_apply, Finset.sum_apply]
    rfl
  have projected := h.restricted ν hA Z hf πH hB dz hg
  have hw' (s : T) : Selection.adjusted P d N (α.count t) (-3/10) s ≤
      Slice.weight P d α.length (α.count t) s := by
    rw [hn]
    simpa only [Selection.adjusted, Real.rpow_zero, div_one] using
      adjusted_order P d N (α.count t) (a := -3/10) (b := 0) (by norm_num) s
  refine ((main.add single hw).add (projected.relax hw') hw).of_eq ?_
  intro s x
  unfold corrected
  abel

theorem Data.fine (h : Data m P d N e t X q r K C) (ν : τ → ι)
    (hA : ∀ j, ContDiff ℝ ∞ (A j)) (Z : τ → F →L[ℝ] ℝ)
    (hf : ContDiff ℝ ∞ f) (πH : F →L[ℝ] F) (hB : 0 ≤ B)
    (bg : ∀ j (β : List ι), β.length ≤ N+1 → ∀ s x, ‖mixed e β (Z j ∘ r s) (X s x)‖ ≤ B)
    (ba : ∀ j s x, ‖mixed e α (A j ∘ r s) (X s x)‖ ≤ B)
    (dz : ∀ j s x, ‖directional e (ν j) (Z j ∘ q s) (X s x)‖ ≤ B)
    (hn : α.length = N) (htop : 2*s₀ d ≤ (N : ℝ))
    (hs : First m P d e t X q r ν α A Z B) (hg : Geometry m P d e t X q r α πH) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s, Slice.weight P d N (α.count t) s *
      Exchange.size m 1 (corrected e t ν α A Z f πH (q s) (r s) ∘ X s) ≤
        L * P.μ s ^ (-3/10 : ℝ) * P.F s := by
  refine measured (h.fine_control ν hA Z hf πH hB bg ba dz hn htop hs hg) ?_
  intro s
  exact (((source_smooth e ν α hA Z hf (h.state s) (h.ref s)).continuous.add
    (timeTerm_continuous e t ν α hA Z (h.state s) (h.ref s))).sub
      (limited_continuous e ν α hA Z hf πH (h.state s) (h.ref s))).comp (h.cont s)

/-- One common constant for the full last order of the row. -/
theorem Data.fine_all (h : Data m P d N e t X q r K C) (ν : τ → ι)
    (hA : ∀ j, ContDiff ℝ ∞ (A j)) (Z : τ → F →L[ℝ] ℝ)
    (hf : ContDiff ℝ ∞ f) (πH : F →L[ℝ] F) (hB : 0 ≤ B)
    (bg : ∀ j (β : List ι), β.length ≤ N+1 → ∀ s x, ‖mixed e β (Z j ∘ r s) (X s x)‖ ≤ B)
    (ba : ∀ α : List ι, α.length = N → ∀ j s x, ‖mixed e α (A j ∘ r s) (X s x)‖ ≤ B)
    (dz : ∀ j s x, ‖directional e (ν j) (Z j ∘ q s) (X s x)‖ ≤ B)
    (htop : 2*s₀ d ≤ (N : ℝ))
    (hs : ∀ α : List ι, α.length = N → First m P d e t X q r ν α A Z B)
    (hg : ∀ α : List ι, α.length = N → Geometry m P d e t X q r α πH) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ α : List ι, α.length = N → ∀ s,
      Slice.weight P d N (α.count t) s *
        Exchange.size m 1 (corrected e t ν α A Z f πH (q s) (r s) ∘ X s) ≤
          L * (P.μ s ^ (-3/10 : ℝ) * P.F s) := by
  let V (α : List ι) (s : T) := if α.length = N then
    Slice.weight P d N (α.count t) s *
      Exchange.size m 1 (corrected e t ν α A Z f πH (q s) (r s) ∘ X s) else 0
  have hb (s : T) := mul_nonneg (Real.rpow_pos_of_pos (P.pos s) (-3/10 : ℝ)).le (P.nonneg s)
  have ht := uniform_words (N := N) hb V (by
    intro α _
    by_cases hn : α.length = N
    · simpa only [V, if_pos hn, mul_assoc] using
        h.fine ν hA Z hf πH hB bg (ba α hn) dz hn htop (hs α hn) (hg α hn)
    · exact ⟨0, le_rfl, fun s => by simp [V,hn]⟩)
  obtain ⟨L,hL,he⟩ := ht
  exact ⟨L,hL,fun α hn s => by simpa only [V,if_pos hn] using he α hn.le s⟩

end
end Cusp.Composition
