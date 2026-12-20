import ProbeRows
import ProbeMeasure

/-!
# The lower order Q estimate before localization

One constant works simultaneously for all admissible continuous
test densities on all slices. The two inequalities on the density
and the bound on its input integral are the only restrictions.
-/
namespace Cusp.StripNorm.Setup
open MeasureTheory Slice Frame Frozen

variable {ι E κ D Ω T : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq κ] [Fintype κ] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace Ω] [MeasurableSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {m : Measure Ω} [IsFiniteMeasure m] {P : Family T Ω} {d N : ℕ}
  {e : κ → D} {t a : κ} {y : ι → κ} {X : T → Ω → D}
  {q r : T → D → Q ι E} {φ f : T → D → ℝ}
  {K W : Set (Q ι E)} {B : Finset (List κ)} {L C D₀ R L₁ : ℝ}
  {b : Normal.Symbols ι E} {l : D →L[ℝ] ℝ} {U : T → D → E} {A : E → E →L[ℝ] E} {U₀ : E}
  {S : T → Q ι E → LocalEnergy.Form E}

theorem probe_control (h : Setup m P d N e t X q r f K B L C D₀)
    (p : NormalRows.Region b K W)
    (hc : ∀ s z, AtPoint e t a y b (q s) (r s) (φ s) l (U s) A U₀ (S s) (X s z))
    (hta : a ≠ t) (hy : ∀ i, y i ≠ t)
    (hj : ∀ i, i ≠ t → ∀ s z, |SpatialHits.Jhit e i (q s) (X s z)| ≤
      R * Real.sqrt (P.J s z))
    (hL : 1 ≤ L₁)
    (hcontQ : ∀ s α, Continuous (fun z => qField e t a y b (q s) (r s) α (X s z)))
    (bounds : ∀ s z, ∃ A B : LocalEnergy.Form E, LowerBounds (b.coeff (q s (X s z))) A B
      (lineChange e t a y b (q s) (X s z)) L₁) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ s, ∀ η : Ω → ℝ, Continuous η →
      (∀ z, P.μ s ≤ η z) → (∀ z, η z ≤ P.μ s ^ ((3:ℝ)/5)) →
      (∫ z, η z * coreInput d N (P.μ s) e t (q s) (r s) (X s) z ∂m) ≤ 2 * (P.F s)^2 →
      (∫ z, η z * coreOutput d N (P.μ s) e t a y b (q s) (r s) (X s) z ∂m) ≤
        C' * (P.F s)^2 := by
  obtain ⟨C',hC',hu⟩ := probe_measure m (probeFamily m P d N e t X q r) d N e t a y b
    (fun u => q u.s) (fun u => r u.s) (fun u => X u.s) hL
    (fun u => hcontQ u.s) (fun u => bounds u.s) (fun u => u.mass)
    (fun u α => h.energy.continuous α u.s)
    (fun i => h.probe_rows p hc hta hy hj (coord i))
  exact ⟨C',hC',fun s η hη hlo hhi hm => hu ⟨s,η,hη,hlo,hhi,hm⟩⟩

end Cusp.StripNorm.Setup
