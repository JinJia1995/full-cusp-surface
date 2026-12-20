import UniformFine
import RoughSlice
import RoughSource
import UniformValue

/-!
# Uniform estimates for the value and top state equations

The constants are common to every member of the family. Only the
estimate for the corrected equations uses the spacing derivative
bound and the normal inverse. Both the rough equation and the value
equation use the original coefficients on the compact set.
-/
namespace Cusp.StripNorm.Setup
open MeasureTheory Slice Frame Frozen Weights Chain
open scoped ContDiff Topology
noncomputable section

variable {ι E κ D Ω T : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq κ] [Fintype κ] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace Ω] [MeasurableSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {m : Measure Ω} [IsFiniteMeasure m] {P : Family T Ω} {d N : ℕ}
  {e : κ → D} {t a : κ} {y : ι → κ} {X : T → Ω → D}
  {q r : T → D → Q ι E} {φ ψ : T → D → ℝ}
  {K W : Set (Q ι E)} {B : Finset (List κ)} {L C D₀ R : ℝ}
  {b : Normal.Symbols ι E} {l : D →L[ℝ] ℝ} {U : T → D → E} {A : E → E →L[ℝ] E} {U₀ : E}
  {S : T → Q ι E → LocalEnergy.Form E}

theorem rough_moments (h : Setup m P d N e t X q r (fun s => φ s - ψ s) K B L C D₀)
    (p : NormalRows.Region b K W)
    (hc : ∀ s z, AtPoint e t a y b (q s) (r s) (φ s) l (U s) A U₀ (S s) (X s z))
    (hr : ReferenceBounds e t a y b X r N) (χ : T → Ω → ℝ) :
    ∃ Br, 0 ≤ Br ∧ ∀ s, RoughMoment m d N t (P.μ s) (P.F s) Br
      (fun α z => (hc s z).jet (ψ s) α (χ s z)
        (rows e t a y b (q s) (r s) (X s z) α)) := by
  let j := fun s => fun α z => (hc s z).jet (ψ s) α (χ s z)
        (rows e t a y b (q s) (r s) (X s z) α)
  have hx (i : OutIndex ι E) : ∃ R : ℝ, 0 ≤ R ∧ ∀ α : List κ, α.length = N → ∀ s,
      Continuous (fun z => coord i (roughPack (j s α z))) ∧
      Exchange.weight (P.μ s) (s₀ d) t α *
        Exchange.size m 1 (fun z => coord i (roughPack (j s α z))) ≤
          R * (P.μ s) ^ (-(4 : ℝ)/5) * P.F s := by
    obtain ⟨R,hR,hu⟩ := rough_slice (h.data p.compact) p.domain p.inside p.smooth a y
      (coord i) hr.jet
    refine ⟨R,hR,fun α hn s => ?_⟩
    have he : (fun z => coord i (roughPack (j s α z))) =
        Composition.source e Prod.fst α (roughEntry b t a y (coord i)) component
          (coord i ∘ roughForcing b) (q s) (r s) ∘ X s :=
      funext fun z => rough_eq (hc s z) (h.regular_near p s z) (coord i) (ψ s) α (χ s z)
    rw [he]
    exact hu α hn s
  obtain ⟨Br,hB,hg⟩ := rough_family m P d N t j hx
  exact ⟨Br,hB,fun s α hn => hg α hn s⟩

theorem commuted_moments [Nonempty Ω] (h : Setup m P d N e t X q r (fun s => φ s - ψ s) K B L C D₀)
    (p : NormalRows.Region b K W)
    (hc : ∀ s z, AtPoint e t a y b (q s) (r s) (φ s) l (U s) A U₀ (S s) (X s z))
    (hta : a ≠ t) (hy : ∀ i, y i ≠ t) (hL : L ≤ p.radius)
    (hj : ∀ i, i ≠ t → ∀ s z, |SpatialHits.Jhit e i (q s) (X s z)| ≤ R * Real.sqrt (P.J s z))
    (hr : ReferenceBounds e t a y b X r N) (χ : T → Ω → ℝ) :
    ∃ Lv Bf Br : ℝ, 0 ≤ Lv ∧ 0 ≤ Bf ∧ 0 ≤ Br ∧ ∀ s,
      (∀ β : List κ, β.length ≤ N →
        Exchange.weight (P.μ s) (s₀ d) t β * Exchange.size m (P.J s)
          (fun z => mixed e β ((ValueRate.rhs b ∘ q s) - (ValueRate.rhs b ∘ r s)) (X s z)) ≤
            Lv * P.F s) ∧
      FineMoment m d N t (P.μ s) (P.F s) Bf
        (fun α z => (hc s z).jet (ψ s) α (χ s z)
        (rows e t a y b (q s) (r s) (X s z) α)) ∧
      RoughMoment m d N t (P.μ s) (P.F s) Br
        (fun α z => (hc s z).jet (ψ s) α (χ s z)
        (rows e t a y b (q s) (r s) (X s z) α)) := by
  have hf : ContDiffOn ℝ ∞ (ValueRate.rhs b) W :=
    fun z hz => (ValueRate.rhs_smooth (p.smooth z hz)).contDiffWithinAt
  obtain ⟨Lv,hl,hv⟩ := (h.data p.compact).uniform_local p.domain p.inside hf
  obtain ⟨Bf,hf,h₁⟩ := h.fine_moments p hc hta hy hL hj hr χ
  obtain ⟨Br,hg,h₂⟩ := h.rough_moments p hc hr χ
  exact ⟨Lv,Bf,Br,hl,hf,hg,fun s => ⟨fun β hn => hv β hn s, h₁ s, h₂ s⟩⟩

end
end Cusp.StripNorm.Setup
