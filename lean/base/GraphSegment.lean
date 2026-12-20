import JointEnergy
import CentralMass
import StripStart

/-!
# First contact using one physical energy

The only time dependent balance inputs are the estimates for the two
actual groups of derivatives. We use a single set of constants, the
same graph fields, and a prescribed central region on all prefixes.
The cutoff comparison, entrance estimate, time continuity and the
choice of the accumulated central energy are determined by the data.
-/
namespace Cusp.StripNorm
open MeasureTheory Slice Weights Chain Frame Equivalence Set
open scoped ContDiff Topology
noncomputable section

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq ι] {b : Normal.Symbols ι E} {S : Q ι E → LocalEnergy.Form E}
  {K W : Set (Q ι E)} {M H : ℝ}
variable {κ D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {q r : D → Q ι E} {φ ψ η : D → ℝ}
  {l : D →L[ℝ] ℝ} {U : D → E} {A : E → E →L[ℝ] E} {U₀ : E}
  {x : D} {d N : ℕ}
variable {Ω : Type*} [TopologicalSpace Ω] {X : ℝ → Ω → D} {χ : Ω → ℝ}
  {t₀ t₁ τ : ℝ} {J : ℝ → Ω → ℝ} {μ : ℝ → ℝ}
variable [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω] [CompactSpace Ω]
  [BorelSpace Ω] [Nonempty Ω] {m : Measure Ω} [IsFiniteMeasure m]
  {B : Finset (List κ)} {C radius v ε j c R : ℝ} {left right center : Set Ω}
variable {Jt : ℝ → Ω → ℝ} {ε₀ j₀ : ℝ}

namespace Window
variable (w : Window m μ J d N e t a y X q r φ ψ b S η χ l U A U₀ B C t₀ t₁ K M H)
include w

omit [Nonempty Ω] in
theorem mass_cont (center : Set Ω) :
    ContinuousOn (centralMass m center μ d N e t X q r b S) (Icc t₀ t₁) :=
  centralMass_continuous m center d N e t w.slab.minimum w.slab.pos w.slab.chart
    w.graph w.ref (fun s hs z => w.test.regular _ (w.here s hs z))
    (fun s hs z => (w.metric _ (w.here s hs z)).continuousAt)

omit [CompactSpace Ω] [BorelSpace Ω] [Nonempty Ω] [IsFiniteMeasure m] in
theorem mass_nonneg (center : Set Ω) (τ : ℝ) (ht : τ ∈ Icc t₀ t₁) :
    0 ≤ centralMass m center μ d N e t X q r b S τ :=
  centralMass_nonneg m center μ d N e t X q r b S τ (w.slab.pos τ ht).le
    (fun z => form_nonneg (w.test.form _ (w.here τ ht z)))

theorem bootstrap (k : Costs d N c R ε (testedCost M H))
    (hab : t₀ ≤ t₁) (hc : 0 < c)
    (motion : Spacing.Slab J Jt μ t₀ t₁)
    (fall : ∀ τ ∈ Ico t₀ t₁, ∀ z, Jt τ z ≤ -c)
    (ratio : ∀ τ ∈ Ico t₀ t₁, ∀ z, -Jt τ z ≤ (1+1/20)*c)
    (hj₀ : 0 < j₀) (hli : ∀ z, j₀ ≤ J t₀ z) (he₀ : 0 ≤ ε₀)
    (hi : ordinary m N e X (q - r) (φ - ψ) t₀ ≤ ε₀^2)
    (scale : (1+1/j₀) * ε₀^2 ≤ ε^2) (hs : ε^2 < 1)
    (hR₀ : 0 ≤ R) (hr : R ≤ 1/2) (h0 : 0 < radius)
    (hsmall : C * B.card * ε₀ + 2 * (C * B.card * R) / c ≤ radius / 2)
    (hL : MeasurableSet left) (hR : MeasurableSet right)
    (hoff : ∀ z, z ∉ left ∪ right → χ z = 1)
    (hj : 0 < j) (hl : ∀ s ∈ Icc t₀ t₁, ∀ z ∈ left ∪ right, j ≤ J s z)
    (he : ∀ s ∈ Icc t₀ t₁, (1 + 1/j) *
      ((∫ z in left, plain N e X (fun _ => q - r) (fun _ => φ - ψ) s z ∂m) +
        (∫ z in right, plain N e X (fun _ => q - r) (fun _ => φ - ψ) s z ∂m)) ≤ ε ^ 2)
    (balances : ∀ (v : ℝ) (hv : v ∈ Icc t₀ t₁),
      (∀ s ∈ Icc t₀ v, stripSize m μ J d N e t X (q - r) (φ - ψ) s ≤ 1 ∧
        envelope d e (join (q - r) (φ - ψ)) X s ≤ radius) →
      Nonempty (Rates m μ (stripSize m μ J d N e t X (q - r) (φ - ψ)) (centralMass m center μ d N e t X q r b S)
      J Jt t ((w.patch hv).word N) k)) :
    OnStrip (List κ) (List κ) m μ J d N e t X (q - r) (φ - ψ) B C
      t₀ t₁ c (C * B.card * ε₀) radius R := by
  have hF := (w.slab.norm_from_entry hab hj₀ hli).trans
    ((mul_le_mul_of_nonneg_left hi (show 0 ≤ 1+1/j₀ by positivity)).trans scale)
  refine w.slab.start hab hj₀ hli he₀ hi (scale.trans_lt hs) hR₀ hr hc h0 hsmall ?_
  intro v hv tmp
  obtain ⟨rates⟩ := balances v hv tmp
  let h := w.matched hv tmp hF hL hR hoff hj hl he
  have incl (s : ℝ) (ht : s ∈ Icc t₀ v) : s ∈ Icc t₀ t₁ := ⟨ht.1,ht.2.trans hv.2⟩
  have leftOpen (s : ℝ) (ht : s ∈ Ico t₀ v) : s ∈ Ico t₀ t₁ := ⟨ht.1,ht.2.trans_le hv.2⟩
  have motion' : Spacing.Slab J Jt μ t₀ v :=
    ⟨motion.joint,motion.speed,fun s ht => motion.deriv s (leftOpen s ht),
      fun s ht => motion.least s (incl s ht)⟩
  have init : μ t₀ ≤ 1 :=
    (w.slab.lower t₀ ⟨le_rfl,hab⟩ (Classical.arbitrary Ω)).trans (w.slab.upper t₀ ⟨le_rfl,hab⟩ _)
  refine ⟨h.segment k rates hv.1 hc motion' init (fun s ht => w.slab.jpos s (incl s ht))
    (fun s ht => fall s (leftOpen s ht)) (fun s ht => ratio s (leftOpen s ht))
    ((w.mass_cont center).mono (Icc_subset_Icc_right hv.2))
    (fun s ht => w.mass_nonneg center s (incl s ht)),rfl,rfl,fun _ _ => rfl⟩

end Window
end
end Cusp.StripNorm
