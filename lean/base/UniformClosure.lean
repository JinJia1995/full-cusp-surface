import PhysicalSources
import EnergyClosure

/-!
# A single order threshold and simultaneous improvement

Choose the compact range, the reference derivative bound and the
temporary radius first. The order threshold below works for every
graph with these data. At lower orders the exterior spacing constant
can be chosen after fixing the multiplier and the width.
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
variable [Fintype κ]

theorem UniformTest.order_threshold [FiniteDimensional ℝ E]
    (g : UniformTest b S K M H) (hk : IsCompact K) (hs : ∀ z ∈ K, ContDiffAt ℝ 1 S z)
    (t a : κ) (y : ι → κ) (d : ℕ) {B₁ c : ℝ} (hB : 0 ≤ B₁) (hc : 0 < c) :
    ∃ P CD, HighRange b S t a y K B₁ P CD ∧
      0 < (2 * localCost ι M H P + CD) / (2*c) ∧
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 8 * sob d ≤ N ∧
        6/5 * s₀ d + (2 * localCost ι M H P + CD) / (2*c) + 1 < 3/20 * (N : ℝ) := by
  obtain ⟨P,CD,hr⟩ := g.high_range hk hs t a y hB
  have hp := localCost_pos ι M H P
  have hd := hr.flux.nonneg
  refine ⟨P,CD,hr,by positivity,?_⟩
  obtain ⟨n,hn⟩ := exists_nat_gt ((20:ℝ)/3 *
    (6/5 * s₀ d + (2 * localCost ι M H P + CD) / (2*c) + 1))
  refine ⟨max (8 * sob d) n,fun N h => ⟨(le_max_left _ _).trans h,?_⟩⟩
  have hu : (n:ℝ) ≤ N := Nat.cast_le.mpr ((le_max_right _ _).trans h)
  linarith only [hu,hn]


variable [DecidableEq κ] [MeasurableSpace Ω] [CompactSpace Ω]
  [BorelSpace Ω] [Nonempty Ω] {m : Measure Ω} [IsFiniteMeasure m]
  {B : Finset (List κ)} {C radius v ε j c R : ℝ} {left right center : Set Ω}
variable {Jt : ℝ → Ω → ℝ} {ε₀ j₀ : ℝ}
variable {T : Type*} [TopologicalSpace T] {f : Coercive.Family T E}
  {k : Costs d N c R ε (testedCost M H)} {P CD B₀ L jδ : ℝ}
variable [CompactSpace T] [FiniteDimensional ℝ E]

namespace Window
variable (w : Window m μ J d N e t a y X q r φ ψ b S η χ l U A U₀ B C t₀ t₁ K M H)
include w

set_option maxHeartbeats 1000000 in
theorem close_from_rows (k : Costs d N c R ε (testedCost M H))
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
    (hc₁ : MeasurableSet center) (gap : k.cM = f.cM)
    (hrange : HighRange b S t a y K (radius + B₀) P CD)
    (hf : k.L = 2 * localCost ι M H P + CD)
    (hD : k.D₀ = LowTest.Point.errorConstant L H)
    (hcost : 0 ≤ L) (hδ : 0 < jδ)
    (hex : ∀ s ∈ Ico t₀ t₁, ∀ z, z ∉ center → jδ ≤ J s z)
    (ref₁ : ∀ s ∈ Ico t₀ t₁, ∀ z i, ‖directional e i r (X s z)‖ ≤ B₀)
    (bounds : ∀ v ∈ Icc t₀ t₁,
      (∀ s ∈ Icc t₀ v, stripSize m μ J d N e t X (q - r) (φ - ψ) s ≤ 1 ∧
        envelope d e (join (q - r) (φ - ψ)) X s ≤ radius) →
      ∀ τ ∈ Ico t₀ v, Nonempty (PhysicalSources m center μ J d N e t a y X q r φ ψ b S η χ l U A U₀ f k L jδ τ)) :
    ∀ τ ∈ Icc t₀ t₁, stripSize m μ J d N e t X (q - r) (φ - ψ) τ ≤ R ∧
      envelope d e (join (q - r) (φ - ψ)) X τ ≤ radius / 2 := by
  refine w.close_from_sources k hab hc motion fall ratio hj₀ hli he₀ hi scale hs hR₀ hr h0
    hsmall hL hR hoff hj hl he hc₁ gap ?_
  intro v hv tmp τ ht
  have hu : τ ∈ Ico t₀ t₁ := ⟨ht.1,ht.2.trans_le hv.2⟩
  obtain ⟨s⟩ := bounds v hv tmp τ ht
  exact ⟨w.estimates ⟨hu.1,hu.2.le⟩ hrange hf hD hcost hδ hc₁ (hex τ hu)
    (ref₁ τ hu) (tmp τ ⟨ht.1,ht.2.le⟩).2 s⟩

end Window
end
end Cusp.StripNorm
