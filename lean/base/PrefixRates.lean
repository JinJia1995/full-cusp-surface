import UniformClosure

/-!
# A comparison on provisional intervals

Use the bounds on the speed and the exterior spacing only at points
of a prefix on which the low norm is small. The spacing and its
derivative need no global comparison with the reference speed.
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
variable {T : Type*} [TopologicalSpace T] {f : Coercive.Family T E}
  {k : Costs d N c R ε (testedCost M H)} {P CD B₀ L jδ : ℝ}
variable [FiniteDimensional ℝ E] {D₀ width : ℝ}

namespace Window
variable (w : Window m μ J d N e t a y X q r φ ψ b S η χ l U A U₀ B C t₀ t₁ K M H)
  {Lv Bf Br : ℝ}
include w
variable [CompactSpace T]

set_option maxHeartbeats 1400000 in
theorem close_on_prefixes (k : Costs d N c R ε (testedCost M H))
    (hab : t₀ ≤ t₁) (hc : 0 < c)
    (motion : Spacing.Slab J Jt μ t₀ t₁)
    (fall : ∀ τ ∈ Ico t₀ t₁, envelope d e (join (q - r) (φ - ψ)) X τ ≤ radius →
      ∀ z, Jt τ z ≤ -c)
    (ratio : ∀ τ ∈ Ico t₀ t₁, envelope d e (join (q - r) (φ - ψ)) X τ ≤ radius →
      ∀ z, -Jt τ z ≤ (1+1/20)*c)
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
    (hex : ∀ s ∈ Ico t₀ t₁, envelope d e (join (q - r) (φ - ψ)) X s ≤ radius →
      ∀ z, z ∉ center → jδ ≤ J s z)
    (ref₁ : ∀ s ∈ Ico t₀ t₁, ∀ z i, ‖directional e i r (X s z)‖ ≤ B₀)
    (bounds : ∀ v ∈ Icc t₀ t₁,
      (∀ s ∈ Icc t₀ v, stripSize m μ J d N e t X (q - r) (φ - ψ) s ≤ 1 ∧
        envelope d e (join (q - r) (φ - ψ)) X s ≤ radius) →
      ∀ τ ∈ Ico t₀ v, Nonempty (PhysicalSources m center μ J d N e t a y X q r φ ψ b S η χ l U A U₀ f k L jδ τ)) :
    ∀ τ ∈ Icc t₀ t₁, stripSize m μ J d N e t X (q - r) (φ - ψ) τ ≤ R ∧
      envelope d e (join (q - r) (φ - ψ)) X τ ≤ C * B.card * ε₀ + 2 * (C * B.card * R) / c := by
  have hF := (w.slab.norm_from_entry hab hj₀ hli).trans
    ((mul_le_mul_of_nonneg_left hi (show 0 ≤ 1+1/j₀ by positivity)).trans scale)
  have improved : ∀ τ ∈ Icc t₀ t₁, stripSize m μ J d N e t X (q - r) (φ - ψ) τ ≤ R ∧
      envelope d e (join (q - r) (φ - ψ)) X τ ≤ C * B.card * ε₀ + 2 * (C * B.card * R) / c := by
    refine OnStrip.closes (Λ := List κ) (Ξ := List κ) (w.slab.start hab hj₀ hli he₀ hi (scale.trans_lt hs)
      hR₀ hr hc h0 hsmall ?_)
    intro v hv tmp
    let patch := w.patch hv
    let h := w.matched hv tmp hF hL hR hoff hj hl he
    have incl (s : ℝ) (ht : s ∈ Icc t₀ v) : s ∈ Icc t₀ t₁ := ⟨ht.1,ht.2.trans hv.2⟩
    have op (s : ℝ) (ht : s ∈ Ico t₀ v) : s ∈ Ico t₀ t₁ := ⟨ht.1,ht.2.trans_le hv.2⟩
    have low (s : ℝ) (ht : s ∈ Ico t₀ v) := (tmp s ⟨ht.1,ht.2.le⟩).2
    have motion' : Spacing.Slab J Jt μ t₀ v :=
      ⟨motion.joint,motion.speed,fun s ht => motion.deriv s (op s ht),
        fun s ht => motion.least s (incl s ht)⟩
    have init : μ t₀ ≤ 1 :=
      (w.slab.lower t₀ ⟨le_rfl,hab⟩ (Classical.arbitrary Ω)).trans (w.slab.upper t₀ ⟨le_rfl,hab⟩ _)
    have rates : Rates m μ (stripSize m μ J d N e t X (q - r) (φ - ψ))
        (centralMass m center μ d N e t X q r b S) J Jt t (patch.word N) k := by
      refine patch.rates (a := a) (y := y) (l := l) (U := U) (A := A) (U₀ := U₀)
        hc₁ gap (fun s ht => (w.slab.pos s (incl s ⟨ht.1,ht.2.le⟩)).le)
        (fun s ht => w.spacing s (incl s ht)) motion'.deriv ?_
      intro τ ht
      let source := Classical.choice (bounds v hv tmp τ ht)
      exact w.estimates (incl τ ⟨ht.1,ht.2.le⟩) hrange hf hD hcost hδ hc₁
        (hex τ (op τ ht) (low τ ht)) (ref₁ τ (op τ ht)) (low τ ht) source
    exact ⟨h.segment k rates hv.1 hc motion' init (fun s ht => w.slab.jpos s (incl s ht))
      (fun s ht => fall s (op s ht) (low s ht))
      (fun s ht => ratio s (op s ht) (low s ht))
      ((w.mass_cont center).mono (Icc_subset_Icc_right hv.2))
      (fun s ht => w.mass_nonneg center s (incl s ht)),rfl,rfl,fun _ _ => rfl⟩
  exact improved

end Window
end
end Cusp.StripNorm
