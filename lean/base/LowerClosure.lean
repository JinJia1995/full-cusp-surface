import LocalClosure
import CoreWindow
import PairLift

/-!
# Simultaneous energy improvement from coefficient bounds

The initial window has zero multiplier. The constant controlling
the central source is fixed before choosing the actual multiplier,
the central set and the lower bound for the spacing on its complement.
The bootstrap radius ρ can then be decreased without changing Γ.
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
variable (w : Window m μ J d N e t a y X q r φ ψ b S (fun _ => 0) χ l U A U₀ B C t₀ t₁ K M H)
  {Lv Bf Br : ℝ}
include w
variable [CompactSpace T]

set_option maxHeartbeats 2200000 in
theorem close_from_coefficients
    (hd : 2 ≤ d) (hN : 2 * s₀ d ≤ (N : ℝ))
    (p : NormalRows.Region b K W) (hv : Convex ℝ K) (hradius : radius ≤ p.radius)
    (there : ∀ s ∈ Icc t₀ t₁, ∀ z, r (X s z) ∈ K)
    (hta : a ≠ t) (hy : ∀ i, y i ≠ t)
    (hp : ∀ τ ∈ Icc t₀ t₁, ∀ z, AtPoint e t a y b q r φ l U A U₀ S (X τ z))
    (href : ∀ τ ∈ Icc t₀ t₁, ∀ z, Frozen.LabelReference e t a b r ψ (X τ z))
    (hψ : ∀ τ ∈ Icc t₀ t₁, ∀ z i, mixed e [y i] ψ =ᶠ[𝓝 (X τ z)] fun u => (r u).2.1.2 i)
    (hD : 0 ≤ D₀)
    (emb : ∀ s ∈ Icc t₀ t₁, ∀ α : List κ, α.length + sob d ≤ N → ∀ z,
      ‖mixed e α (q-r) (X s z)‖ ≤ D₀ *
        ∑ β ∈ B, Exchange.size m 1 (fun u => mixed e β (mixed e α (q-r)) (X s u)))
    (hj : 0 < j) (hw : 0 < width)
    (seg : ∀ τ ∈ Icc t₀ t₁, ∀ z, J τ z < j → ∀ i, i ≠ t →
      ∀ u ∈ Icc (-width) width, ∃ z', SpacingMatch e i (fun v => (q v).2.1.1)
        (X τ z + u • e i) (X τ z'))
    (range : HighRange b S t a y K (radius + B₀) P CD)
    (ref₁ : ∀ s ∈ Ico t₀ t₁, ∀ z i, ‖directional e i r (X s z)‖ ≤ B₀)
    (hab : t₀ ≤ t₁) (hc : 0 < c)
    (motion : Spacing.Slab J Jt μ t₀ t₁)
    (fall : ∀ τ ∈ Ico t₀ t₁, envelope d e (join (q - r) (φ - ψ)) X τ ≤ radius →
      ∀ z, Jt τ z ≤ -c)
    (ratio : ∀ τ ∈ Ico t₀ t₁, envelope d e (join (q - r) (φ - ψ)) X τ ≤ radius →
      ∀ z, -Jt τ z ≤ (1+1/20)*c)
    (hj₀ : 0 < j₀) (hli : ∀ z, j₀ ≤ J t₀ z)
    (hL : MeasurableSet left) (hR : MeasurableSet right)
    (hoff : ∀ z, z ∉ left ∪ right → χ z = 1)
    (hl : ∀ s ∈ Icc t₀ t₁, ∀ z ∈ left ∪ right, j ≤ J s z)
    {face : ι → Ω → Ω → Prop} (cut : Ω → ℝ) (hcut : Continuous cut)
    (off : ∀ z, z ∉ left ∪ right → cut z = 0)
    (law : StripIntegration m e a y X χ cut t₀ t₁ face)
    (periodic : Periodic face e q r X t₀ t₁) :
    ∃ Γ : ℝ, 0 ≤ Γ ∧ ∀ {center : Set Ω} {L jδ ρ : ℝ} {η : D → ℝ},
    ρ ≤ radius →
    MeasurableSet center → 0 ≤ L → 0 < jδ →
    (∀ s ∈ Ico t₀ t₁, envelope d e (join (q - r) (φ - ψ)) X s ≤ ρ → ∀ z, z ∉ center → jδ ≤ J s z) →
    (∀ s ∈ Icc t₀ t₁, ∀ z, ContDiffAt ℝ 1 η (X s z)) →
    (∀ s ∈ Icc t₀ t₁, ∀ z, η (X s z) ^ 2 * M * H ^ 2 ≤ 1/4) →
    ∃ A₂ W₁ : ℝ, 0 ≤ A₂ ∧ 0 ≤ W₁ ∧ ∀ {R ε ε₀ : ℝ} (k : Costs d N c R ε (testedCost M H)),
    0 ≤ ε₀ → ordinary m N e X (q - r) (φ - ψ) t₀ ≤ ε₀^2 →
    A₂ ≤ k.A → (1+1/j₀) * ε₀^2 ≤ ε^2 → ε^2 < 1 → 0 ≤ R → R ≤ 1/2 → 0 < ρ →
    C * B.card * ε₀ + 2 * (C * B.card * R) / c ≤ ρ / 2 →
    (∀ s ∈ Icc t₀ t₁, (1 + 1/j) *
      ((∫ z in left, plain N e X (fun _ => q - r) (fun _ => φ - ψ) s z ∂m) +
        (∫ z in right, plain N e X (fun _ => q - r) (fun _ => φ - ψ) s z ∂m)) ≤ ε ^ 2) →
    k.cM = f.cM → k.L = 2 * localCost ι M H P + CD →
    k.D₀ = LowTest.Point.errorConstant L H →
    2 * L * H ≤ k.A₀ → Γ ≤ k.G →
    volumeCost ι L H k.ν k.δ jδ 1 * testedCost M H + W₁ ≤ k.B →
    (∀ v ∈ Icc t₀ t₁,
      (∀ s ∈ Icc t₀ v, stripSize m μ J d N e t X (q - r) (φ - ψ) s ≤ 1 ∧
        envelope d e (join (q - r) (φ - ψ)) X s ≤ ρ) →
      ∀ τ ∈ Ico t₀ v, LowerConditions center d N e t a y X q r φ b S η χ l U A U₀ f k L τ) →
    ∀ τ ∈ Icc t₀ t₁, stripSize m μ J d N e t X (q - r) (φ - ψ) τ ≤ R ∧
      envelope d e (join (q - r) (φ - ψ)) X τ ≤ C * B.card * ε₀ + 2 * (C * B.card * R) / c := by
  obtain ⟨L₁,Ce,Cq,hL₁,hE,hQ,hparts⟩ := w.core_window (radius := radius) hd hN p hv
    there hta hy hp href hD emb hj hw seg
  refine ⟨mqCost L₁ H ^ 2 * Cq,mul_nonneg (sq_nonneg _) hQ,?_⟩
  intro center L jδ ρ η hρ hc₁ hcost hδ hex hη hη₀
  have w' : Window m μ J d N e t a y X q r φ ψ b S η χ l U A U₀ B C t₀ t₁ K M H :=
    { w with multiplier := hη, small := hη₀ }
  have range' : HighRange b S t a y K (ρ + (radius+B₀-ρ)) P CD := by
    rw [show ρ + (radius+B₀-ρ) = radius+B₀ by ring]
    exact range
  have ref' (s : ℝ) (hs : s ∈ Ico t₀ t₁) (z : Ω) (i : κ) :
      ‖directional e i r (X s z)‖ ≤ radius+B₀-ρ :=
    (ref₁ s hs z i).trans (by linarith only [hρ])
  obtain ⟨A₂,W₀,hA,hW,hclose⟩ := w'.close_from_local (f := f) hd hN p hv (hρ.trans hradius) there hta
    hy hp href hψ hD emb hj hw seg range' ref' hab hc motion
    (fun s ht hz => fall s ht (hz.trans hρ)) (fun s ht hz => ratio s ht (hz.trans hρ)) hj₀ hli
    hL hR hoff hl cut hcut off law periodic hc₁ hcost hδ hex
  have hpay : 0 ≤ ((lowWords κ N).card : ℝ) * ((lowerProductCost ι L₁ + outerCost ι L₁ jδ) * (3 + Ce + (Fintype.card ι : ℝ))) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg
      (add_nonneg (lowerProductCost_nonneg ι hL₁) (outerCost_nonneg ι hL₁ hδ))
      (add_nonneg (add_nonneg (by norm_num) hE) (Nat.cast_nonneg _)))
  refine ⟨A₂,W₀ + _,hA,add_nonneg hW hpay,?_⟩
  intro R ε ε₀ k he₀ hi cost scale hs hR₀ hR₁ h0 hsmall he gap hf hD₃ ha hg hbudget bounds
  refine hclose k he₀ hi cost scale hs hR₀ hR₁ h0 hsmall he gap hf hD₃ ?_
  intro v hv' tmp τ ht
  have ht' : τ ∈ Ico t₀ t₁ := ⟨ht.1,ht.2.trans_le hv'.2⟩
  have ht₁ : τ ∈ Icc t₀ t₁ := ⟨ht.1,ht'.2.le⟩
  obtain ⟨hF,hz⟩ := tmp τ ⟨ht.1,ht.2.le⟩
  obtain ⟨hb,her,hq⟩ := hparts τ ht₁ hF (hz.trans hρ)
  exact w'.local_from_q k ht₁ hy hc₁ hδ (hex τ ht' hz) hL₁ hE hb her (hq center hc₁)
    ha hg (by linarith only [hbudget]) (bounds v hv' tmp τ ht)

end Window
end
end Cusp.StripNorm
