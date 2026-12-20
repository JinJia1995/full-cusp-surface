import LabelCenter
import LabelSmall
import CostScale
import ExteriorLabel
import LowerClosure

/-!
# Closing the two energy estimates with a multiplier chosen on the label line

The larger radius fixes the commutator bounds. We choose the multiplier,
then use separation of the limiting reference spacing to shrink the
bootstrap radius. The entrance and side tolerances are chosen last.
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

set_option maxHeartbeats 3400000 in
theorem close_with_label
    (hd : 2 ≤ d) (hN : 2 * s₀ d ≤ (N : ℝ))
    (p : NormalRows.Region b K W) (hv : Convex ℝ K) (hradius : radius ≤ p.radius)
    (inside : ∀ s ∈ Icc t₀ t₁, ∀ z, r (X s z) ∈ interior K)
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
    (hplane : ∀ s ∈ Icc t₀ t₁, ∀ z, let D := (mixed e [t] r (X s z)).2.1.1
      c + c/50 ≤ -D ∧ -D ≤ (1+1/20)*c - c/50)
    (hj₀ : 0 < j₀) (hli : ∀ z, j₀ ≤ J t₀ z)
    (hL : MeasurableSet left) (hR : MeasurableSet right)
    (hoff : ∀ z, z ∉ left ∪ right → χ z = 1)
    (hl : ∀ s ∈ Icc t₀ t₁, ∀ z ∈ left ∪ right, j ≤ J s z)
    {face : ι → Ω → Ω → Prop} (cut : Ω → ℝ) (hcut : Continuous cut)
    (off : ∀ z, z ∉ left ∪ right → cut z = 0)
    (law : StripIntegration m e a y X χ cut t₀ t₁ face)
    (periodic : Periodic face e q r X t₀ t₁)
    (horder : 6/5 * s₀ d + (2 * localCost ι M H P + CD)/(2*c) + 1 < 3/20 * (N:ℝ))
    (hr : 0 < radius) (hrc : radius ≤ c/50)
    (lift : ∀ u ∈ interior K, MetricLift b S f u)
    (π : D →L[ℝ] ℝ) (a₀ : ℝ) (lab : Ω → ℝ)
    (hπt : π (e t) = 0) (hπa : π (e a) = 1)
    (hπ : ∀ τ ∈ Icc t₀ t₁, ∀ z, π (X τ z) - a₀ = lab z)
    (hlab : Continuous lab)
    {rχ : ℝ} (hrχ : 0 < rχ) (hχ : ∀ z, |lab z| ≤ rχ → χ z = 1) :
    ∃ (ν δ : ℝ) (η : D → ℝ), 1 ≤ ν ∧ 0 < δ ∧ δ < rχ ∧
    LabelWeight e t a π a₀ ν δ η ∧ (∀ x, η x ^ 2 * M * H ^ 2 ≤ 1/4) ∧
    ∀ jδ : ℝ, 0 < jδ →
    (∀ τ ∈ Ico t₀ t₁, ∀ z, δ < |lab z| → 2*jδ ≤ (r (X τ z)).2.1.1) →
    ∃ ρ R ε₀ ε : ℝ, 0 < ρ ∧ ρ ≤ radius ∧ 0 < R ∧ R ≤ 1/2 ∧
    0 < ε₀ ∧ 0 < ε ∧ ∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ 1 →
    ordinary m N e X (q - r) (φ - ψ) t₀ ≤ (ξ*ε₀)^2 →
    (∀ s ∈ Icc t₀ t₁, (1 + 1/j) *
      ((∫ z in left, plain N e X (fun _ => q - r) (fun _ => φ - ψ) s z ∂m) +
        (∫ z in right, plain N e X (fun _ => q - r) (fun _ => φ - ψ) s z ∂m)) ≤ (ξ*ε) ^ 2) →
    ∀ τ ∈ Icc t₀ t₁, stripSize m μ J d N e t X (q - r) (φ - ψ) τ ≤ ξ*R ∧
      envelope d e (join (q - r) (φ - ψ)) X τ ≤ ξ * (ρ / 2) := by
  have there (s : ℝ) (hs : s ∈ Icc t₀ t₁) (z : Ω) := interior_subset (inside s hs z)
  have hs := w.reference_fall hc motion (fun s hs => hplane s ⟨hs.1,hs.2.le⟩)
  obtain ⟨Γ,hΓ,close⟩ := w.close_from_coefficients (f := f) hd hN p hv hradius there hta hy
    hp href hψ hD emb hj hw seg range ref₁ hab hc motion
    (fun s ht hz z => (hs s ht (hz.trans hrc) z).1)
    (fun s ht hz z => (hs s ht (hz.trans hrc) z).2)
    hj₀ hli hL hR hoff hl cut hcut off law periodic
  obtain ⟨L,r₀,hL,hr₀,low⟩ := w.label_center p radius hc inside href hplane lift hy hj hw seg
  have hhigh : 0 ≤ 2 * localCost ι M H P + CD :=
    add_nonneg (mul_nonneg zero_le_two (localCost_pos ι M H P).le) range.flux.nonneg
  have hM := zero_le_one.trans w.test.major
  have hH := w.test.metric
  have hD₀ : 0 ≤ LowTest.Point.errorConstant L H := by
    unfold LowTest.Point.errorConstant
    exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (zero_le_one.trans
      (le_max_left _ _)) _)) (zero_le_one.trans hH)
  obtain ⟨ζ,ν,δ,_,hν,hδ,hδχ,hsmall,realize⟩ :=
    select_costs (d := d) (N := N) hhigh horder hc (half_pos hc) f.cM_pos hD₀
      (show 0 < Γ + 1 from by positivity) hM hH hrχ (2 * L * H)
  obtain ⟨η,hwη⟩ := label_weight π a₀ hπt hπa (zero_lt_one.trans_le hν) hδ
  refine ⟨ν,δ,η,hν,hδ,hδχ,hwη,hwη.small hM hsmall,?_⟩
  intro jδ hjδ hrefJ
  let ρ := min (min radius r₀) jδ
  have hρ : 0 < ρ := lt_min (lt_min hr hr₀) hjδ
  have hρ₁ : ρ ≤ min radius r₀ := min_le_left _ _
  have hρ₂ := hρ₁.trans (min_le_left _ _)
  have hρ₃ : ρ ≤ jδ := min_le_right _ _
  have hext := w.exterior_label lab hjδ hrefJ
  have hmeas : MeasurableSet {z | |lab z| ≤ δ} :=
    (isClosed_le hlab.abs continuous_const).measurableSet
  obtain ⟨A₂,W₁,hA,hW,applyBound⟩ := close (η := η) hρ₂ hmeas hL hjδ
    (fun s ht hz => hext s ht (hz.trans hρ₃))
    (fun _ _ _ => hwη.smooth.contDiffAt) (fun _ _ _ => hwη.small hM hsmall _)
  have hK := zero_le_one.trans w.test.one
  have hB : 0 ≤ volumeCost ι L H ν δ jδ 1 * testedCost M H + W₁ :=
    add_nonneg (mul_nonneg (volumeCost_nonneg ι hL hH (zero_le_one.trans hν)
      hδ.le hjδ zero_lt_one) hK) hW
  obtain ⟨R,hR₀,hR₁,E₀,hE₀,hsize⟩ :=
    label_small (mul_nonneg w.slab.constant (Nat.cast_nonneg B.card)) hc hρ
  obtain ⟨ε,hε,hcost⟩ := realize hA hB hR₀ hK
  obtain ⟨hsε,k,hkL,hkc,hkM,hkD,hkA,hkG,hkν,hkδ,ha,hb,_⟩ := hcost ε hε.le le_rfl
  obtain ⟨E₁,hE₁,hscale⟩ := entrance_scale hj₀ hε
  have hε₀ := lt_min hE₀ hE₁
  refine ⟨ρ,R,min E₀ E₁,ε,hρ,hρ₂,hR₀,hR₁,hε₀,hε,?_⟩
  intro ξ hξ hξ₁ hi he
  obtain ⟨hu,h₁,hscl,hth⟩ := scale_sizes hξ hξ₁ hR₀.le hR₁ hsε
    (hscale _ hε₀.le (min_le_right _ _)) (hsize _ (min_le_left _ _))
  have ht₀ := hth.trans (mul_le_of_le_one_left (half_pos hρ).le hξ₁)
  have hB' :
      volumeCost ι L H k.ν k.δ jδ 1 * testedCost M H + W₁ ≤ k.B := by rw [hkν,hkδ,hb]
  have hG' : Γ ≤ k.G := (le_add_of_nonneg_right zero_le_one).trans_eq hkG.symm
  have hlow (v : ℝ) (hv' : v ∈ Icc t₀ t₁)
      (tmp : ∀ s ∈ Icc t₀ v, stripSize m μ J d N e t X (q - r) (φ - ψ) s ≤ 1 ∧
        envelope d e (join (q - r) (φ - ψ)) X s ≤ ρ)
      (τ : ℝ) (ht : τ ∈ Ico t₀ v) :
      LowerConditions {z | |lab z| ≤ δ} d N e t a y X q r φ b S η χ l U A U₀ f
        (k.scale ξ) L τ := by
    have ht' : τ ∈ Icc t₀ t₁ := ⟨ht.1,ht.2.le.trans hv'.2⟩
    obtain ⟨hf,hz⟩ := tmp τ ⟨ht.1,ht.2.le⟩
    have hw' : LabelWeight e t a π a₀ k.ν k.δ η := by rw [hkν,hkδ]; exact hwη
    have hcut' (z : Ω) (hz' : |lab z| ≤ k.δ) : χ z = 1 :=
      hχ z (hz'.trans (hkδ.le.trans hδχ.le))
    have hr' := low τ ht' (hz.trans hρ₁) hf (k.scale ξ) hkc hw' (hπ τ ht') hcut' (hp τ ht')
    rw [show (k.scale ξ).δ = δ from hkδ] at hr'
    exact hr'
  have result := applyBound (k.scale ξ) (mul_nonneg hξ hε₀.le) hi ha.ge hscl h₁
    (mul_nonneg hξ hR₀.le) hu hρ ht₀ he hkM hkL hkD hkA.ge hG' hB' hlow
  intro τ ht
  exact ⟨(result τ ht).1,(result τ ht).2.trans hth⟩

end Window
end
end Cusp.StripNorm
