import CellSegments
import CellIntegration

/-!
# The spatial hypotheses on a rectangular period cell

The label cutoff depends on one coordinate. Its derivative is supported
in the two collars, which also contain the label strips of the prescribed
width. The lower spacing bound on these collars keeps each small-spacing
point away from the label faces. In the transverse directions the two
periodic graphs supply both the face identities and the representatives
needed for the two-sided segment test.
-/
namespace Cusp.StripNorm
open Set Strip Frame

variable {n : ℕ} {κ ι D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

structure BoxSetup (l u : Point n) (J : ℝ → Icc l u → ℝ) (e : κ → D)
    (t a : κ) (y : ι → κ) (X : ℝ → Icc l u → D) (q r : D → Q ι E)
    (χ : Icc l u → ℝ) (left right : Set (Icc l u)) (t₀ t₁ j width : ℝ) where
  origin : ℝ → D
  L : Point n →L[ℝ] D
  label : Fin (n+1)
  transverse : ι → Fin (n+1)
  profile : ℝ → ℝ
  rate : ℝ → ℝ
  ordered : l ≤ u
  fits : ∀ k, width ≤ u k - l k
  chart : X = fun τ z => origin τ + L z.val
  normal : L (Pi.single label 1) = e a
  tangent : ∀ h, L (Pi.single (transverse h) 1) = e (y h)
  distinct : ∀ h, transverse h ≠ label
  directions : ∀ i, i ≠ t → i = a ∨ ∃ h, y h = i
  graph_period : ∀ h, Function.Periodic q
    ((u (transverse h) - l (transverse h)) • L (Pi.single (transverse h) 1))
  ref_period : ∀ h, Function.Periodic r
    ((u (transverse h) - l (transverse h)) • L (Pi.single (transverse h) 1))
  cutoff : χ = fun z => profile (z.val label)
  lower : profile (l label) = 0
  upper : profile (u label) = 0
  deriv : ∀ x ∈ Icc (l label) (u label), HasDerivAt profile (rate x) x
  cont : ContinuousOn rate (Icc (l label) (u label))
  support : ∀ z : Icc l u, z ∉ left ∪ right → rate (z.val label) = 0
  left_band : ∀ z : Icc l u, z.val label < l label + width → z ∈ left
  right_band : ∀ z : Icc l u, u label < z.val label + width → z ∈ right

namespace BoxSetup

variable {l u : Point n} {J : ℝ → Icc l u → ℝ} {e : κ → D} {t a : κ} {y : ι → κ}
  {X : ℝ → Icc l u → D} {q r : D → Q ι E} {χ : Icc l u → ℝ}
  {left right : Set (Icc l u)} {t₀ t₁ j width : ℝ}
  (g : BoxSetup l u J e t a y X q r χ left right t₀ t₁ j width)

theorem room (hl : ∀ s ∈ Icc t₀ t₁, ∀ z ∈ left ∪ right, j ≤ J s z)
    {τ : ℝ} (ht : τ ∈ Icc t₀ t₁) {z : Icc l u} (hz : J τ z < j) :
    l g.label + width ≤ z.val g.label ∧ z.val g.label + width ≤ u g.label := by
  have hout : z ∉ left ∪ right := fun hm => not_le_of_gt hz (hl τ ht z hm)
  exact ⟨le_of_not_gt fun h => hout (Or.inl (g.left_band z h)),
    le_of_not_gt fun h => hout (Or.inr (g.right_band z h))⟩

include g

theorem segments (hw : 0 < width)
    (hl : ∀ s ∈ Icc t₀ t₁, ∀ z ∈ left ∪ right, j ≤ J s z) :
    ∀ τ ∈ Icc t₀ t₁, ∀ z, J τ z < j → ∀ i, i ≠ t →
      ∀ s ∈ Icc (-width) width, ∃ z', SpacingMatch e i (fun v => (q v).2.1.1)
        (X τ z + s • e i) (X τ z') := by
  refine cell_segments e t _ g.L g.origin (fun τ z => congrFun (congrFun g.chart τ) z) hw ?_
  intro τ ht z hz i hi
  rcases g.directions i hi with rfl | ⟨h,rfl⟩
  · exact ⟨g.label, g.normal.symm, g.fits _, Or.inl (g.room hl ht hz)⟩
  · refine ⟨g.transverse h, (g.tangent h).symm, g.fits _, Or.inr ?_⟩
    rw [← g.tangent h]
    intro v
    exact congrArg (fun w : Q ι E => w.2.1.1) (g.graph_period h v)

/-- Use the derivative of the squared profile as the coefficient of
the remaining label flux. -/
theorem ready [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] (hw : 0 < width)
    (hl : ∀ s ∈ Icc t₀ t₁, ∀ z ∈ left ∪ right, j ≤ J s z) :
    ∃ (face : ι → Icc l u → Icc l u → Prop) (cut : Icc l u → ℝ),
      Continuous cut ∧ (∀ z, z ∉ left ∪ right → cut z = 0) ∧
      StripIntegration (Cell.cellVolume l u) e a y X χ cut t₀ t₁ face ∧
      Periodic face e q r X t₀ t₁ ∧
      (∀ τ ∈ Icc t₀ t₁, ∀ z, J τ z < j → ∀ i, i ≠ t →
        ∀ s ∈ Icc (-width) width, ∃ z', SpacingMatch e i (fun v => (q v).2.1.1)
          (X τ z + s • e i) (X τ z')) := by
  refine ⟨fun h => cellPair l u (g.transverse h),
    fun z => 2 * g.profile (z.val g.label) * g.rate (z.val g.label),
    ?_, ?_, ?_, ?_, g.segments hw hl⟩
  · have hc : Continuous (fun z : Icc l u => z.val g.label) :=
      (continuous_apply g.label).comp continuous_subtype_val
    have hm (z : Icc l u) : z.val g.label ∈ Icc (l g.label) (u g.label) :=
      ⟨z.property.1 _, z.property.2 _⟩
    have hp : ContinuousOn g.profile (Icc (l g.label) (u g.label)) :=
      fun x hx => (g.deriv x hx).continuousAt.continuousWithinAt
    exact (continuous_const.mul (hp.comp_continuous hc hm)).mul (g.cont.comp_continuous hc hm)
  · intro z hz
    simp only [g.support z hz, mul_zero]
  · have hs := StripIntegration.of_cell g.ordered g.lower g.upper g.deriv g.cont g.origin
      g.transverse g.distinct g.normal g.tangent t₀ t₁
    rw [← g.chart, ← g.cutoff] at hs
    exact hs
  · have hp := Periodic.of_cell (e := e) g.origin g.transverse g.graph_period g.ref_period t₀ t₁
    rw [← g.chart] at hp
    exact hp

end BoxSetup
end Cusp.StripNorm
