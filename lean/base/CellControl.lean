import GraphInterval
import RayEmbedding

/-!
# Spatial estimates on every translated slice

The column test is used once. The resulting constant is independent of
the mixed derivative, the entrance time and the choice of solution.
-/
namespace Cusp.StripNorm.BoxSetup
open Set Strip Frame Chain Weights
open scoped ContDiff
noncomputable section
variable {ι E κ D : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {r : D → Q ι E} {t₀ Tmax : ℝ}
  {n : ℕ} {lo up : Point n} {χ : Icc lo up → ℝ}
  {X : ℝ → Icc lo up → D} {left right : Set (Icc lo up)} {width : ℝ}
  [Fintype κ] [DecidableEq κ] {F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem embedding
    (box : BoxSetup lo up (graphJ r X) e t a y X r r χ left right t₀ Tmax 0 width)
    (hta : a ≠ t) (hy : ∀ i, y i ≠ t)
    (full : ∀ k, k = box.label ∨ ∃ i, k = box.transverse i)
    (hw : 0 < width) (d : ℕ) (hd : n+1 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : D → F), ContDiff ℝ ∞ f → ∀ s (α : List κ) (z : Icc lo up),
      ‖mixed e α f (X s z)‖ ≤ C * ∑ β ∈ Cell.spatialWords t (sob d),
        Exchange.size (Cell.cellVolume lo up) 1 (fun u => mixed e β (mixed e α f) (X s u)) := by
  obtain ⟨p,hspace,hL⟩ := box.spatial_frame hta hy full
  have ha (k) : lo k < up k := sub_pos.mp (hw.trans_le (box.fits k))
  obtain ⟨C,hC,h⟩ := Cell.cell_embedding (F := F) ha box.L e t p hspace hL d hd
  refine ⟨C,hC,?_⟩
  intro f hf s α z
  rw [box.chart]
  exact h (box.origin s) (mixed e α f) (Composition.smooth e α hf) z

end
end Cusp.StripNorm.BoxSetup
