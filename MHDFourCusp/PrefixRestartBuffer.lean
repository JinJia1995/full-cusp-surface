import MHDFourCusp.PrefixRestartSection

/-! The two exterior buffers and the image of the pressure cell
cover one fixed longitudinal band, independent of the time slice
and the transverse point in a periodic cell. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Compression
open Cusp Cusp.FullBoundary MHD MHD.PressureWord Set Filter Topology
open PressureEnergy (Box)

theorem buffered_section_cases {B : Box} {g : PressureRows.Chart} {v : ℝ → ℝ}
    (h : Strip B g v) {t : ℝ} (ht : t ∈ Icc B.start B.stop) {a b W : ℝ}
    {y : FullAtlas.Y 2} (hy : ∀ j, y j ∈ Icc (B.lo j.succ) (B.hi j.succ))
    (hl : |g.Φ (FullAtlas.event t (B.lo 0) y)-a| ≤ W)
    (hr : |g.Φ (FullAtlas.event t (B.hi 0) y)-b| ≤ W)
    {x : ℝ} (hx : x ∈ Icc (a-W) (b+W)) :
    (∃ z ∈ Icc B.lo B.hi,
      g.graph (PressureEnergy.event t z) = FullAtlas.event t x y) ∨
    |x-a| ≤ W ∨ |x-b| ≤ W := by
  by_cases hL : g.Φ (FullAtlas.event t (B.lo 0) y) ≤ x
  · by_cases hR : x ≤ g.Φ (FullAtlas.event t (B.hi 0) y)
    · exact Or.inl (pressure_section_covers h ht hy ⟨hL,hR⟩)
    · right; right
      have h := (abs_le.mp hr).1
      exact abs_le.mpr ⟨by linarith only [h,lt_of_not_ge hR],by linarith only [hx.2]⟩
  · right; left
    have h := (abs_le.mp hl).2
    exact abs_le.mpr ⟨by linarith only [hx.1],by linarith only [h,lt_of_not_ge hL]⟩

theorem physical_prefix_fills_buffered_section {P : FullBoundary.Problem 2 State}
    {B : Box} {g : PressureRows.Chart} {T : ℝ} (hT : T ∈ physicalPrefixes P B g)
    {u : Development P} (hU : Greatest u) {t : ℝ} (ht₀ : 0 < t)
    (ht : t ∈ Icc B.start T) {a b W : ℝ}
    {y : FullAtlas.Y 2} (hy : ∀ j, y j ∈ Icc (B.lo j.succ) (B.hi j.succ))
    (hl : |g.Φ (FullAtlas.event t (B.lo 0) y)-a| ≤ W)
    (hr : |g.Φ (FullAtlas.event t (B.hi 0) y)-b| ≤ W)
    (hleft : ∀ x, |x-a| ≤ W → FullAtlas.event t x y ∈ u.dom)
    (hright : ∀ x, |x-b| ≤ W → FullAtlas.event t x y ∈ u.dom)
    {x : ℝ} (hx : x ∈ Icc (a-W) (b+W)) :
    FullAtlas.event t x y ∈ u.dom := by
  obtain ⟨ht₁,h,hrep⟩ := hT
  rcases buffered_section_cases h ht hy hl hr hx with ⟨z,hz,he⟩|hL|hR
  · obtain ⟨d,hd,_⟩ := hrep t ht ⟨z,hz⟩
    rw [he] at hd
    exact (hU d).1 hd
  · exact hleft x hL
  · exact hright x hR

end MHDFourCusp.Terminal.EntranceCell.Compression
end
#print axioms MHDFourCusp.Terminal.EntranceCell.Compression.physical_prefix_fills_buffered_section
