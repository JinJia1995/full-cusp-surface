import PeriodicData
import Strip

/-!
# Two-sided segments on an affine periodic cell

Only the coordinate of the chosen direction changes. When that coordinate
would leave the box, a single translation by the period returns it to the
closed cell. Periodicity of the spacing gives equality of both the value
and the second directional derivative at the translated point.
-/

namespace Cusp.StripNorm
open Set Strip

variable {κ D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {n : ℕ} {l u : Point n} {width : ℝ}

/-- Move within one coordinate interval and leave all others fixed. -/
theorem cell_move (L : Point n →L[ℝ] D) (base : ℝ → D) {X : ℝ → Icc l u → D}
    (hX : ∀ τ z, X τ z = base τ + L (z : Point n))
    (τ : ℝ) (z : Icc l u) (j : Fin (n+1)) {s : ℝ}
    (hs : z.val j + s ∈ Icc (l j) (u j)) :
    ∃ z' : Icc l u, X τ z' = X τ z + s • L (Pi.single j 1) := by
  let v : Point n := z.val + s • (Pi.single j 1 : Point n)
  have hv (k : Fin (n+1)) : v k ∈ Icc (l k) (u k) := by
    by_cases he : k = j
    · subst k
      simpa [v] using hs
    · simpa [v, Pi.single_eq_of_ne he] using
        (show z.val k ∈ Icc (l k) (u k) from ⟨z.property.1 k, z.property.2 k⟩)
  refine ⟨⟨v, fun k => (hv k).1, fun k => (hv k).2⟩, ?_⟩
  rw [hX, hX]
  change base τ + L (z.val + s • (Pi.single j 1 : Point n)) = _
  rw [map_add, map_smul, add_assoc]

theorem cell_segment (e : κ → D) (i : κ) (F : D → ℝ) (L : Point n →L[ℝ] D)
    (base : ℝ → D) {X : ℝ → Icc l u → D}
    (hX : ∀ τ z, X τ z = base τ + L (z : Point n))
    (τ : ℝ) (z : Icc l u) (j : Fin (n+1)) (he : e i = L (Pi.single j 1))
    (hw : width ∈ Ioc 0 (u j - l j))
    (h : (l j + width ≤ z.val j ∧ z.val j + width ≤ u j) ∨
      Function.Periodic F ((u j - l j) • e i)) :
    ∀ s ∈ Icc (-width) width, ∃ z' : Icc l u,
      SpacingMatch e i F (X τ z + s • e i) (X τ z') := by
  intro s hs
  have move (r : ℝ) (hr : z.val j + r ∈ Icc (l j) (u j)) :
      ∃ z' : Icc l u, X τ z' = X τ z + r • e i := by
    rw [he]
    exact cell_move L base hX τ z j hr
  by_cases hin : z.val j + s ∈ Icc (l j) (u j)
  · obtain ⟨z', hz'⟩ := move s hin
    exact ⟨z', SpacingMatch.of_eq e i F hz'⟩
  have hp : Function.Periodic F ((u j - l j) • e i) := h.resolve_left fun hroom =>
    hin ⟨by linarith only [hroom.1, hs.1], by linarith only [hroom.2, hs.2]⟩
  have hlo := z.property.1 j
  have hhi := z.property.2 j
  rcases lt_or_ge (z.val j + s) (l j) with hl | hl
  · have hr : z.val j + (s + (u j - l j)) ∈ Icc (l j) (u j) :=
      ⟨by linarith only [hlo, hs.1, hw.2], by linarith only [hl]⟩
    obtain ⟨z', hz'⟩ := move _ hr
    refine ⟨z', SpacingMatch.of_translation e i ?_ hp⟩
    rw [hz', add_smul, add_assoc]
  · have hu : u j < z.val j + s := lt_of_not_ge fun hu => hin ⟨hl,hu⟩
    have hr : z.val j + (s - (u j - l j)) ∈ Icc (l j) (u j) :=
      ⟨by linarith only [hu], by linarith only [hhi, hs.2, hw.2]⟩
    obtain ⟨z', hz'⟩ := move _ hr
    refine ⟨z', SpacingMatch.of_translation e i ?_ hp.neg⟩
    rw [hz', sub_smul s, add_assoc, ← sub_eq_add_neg]

/-- Choose a spatial coordinate for each direction at a point of small
spacing. The label direction can use room inside the cell, while the
transverse directions can use their periods. -/
theorem cell_segments (e : κ → D) (t : κ) (F : D → ℝ) (L : Point n →L[ℝ] D)
    (base : ℝ → D) {X : ℝ → Icc l u → D}
    (hX : ∀ τ z, X τ z = base τ + L (z : Point n))
    {J : ℝ → Icc l u → ℝ} {t₀ t₁ j₀ : ℝ} (hw : 0 < width)
    (h : ∀ τ ∈ Icc t₀ t₁, ∀ z, J τ z < j₀ → ∀ i, i ≠ t →
      ∃ j : Fin (n+1), e i = L (Pi.single j 1) ∧ width ≤ u j - l j ∧
        ((l j + width ≤ z.val j ∧ z.val j + width ≤ u j) ∨
          Function.Periodic F ((u j - l j) • e i))) :
    ∀ τ ∈ Icc t₀ t₁, ∀ z, J τ z < j₀ → ∀ i, i ≠ t →
      ∀ s ∈ Icc (-width) width, ∃ z' : Icc l u,
        SpacingMatch e i F (X τ z + s • e i) (X τ z') := by
  intro τ ht z hz i hi
  obtain ⟨j, he, hℓ, hp⟩ := h τ ht z hz i hi
  exact cell_segment e i F L base hX τ z j he ⟨hw,hℓ⟩ hp

end Cusp.StripNorm
