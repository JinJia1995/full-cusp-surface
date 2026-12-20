import FullCuspFoliation
import FullCuspSurfaceBound
import FullCuspGraph

/-!
# A uniform C⁸ estimate for the time, label and position of contact

A single constant bounds the deviations in value and every ordered
transverse derivative through order eight. The size is that of the
physical datum, with no contribution from the clocks.
-/
namespace Cusp.FullClock
open Set Cartesian FullCurrent FullAtlas FullAtlas.Cuts SimpleWave Chain Branch FullSine
open scoped ContDiff
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}
  {ℓ : E →L[ℝ] ℝ}
  {g : Setup A D B Ω f w x₀ ℓ} {N : ℕ} {center radius τ K : ℝ}
  {U : Space 2 → E} {R : Y 2 → ℝ}

/-- For nonempty words the derivatives of the reference constants vanish. -/
def SurfaceBound (w : ℝ → ℝ) (x₀ : ℝ) (Z : Chart U R) (err : ℝ) : Prop :=
  (∀ y, |R y - Plane.T w x₀| + |Z.center y| +
    |Z.location y - (x₀+Plane.T w x₀*w x₀)| ≤ err) ∧
  ∀ β : List (Fin 2), β ≠ [] → β.length ≤ 8 → ∀ y,
    |mixed basis β R y| + |mixed basis β Z.center y| + |mixed basis β Z.location y| ≤ err

theorem SurfaceBound.mono {Z : Chart U R} {r s : ℝ}
    (H : SurfaceBound w x₀ Z r) (le : r ≤ s) : SurfaceBound w x₀ Z s :=
  ⟨fun y => (H.1 y).trans le,fun β hn hw y => (H.2 β hn hw y).trans le⟩

variable [FiniteDimensional ℝ E]

theorem FrameData.surface_uniform (b : FrameData g N center radius τ)
    (hτ : 0 < τ) (hT : τ < Plane.T w x₀) (tight : τ ≤ g.shapeTol) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {J : Init E} {ν L : ℝ} (s : Foliation b J K ν L),
      WeakPerturbation N per center radius J → size N center radius J ≤ 1 →
      SurfaceBound w x₀ (chart s.covered) (C*size N center radius J) := by
  obtain ⟨C,hC,val⟩ := b.contact_bound hτ hT tight
  obtain ⟨D₀,hD,angular⟩ := b.angular_uniform hτ hT (g.ref.c/2) (half_pos g.ref.positive)
  let C' := surfaceCost (min (g.ref.c/2) (g.win.m/2/2)) (K+K+D₀)
  refine ⟨max C C',hC.trans_le (le_max_left _ _),?_⟩
  intro J ν L s orig small
  have he : 0 ≤ size N center radius J := Real.sqrt_nonneg _
  constructor
  · intro y
    exact (val s.positive s.matchData s.narrow s.small orig s.covered y).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) he)
  · let G := mkGeometry hτ hT s.narrow tight s.small s.c s.m s.k s.matchData.rad
      s.matchData.base s.matchData.top s.matchData.pos
    have tests := spacing_test s.matchData hτ hT s.narrow s.positive orig G hK s.jbound
    have clock (i) := (clock_smooth s.matchData i).of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)
    have pos := s.matchData.position hτ hT s.narrow
    have bound := angular s.positive s.matchData s.narrow orig G le_rfl s.covered
    intro β hn hw y
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right C C') he)
    apply tests.surface_bound s.covered clock s.jbound s.pbound pos he small hD.le _ β hn hw y
    intro z α hα ang
    exact bound (pick s.covered z) z _ (Tests.cap_mem s.k _ z) _
      ((chart s.covered).inside z) α (hα.trans (by decide)) ang

#print axioms FrameData.surface_uniform

end
end Cusp.FullClock
