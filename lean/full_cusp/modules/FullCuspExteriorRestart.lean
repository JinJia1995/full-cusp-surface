import FullCuspOutside
import FullCuspRestart

namespace Cusp.FullClock
open Set Cartesian SimpleWave Strip StripNorm Branch MeasureTheory
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}
  {ℓ : E →L[ℝ] ℝ}
  {g : Setup A D B Ω f w x₀ ℓ} {N : ℕ} {center radius τ : ℝ}

set_option maxRecDepth 2800 in
/-- The fixed smooth comparison data yield an exterior restart time and
a compact state range chosen before the perturbation. -/
theorem FrameData.exterior_restart (b : FrameData g N center radius τ)
    (sys : Symmetric A D B Ω) (prof : Profile A f w x₀ Ω) :
    ∃ r : ℝ, 0 < r ∧ ∃ H : Set E, IsCompact H ∧ H ⊆ Ω ∧ ExteriorStep b r H := by
  obtain ⟨r,hr,H,hH,safe,solve⟩ := FullRestart.native_restart g.ref.width per per_pos A D B
    sys sys.domain (Subset.refl Ω) b.outerCompact b.outerInside f prof.smooth prof.stationary
    (max b.Dext 0) (le_max_right _ _)
  exact ⟨r,hr,H,hH,safe,exterior_of_restart prof.smooth solve⟩

#print axioms FrameData.exterior_restart
end
end Cusp.FullClock

