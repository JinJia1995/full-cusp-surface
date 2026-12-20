import FullCuspTransverse
import FullCuspNative

namespace Cusp.FullClock
open Set Filter Cartesian FullMixed SimpleWave Strip StripNorm Chain Branch FullCurrent JetCalc
open scoped Topology ContDiff
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}
  {ℓ : E →L[ℝ] ℝ}
  {g : Setup A D B Ω f w x₀ ℓ} {N : ℕ} {center radius τ δ : ℝ}
  {b : FrameData g N center radius τ} {J : Init E} {i : Parameter δ}


theorem FrameData.first_bound (b : FrameData g N center radius τ)
    (hτ : 0 < τ) (hT : τ < Plane.T w x₀) :
    ∃ L > (0:ℝ), ∀ {δ : ℝ} {J : Init E} {i : Parameter δ}
      (c : Cut b J i) (m : c.graph.Graph), 160*Plane.T w x₀ *δ ≤ τ →
      c.FirstBound m L := by
  obtain ⟨L,hL,test⟩ := b.first_of_native hτ hT
  refine ⟨L,hL,?_⟩
  intro δ J i c m narrow
  apply test c m narrow
  intro t ht y a ha
  exact ⟨(liftJet_regular m ht ha y).differentiableAt le_rfl, liftJet_directional m ht ha y⟩

end
end Cusp.FullClock

#print axioms Cusp.FullClock.FrameData.first_bound
