import EarlyFlow
import AuxiliarySolve
import CutoffPeriod

/-!
# One initial tolerance for both physical solutions

The first tolerance guarantees continuation up to the entrance time.
The second allows a local solution from the modified trace. Both tests
can be imposed on the original data, since the Cauchy trace determines
the spatial mass at time zero. The common transverse widths transfer
the periods needed for the restart.
-/
namespace Cusp.Reg
open Set Strip
open scoped ContDiff

variable {D : Type*} {κ E : Type} [DecidableEq κ] [Fintype κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {n K N : ℕ} {e : κ → D} {t : κ} {o : ℝ → D} {L : Point n →L[ℝ] D}
  {M τ : ℝ} {χ : D → ℝ} {j : Fin (n+1)}
  {pre aux : Region e t o L E K N M} {first : MovingRegion pre j}

theorem supply (join : Handoff pre aux first τ χ) (p : E) (g V Z : D → E)
    (hg : ContDiff ℝ ∞ g) (ref : pre.Cauchy g V) (room : pre.Reference V)
    (per : Cone.Transverse pre.lo pre.up o L j pre.start pre.stop V V)
    (auxRef : aux.Cauchy (modify χ p V) Z) (room₂ : aux.Reference Z)
    (per₂ : Cone.Transverse aux.lo aux.up o L j aux.start aux.stop Z Z)
    (localSolve : aux.NearSolve j (modify χ p V))
    (same : ∀ i, i ≠ j → pre.up i-pre.lo i = aux.up i-aux.lo i)
    (cut : Cone.Transverse aux.lo aux.up o L j aux.start aux.stop χ χ)
    {η : ℝ} (hη : 0 < η) :
    ∃ d : ℝ, 0 < d ∧ ∀ f : D → E, ContDiff ℝ ∞ f → pre.EarlyFlow j V η f →
      mass e t N pre.lo pre.up o L f g 0 ≤ d^2 →
      ∃ U Y, pre.Cauchy f U ∧ Prepared pre aux j χ p U V Y Z := by
  obtain ⟨d₁,h₁,solve⟩ := pre.early_solution j ref room per join.span hg hη
  obtain ⟨d₂,h₂,restart⟩ := prepare_near join p V Z ref.smooth auxRef room₂ per₂ localSolve
  have small := lt_min h₁ h₂
  refine ⟨min d₁ d₂,small,?_⟩
  intro f hf flow init
  have start : mass e t N pre.lo pre.up o L f g pre.start ≤ d₁^2 := by
    rw [join.start]
    exact init.trans (pow_le_pow_left₀ small.le (min_le_left _ _) 2)
  obtain ⟨U,hu,live⟩ := solve f hf flow start
  have equal := hu.mass_eq ref join.span hf hg
  rw [join.start] at equal
  have bound : mass e t N pre.lo pre.up o L U V 0 ≤ d₂^2 :=
    equal.le.trans (init.trans (pow_le_pow_left₀ small.le (min_le_right _ _) 2))
  obtain ⟨Y,hY⟩ := restart U live (join.modified_period p U V live same cut) bound
  exact ⟨U,Y,hu,hY⟩

end Cusp.Reg
