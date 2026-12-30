import MHDFourCusp.HighNearJets
import MHDFourCusp.HighReserveFace

/-!
# Uniform tube constants before the drift barrier

A temporary tube can have large bounds. On the part where the
low words have changed by at most 2 ε⁵, the entrance reserve
restores the fixed spectral radius. The original state and
derivatives fit the enlarged bounds used to choose the order.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set
open MHD MHD.PressureWord
open MHD.PressureEnergy (Box event)
open MHD.CartesianEnergy (perturbedProblem)
open MHD.PressureWord.SmallCoefficient (Low)
open FullBoundary (Development)

variable {i : Family} {ε R ρ δ L κ M K H V G I Z J Λ A W X : ℝ} {n q n₀ : ℕ}
  {B b : Box} {f g : PressureRows.Chart} {τ a x : Family → ℝ} {U : PlaneRays.Profile}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i}

open ClockVariation (fraction)
variable {r E D : ℝ} {v : ℝ → ℝ}

namespace HighCell
variable (c : HighCell n q ρ δ L κ M K H V G I Z J Λ n₀ A W X B u w)
  (hm : MatchesFace B (chart u w ρ) b g) (h : Near b g ε) (hu : ε ≤ 1/2)
  (hn : 1 ≤ n) (hs : ReserveSmall i ε ρ L κ M J)
  (ht : Top.Tube b g v rest r E D (fraction i*ε))
include c hm h hu hn hs ht

theorem near_tube :
    Top.Tube b g v rest κ (stateBound i ρ L κ M + 1) (A+1) (fraction i*ε) := by
  refine ⟨ht.toStrip,ht.rate,?_,?_,c.near_derivative hm h hu hn,ht.upper,ht.falls,ht.narrow⟩
  · have hr := (c.reserve c.clock.scale.pos hs).transfer hm
    exact fun s h₁ z hz => (hr z hz _ (h s h₁ ⟨z,hz⟩ [] (by decide))).2
  intro s h₁ z hz
  have h₂ : ‖state g (event s z) - state g (event b.start z)‖ ≤ 1 :=
    (h s h₁ ⟨z,hz⟩ [] (by decide)).trans hs.change
  have h₃ : state g (event b.start z) = state (chart u w ρ) (event B.start z) :=
    Restriction.jets hm z hz []
  rw [h₃] at h₂
  have h₄ := c.energy.top.bounded _ (left_mem_Icc.mpr B.time) z (hm.cell ▸ hz)
  exact (sub_le_iff_le_add'.mp ((norm_sub_norm_le _ _).trans h₂)).trans
    (add_le_add h₄ le_rfl)

theorem near_coefficient
    (o : FixedOrder i κ (stateBound i ρ L κ M + 1) J Λ n₀)
    (hg : g.e = branch i ε) : Top.ControlledOn b g (Λ*ε) :=
  o.coefficient c.clock.scale.pos (hu.trans (by norm_num)) hg
    (c.near_tube hm h hu hn hs ht) (c.near_low hm h hu)

end HighCell
end MHDFourCusp.Terminal.EntranceCell
end
